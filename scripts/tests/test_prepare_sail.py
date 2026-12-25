"""Restored generated files must be authenticated before becoming build inputs."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_pins import tree_hash, validate_sail
from prepare_sail import install


class SailPreparationTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.source = self.root / "source"
        (self.source / "LeanRV64D").mkdir(parents=True)
        (self.source / "LeanRV64D.lean").write_text("module\npublic import LeanRV64D.Defs\n")
        (self.source / "LeanRV64D/Defs.lean").write_text("module\n@[expose] public def sample := 1\n")
        digest, count = tree_hash(self.source)
        self.pins = dict(moduleSystem=True, generatedTreeSha256=digest, generatedFiles=count)
        self.destination = self.root / "prepared"

        scripts = self.root / "scripts"
        scripts.mkdir(exist_ok=True)
        for name in ("prepare_sail.py", "check_pins.py", "lean_flags.py"):
            shutil.copyfile(Path(__file__).resolve().parents[1] / name, scripts / name)

    def prepare(self, *args):
        scripts = self.root / "scripts"
        (scripts / "provenance.json").write_text(json.dumps({"sail": self.pins}))
        return subprocess.run([sys.executable, scripts / "prepare_sail.py", *args], cwd=self.root,
                              env={**os.environ, "SAIL_GEN_DIR": str(self.root / "work")},
                              capture_output=True, text=True)

    def test_missing_cache_is_informational_but_fails_the_offline_check(self):
        checked = self.prepare("--check")
        self.assertEqual(checked.returncode, 1)
        self.assertIn("MISS:", checked.stdout)
        self.assertNotIn("FAIL", checked.stdout + checked.stderr)
        self.assertFalse((self.root / ".lake/generated/sail").exists())
        self.assertFalse((self.root / "work").exists())

    def test_check_rejects_a_previously_valid_tree_after_a_provenance_change(self):
        self.assertEqual(self.prepare("--from", self.source).returncode, 0)
        self.pins["generatedTreeSha256"] = "0" * 64
        checked = self.prepare("--check")
        self.assertEqual(checked.returncode, 1)
        self.assertIn("differs from provenance", checked.stderr)
        self.assertFalse((self.root / "work").exists())

    def test_cache_repair_verifies_generated_output_and_skips_a_warm_tree(self):
        self.assertEqual(self.prepare("--from", self.source).returncode, 0)
        destination = self.root / ".lake/generated/sail"
        leaf = destination / "LeanRV64D/Defs.lean"
        leaf.write_text("module\n-- stale\n")
        rejected = self.prepare("--check")
        self.assertEqual(rejected.returncode, 1)
        self.assertIn("differs from provenance", rejected.stderr)

        work = self.root / "work"
        generated = work / "sail-riscv/build/model/Lean_RV64D"
        shutil.copytree(self.source, generated)
        generator = self.root / "scripts/sail-config/generate_lean_rv64d.sh"
        generator.parent.mkdir()
        generator.write_text('#!/bin/sh\necho "$1" >> "$SAIL_GEN_DIR/steps"\n')
        generator.chmod(0o755)
        output = generated / "LeanRV64D/Defs.lean"
        output.write_text("module\n-- wrong replacement\n")
        self.assertEqual(self.prepare().returncode, 1)
        self.assertIn("stale", leaf.read_text())
        shutil.copyfile(self.source / "LeanRV64D/Defs.lean", output)
        self.assertEqual(self.prepare().returncode, 0)
        self.assertEqual(self.prepare("--check").returncode, 0)
        self.assertEqual(self.prepare().returncode, 0)
        validate_sail(destination, self.pins)
        self.assertEqual((work / "steps").read_text().splitlines(), ["--deps", "--sp1"] * 2)

    def test_symlinked_tree_is_invalid_even_when_the_target_is_verified(self):
        link = self.root / "link"
        link.symlink_to(self.source, target_is_directory=True)
        rejected = self.prepare("--from", link)
        self.assertEqual(rejected.returncode, 1)
        self.assertIn("symlink", rejected.stderr)
        destination = self.root / ".lake/generated/sail"
        destination.symlink_to(self.root / "missing", target_is_directory=True)
        checked = self.prepare("--check")
        self.assertEqual(checked.returncode, 1)
        self.assertIn("symlink", checked.stderr)
        self.assertNotIn("MISS", checked.stdout)

    def test_valid_tree_is_copied_and_verified(self):
        install(self.source, self.destination, self.pins)
        validate_sail(self.destination, self.pins)
        self.assertEqual(tree_hash(self.source), tree_hash(self.destination))

    def test_corruption_preserves_the_previous_prepared_tree(self):
        install(self.source, self.destination, self.pins)
        (self.source / "LeanRV64D/Defs.lean").write_text("module\naxiom bad : False\n")
        with self.assertRaises(ValueError):
            install(self.source, self.destination, self.pins)
        validate_sail(self.destination, self.pins)

    def test_missing_extra_and_symlinked_files_are_rejected(self):
        leaf = self.source / "LeanRV64D/Defs.lean"
        contents = leaf.read_text()
        leaf.unlink()
        with self.assertRaises(ValueError):
            validate_sail(self.source, self.pins)
        leaf.write_text(contents)
        extra = self.source / "LeanRV64D/Unexpected.lean"
        extra.write_text("module\n")
        with self.assertRaises(ValueError):
            validate_sail(self.source, self.pins)
        extra.unlink()
        outside = self.root / "outside.lean"
        leaf.rename(outside)
        leaf.symlink_to(outside)
        with self.assertRaisesRegex(ValueError, "symlink"):
            validate_sail(self.source, self.pins)


class SailCacheContractTests(unittest.TestCase):
    def test_replacements_from_both_publishers_take_priority_over_the_legacy_key(self):
        root = Path(__file__).resolve().parents[2] / ".github"
        action = (root / "actions/prepare-sail/action.yml").read_text()
        regeneration = (root / "workflows/sail-regen.yml").read_text()
        prefix = "sail-source-${{ steps.fingerprint.outputs.sha256 }}"
        restore = action.split("uses: actions/cache/restore@v4", 1)[1].split("    - name:", 1)[0]
        keys = restore.split("restore-keys: |", 1)[1].strip().splitlines()
        self.assertEqual([key.strip() for key in keys], [prefix + "-", prefix])
        self.assertNotIn("key: " + prefix + "\n", restore)
        for text in (action, regeneration.replace("steps.pins.outputs.MODEL_SHA", "steps.fingerprint.outputs.sha256")):
            save = text.split("uses: actions/cache/save@v4", 1)[1]
            self.assertIn("path: .lake/generated/sail", save)
            key = re.search(r"key: (sail-source-.+)", save)[1]
            self.assertEqual(key, prefix + "-${{ github.run_id }}-${{ github.run_attempt }}-${{ github.job }}")


if __name__ == "__main__":
    unittest.main()
