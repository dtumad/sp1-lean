"""Pin/provenance checks must reject drift without depending on prose snapshots."""

import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_pins


class PinTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "backends/arklib/lake-manifest.json",
                     "scripts/provenance.json", "scripts/sail-config/sp1_rv64d_cfg.json",
                     "rust/sp1-comparison/Cargo.toml", "rust/sp1-comparison/Cargo.lock"):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(check_pins.ROOT / name, path)
        manifest = json.loads((self.root / "lake-manifest.json").read_text())
        shared = next(p for p in manifest["packages"] if p["name"] == "CompPoly")
        clean_manifest = self.root / ".lake/packages/Clean/lake-manifest.json"
        clean_manifest.parent.mkdir(parents=True)
        clean_manifest.write_text(json.dumps({"packages": [shared]}))
        self.model = self.root / check_pins.SAIL_MODEL_DIR
        (self.model / "LeanRV64D").mkdir(parents=True)
        (self.model / "LeanRV64D.lean").write_text("module\npublic import LeanRV64D.Defs\n")
        (self.model / "LeanRV64D/Defs.lean").write_text("module\n@[expose] public def sample := 1\n")
        digest, count = check_pins.tree_hash(self.model)
        self.edit_json("scripts/provenance.json", lambda data: data["sail"].update(
            generatedTreeSha256=digest, generatedFiles=count))

    def edit_json(self, name, change):
        path = self.root / name
        content = json.loads(path.read_text())
        change(content)
        path.write_text(json.dumps(content))

    def test_boot_and_standalone_arklib_agree(self):
        self.edit_json("backends/arklib/lake-manifest.json", lambda data: next(
            p for p in data["packages"] if p["name"] == "Arklib").update(rev="0" * 40))
        self.assertIn("Arklib: boot and standalone ArkLib adapter revisions differ", check_pins.check(self.root))

    def test_no_documentation_required(self):
        self.assertEqual(check_pins.check(self.root), [])

    def test_wrong_resolved_commit(self):
        self.edit_json("lake-manifest.json", lambda data: next(
            p for p in data["packages"] if p["name"] == "Clean").update(rev="0" * 40))
        self.assertTrue(any("revisions disagree" in e for e in check_pins.check(self.root)))

    def test_wrong_repository_even_with_matching_commit(self):
        self.edit_json("lake-manifest.json", lambda data: next(
            p for p in data["packages"] if p["name"] == "Clean").update(url="https://example.org/other"))
        self.assertTrue(any("URL mismatch" in e for e in check_pins.check(self.root)))

    def test_transitive_path_dependency(self):
        self.edit_json("lake-manifest.json", lambda data: data["packages"].append(
            {"name": "hidden", "type": "path", "inherited": True, "rev": "0" * 40}))
        self.assertTrue(any("git pin" in e for e in check_pins.check(self.root)))

    def test_shared_dependency_override(self):
        # Both root files agree, but the override must still be rejected against Clean.
        clean = json.loads((self.root / ".lake/packages/Clean/lake-manifest.json").read_text())
        name = clean["packages"][0]["name"]
        self.edit_json("lake-manifest.json", lambda data: next(
            p for p in data["packages"] if p["name"] == name).update(rev="0" * 40))
        self.assertTrue(any("must match Clean's pin" in e for e in check_pins.check(self.root)))

    def test_generated_drift(self):
        with (self.model / "LeanRV64D.lean").open("a") as output:
            output.write("\n-- unreviewed generated edit\n")
        self.assertTrue(any("generated Sail tree" in e for e in check_pins.check(self.root)))

    def test_unprepared_clone_only_passes_explicit_source_check(self):
        shutil.rmtree(self.model)
        self.assertEqual(check_pins.check(self.root, source_only=True), [])
        self.assertTrue(any("prepare_sail.py" in e for e in check_pins.check(self.root)))

    def test_package_module_requirement_and_target_opt_outs(self):
        path = self.root / "lakefile.toml"
        original = path.read_text()
        self.assertEqual(check_pins.check(self.root), [])
        for marker in ("requiresModuleSystem = true", "[[lean_lib]]", "[[lean_exe]]"):
            with self.subTest(marker=marker):
                change = ("requiresModuleSystem = false" if marker.startswith("requires")
                          else marker + "\nallowNonModules = true")
                path.write_text(original.replace(marker, change, 1))
                self.assertTrue(any("strict module mode" in e for e in check_pins.check(self.root)))

    def test_widened_rvfi_workaround(self):
        path = self.root / "lakefile.toml"
        path.write_text(path.read_text().replace(
            'roots = ["LeanRV64D.RvfiDii"]', 'roots = ["LeanRV64D.RvfiDii", "LeanRV64D.Step"]'))
        self.assertTrue(any("confined" in e for e in check_pins.check(self.root)))

    def test_rust_backend_pin_drift(self):
        path = self.root / "rust/sp1-comparison/Cargo.toml"
        text = path.read_text()
        clean = next(p for p in json.loads((self.root / "lake-manifest.json").read_text())["packages"]
                     if p["name"] == "Clean")
        path.write_text(text.replace(clean["rev"], "0" * 40))
        self.assertTrue(any("backend must match" in e for e in check_pins.check(self.root)))

    def test_rust_backend_lock_drift(self):
        path = self.root / "rust/sp1-comparison/Cargo.lock"
        clean = next(p for p in json.loads((self.root / "lake-manifest.json").read_text())["packages"]
                     if p["name"] == "Clean")
        path.write_text(path.read_text().replace("#" + clean["rev"], "#" + "0" * 40))
        self.assertTrue(any("locked Clean Rust backend" in e for e in check_pins.check(self.root)))

    def test_direct_sp1_pin_drift(self):
        path = self.root / "rust/sp1-comparison/Cargo.toml"
        pin = json.loads((self.root / "scripts/provenance.json").read_text())["sp1"]["revision"]
        path.write_text(path.read_text().replace(pin, "0" * 40, 1))
        self.assertTrue(any("direct SP1 pin" in e for e in check_pins.check(self.root)))

    def test_locked_sp1_pin_drift(self):
        path = self.root / "rust/sp1-comparison/Cargo.lock"
        pin = json.loads((self.root / "scripts/provenance.json").read_text())["sp1"]["revision"]
        path.write_text(path.read_text().replace("#" + pin, "#" + "0" * 40, 1))
        self.assertTrue(any("locked SP1 pin" in e for e in check_pins.check(self.root)))

    def test_wrong_sp1_repository(self):
        path = self.root / "rust/sp1-comparison/Cargo.toml"
        path.write_text(path.read_text().replace("https://github.com/succinctlabs/sp1",
                                                "https://example.org/sp1", 1))
        self.assertTrue(any("direct SP1 pin" in e for e in check_pins.check(self.root)))

    def test_sp1_release_must_be_stable(self):
        self.edit_json("scripts/provenance.json", lambda data: data["sp1"].update(version="v7.0.0-rc1"))
        self.assertTrue(any("stable release" in e for e in check_pins.check(self.root)))

    def test_sp1_release_version_matches_lock(self):
        self.edit_json("scripts/provenance.json", lambda data: data["sp1"].update(version="v99.0.0"))
        self.assertTrue(any("locked SP1 pin" in e for e in check_pins.check(self.root)))

    def test_missing_sp1_lock_package(self):
        path = self.root / "rust/sp1-comparison/Cargo.lock"
        blocks = path.read_text().split("[[package]]")
        path.write_text("[[package]]".join(b for b in blocks if '\nname = "sp1-core-machine"\n' not in b))
        self.assertTrue(any("missing from lockfile" in e for e in check_pins.check(self.root)))

    def test_duplicate_sp1_lock_package(self):
        path = self.root / "rust/sp1-comparison/Cargo.lock"
        blocks = path.read_text().split("[[package]]")
        block = next(b for b in blocks if '\nname = "sp1-core-machine"\n' in b)
        path.write_text(path.read_text() + "[[package]]" + block)
        self.assertTrue(any("duplicate locked SP1" in e for e in check_pins.check(self.root)))


if __name__ == "__main__":
    unittest.main()
