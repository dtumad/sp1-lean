"""Bound the cache cleanup to generated Lake inputs in the current checkout."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


class TrimCacheTests(unittest.TestCase):
    def test_setup_scope_and_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "checkout"
            script = root / "scripts/ci/trim_lean_cache.py"
            script.parent.mkdir(parents=True)
            script.write_bytes((Path(__file__).resolve().parents[1] / "ci" / script.name).read_bytes())
            package = root / ".lake/packages"
            elsewhere = Path(tmp) / "external"
            active = [root, package / "Local"]
            for base in [*active, elsewhere]:
                module = base / ".lake/build/ir/Example/Nested"
                module.parent.mkdir(parents=True)
                for ext in [".c", ".setup.json", ".c.hash", ".c.o.export", ".trace"]:
                    module.with_suffix(ext).write_text("data")
                (module.parent / "Unfinished.setup.json").write_text("keep")
            (package / "Linked").symlink_to(elsewhere, target_is_directory=True)
            (root / ".lake/build/ir/Example/File.c").touch()
            link = root / ".lake/build/ir/Example/File.setup.json"
            link.symlink_to(elsewhere / ".lake/build/ir/Example/Nested.setup.json")

            def run(*args):
                return subprocess.check_output([sys.executable, str(script), *args], cwd=tmp, text=True)

            before = set(Path(tmp).rglob("*"))
            self.assertIn("Found 2 compiler setup files (8 bytes)", run())
            self.assertEqual(before, set(Path(tmp).rglob("*")))
            self.assertIn("Discarded 2 compiler setup files (8 bytes)", run("--apply"))
            gone = {base / ".lake/build/ir/Example/Nested.setup.json" for base in active}
            self.assertEqual(before - gone, set(Path(tmp).rglob("*")))
            self.assertIn("Discarded 0 compiler setup files", run("--apply"))
