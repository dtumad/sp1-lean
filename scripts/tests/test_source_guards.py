"""Exercise the release guards with out-of-tree Lean fixtures."""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


SCRIPTS = Path(__file__).resolve().parents[1]


class SourceGuards(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        scripts = self.root / "scripts"
        scripts.mkdir()
        for name in ("audit_sources", "check_no_skipkerneltc", "check_no_native_decide",
                     "check_no_witness_native", "check_option_escapes"):
            shutil.copy2(SCRIPTS / f"{name}.sh", scripts)
        (scripts / "option_escapes_allowlist.txt").touch()
        paths = subprocess.check_output(
            ["bash", "-c", 'source scripts/audit_sources.sh && printf "%s\\n" "${proof_sources[@]}"'],
            cwd=self.root, text=True)
        for path in paths.splitlines():
            file = self.root / path
            if file.suffix == ".lean":
                file.parent.mkdir(parents=True, exist_ok=True)
                file.touch()
            else:
                file.mkdir(parents=True, exist_ok=True)

    def guard(self, script, *args):
        return subprocess.run([str(self.root / f"scripts/check_{script}.sh"), *args],
                              cwd=self.root, text=True, capture_output=True)

    def test_release_example_uses_production_guards(self):
        file = self.root / "scripts/examples/BootRelease.lean"
        file.write_text("example : True := by native_decide\n")
        self.assertNotEqual(self.guard("no_native_decide").returncode, 0)

    def test_boot_submodules_are_checked(self):
        file = self.root / "backends/arklib/BootTables/Provider.lean"
        for script, args, source in [
            ("no_native_decide", [], "example : True := by native_decide"),
            ("no_native_decide", [], "example (x : BitVec 8) : x = x := by bv_decide"),
            ("no_skipkerneltc", [], "set_option debug.skipKernelTC true"),
            ("no_witness_native", ["--enforce"], "def read := witnessNative"),
            ("option_escapes", [], "set_option maxHeartbeats 1000000"),
        ]:
            with self.subTest(script=script):
                file.write_text("example : True := trivial\n")
                good = self.guard(script, *args)
                self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
                file.write_text(source + "\n")
                bad = self.guard(script, *args)
                self.assertNotEqual(bad.returncode, 0)
                self.assertIn("Provider.lean", bad.stdout + bad.stderr)

    def test_missing_inputs_fail(self):
        (self.root / "backends/arklib/BootTables.lean").unlink()
        for script in ("no_native_decide", "no_skipkerneltc", "no_witness_native", "option_escapes"):
            with self.subTest(script=script):
                self.assertNotEqual(self.guard(script).returncode, 0)
