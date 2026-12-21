"""Audit completion requires every registered root and a matching snapshot."""
from pathlib import Path
import sys
import unittest
import contextlib
import io
import json
import subprocess
import tempfile
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_capstone_contract import EXPECTED_ROOTS, validate_manifest
import check_capstone_contract as contract


class ManifestTests(unittest.TestCase):
    @staticmethod
    def row(name, fingerprint="1"):
        return {"name": name, "typeFingerprint": fingerprint, "bodyFingerprint": None,
                "module": "Example", "local": True}

    def manifest(self):
        return {"version": 1, "roots": sorted(EXPECTED_ROOTS),
                "declarations": [self.row(n) for n in sorted(EXPECTED_ROOTS)]}

    def test_complete_roots(self):
        self.assertEqual(set(validate_manifest(self.manifest())), EXPECTED_ROOTS)

    def test_same_count_cannot_mask_substituted_or_duplicated_roots(self):
        data = self.manifest()
        data["declarations"].append(self.row("unrelated"))
        for replacement in ("unrelated", data["roots"][1]):
            with self.assertRaises(ValueError):
                validate_manifest({**data, "roots": [replacement, *data["roots"][1:]]})

    def test_incomplete_duplicate_or_missing_declarations_fail(self):
        data = self.manifest()
        rows = data["declarations"]
        for bad in (True, 1.0, "1", None):
            with self.assertRaises(ValueError):
                validate_manifest({**data, "version": bad})
        for bad in (None, [], rows[1:], [*rows, rows[0]], [*rows, "not a row"],
                    [*rows, self.row("bad", "-1")], [*rows, self.row("bad", "0x01")],
                    [*rows, {**self.row("bad"), "bodyFingerprint": ""}],
                    [*rows, {"name": "untyped"}], [*rows, {**self.row("bad"), "local": 1}]):
            with self.assertRaises(ValueError):
                validate_manifest({**data, "declarations": bad})
        with self.assertRaises(ValueError):
            validate_manifest({**data, "roots": data["roots"][1:]})

    def test_drift_prioritizes_roots_and_lists_every_change_on_request(self):
        old, new = self.manifest(), self.manifest()
        old["declarations"].append(self.row("removed"))
        new["declarations"].extend(self.row(f"added{i}") for i in range(15))
        new["declarations"][0]["bodyFingerprint"] = "42"
        for show_all in (False, True):
            with contextlib.redirect_stdout(io.StringIO()) as output:
                contract.report_drift(json.dumps(old), new, validate_manifest(new), show_all)
            lines = output.getvalue().splitlines()
            self.assertIn("15 added, 1 removed, 1 changed", lines[0])
            self.assertEqual(lines[1], "root " + old["roots"][0])
            self.assertIn('"bodyFingerprint": "42"', lines[3])
            self.assertEqual(sum(line.startswith("dependency ") for line in lines),
                             16 if show_all else 11)
            self.assertEqual("dependency removed" in lines, show_all)
            self.assertEqual("--show-all" in lines[-1], not show_all)

    def test_default_strictly_builds_imports_then_uses_the_same_private_probe(self):
        probe = "scripts/capstoneContract.lean"
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            (root / probe).write_text("import Lean\nimport ToClean.X\nimport SP1Clean.Y\n")
            complete = "Build completed successfully (2 jobs).\n"
            for code, log, proceed in [
                (0, complete, True), (0, "", False), (1, complete, False),
                (0, "Build completed successfully", False),
                (0, "All targets up-to-date (2 jobs).\n", False),
                (0, "stack overflow\n" + complete, False),
                (0, complete + "unexpected output\n", False),
            ]:
                responses = [subprocess.CompletedProcess([], code, log, "")]
                if proceed:
                    # Stop after the invocation. No output file means the audit must still fail.
                    responses.append(subprocess.CompletedProcess([], 0, "", ""))
                with patch.object(sys, "argv", ["check"]), patch.object(contract, "ROOT", root), \
                        patch.object(contract.subprocess, "run", side_effect=responses) as run, \
                        contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(contract.main(), 1)
                expected = [["lake", "--no-cache", "build", "--wfail", "--iofail", "ToClean.X", "SP1Clean.Y"]]
                if proceed:
                    expected.append(["lake", "env", "lean", probe])
                self.assertEqual([c.args[0] for c in run.call_args_list], expected)

    def test_zero_exit_does_not_accept_missing_output_or_stack_overflow(self):
        for diagnostics in ("", "error: stack overflow\n"):
            with patch.object(sys, "argv", ["check", "--no-build"]), \
                    patch.object(contract.subprocess, "run", return_value=
                                 subprocess.CompletedProcess([], 0, diagnostics, "")), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(contract.main(), 1)

    def check_snapshot(self, original_text, compiled, *args):
        def run(_command, **kwargs):
            Path(kwargs["env"]["CAPSTONE_SURFACE_OUT"]).write_text(json.dumps(compiled))
            return subprocess.CompletedProcess([], 0, "", "")

        with tempfile.TemporaryDirectory() as directory:
            snapshot = Path(directory) / "snapshot.json"
            snapshot.write_text(original_text)
            with patch.object(sys, "argv", ["check", "--no-build", *args]), \
                    patch.object(contract, "SNAPSHOT", snapshot), \
                    patch.object(contract, "ROOT", Path(directory)), \
                    patch.object(contract.subprocess, "run", side_effect=run), \
                    contextlib.redirect_stdout(io.StringIO()):
                code = contract.main()
            return code, snapshot.read_text()

    def test_equal_output_is_the_only_accepted_snapshot(self):
        data = self.manifest()
        original = json.dumps(data, indent=2, sort_keys=True) + "\n"
        self.assertEqual(self.check_snapshot(original, data), (0, original))
        for stale in ("", "{", json.dumps(data)):
            self.assertEqual(self.check_snapshot(stale, data), (1, stale))
        data["declarations"].reverse()
        self.assertEqual(self.check_snapshot(original, data), (1, original))

    def test_changed_contract_requires_an_explicit_update(self):
        data = self.manifest()
        original = json.dumps(data, indent=2, sort_keys=True) + "\n"
        data["declarations"][0]["typeFingerprint"] = "2"
        for args in [[], ["--show-all"]]:
            self.assertEqual(self.check_snapshot(original, data, *args), (1, original))
        expected = json.dumps(data, indent=2, sort_keys=True) + "\n"
        self.assertEqual(self.check_snapshot(original, data, "--update"), (0, expected))
        data["declarations"].pop()
        self.assertEqual(self.check_snapshot(original, data, "--update"), (1, original))
