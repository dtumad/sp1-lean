"""Exact compiled lint inventory, including private and generated declaration names."""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_nolints as lint


class LintInventory(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "nolints.json"
        self.known = [["defsWithUnderscore", "generated_name"],
                      ["unusedArguments", "_private.X.0.A.f"], ["docBlame", "gone"]]
        self.original = json.dumps(self.known)
        self.path.write_text(self.original)
        self.responses = {"X": [self.known[1]], "Y": [self.known[0]], "Z": []}

    def replay(self, write, *, code=0, marker=True, stderr=""):
        def run(args, *, cwd, **kwargs):
            driver, no_build, update, root = args
            self.assertEqual((driver, no_build, update), ("driver", "--no-build", "--update"))
            path = Path(cwd) / "scripts/nolints.json"
            self.assertEqual(json.loads(path.read_text()), self.known)
            if self.responses[root] is not None:
                path.write_text(json.dumps(self.responses[root]))
            stdout = f"-- Linting passed for {root}.\n" if marker or root != "Z" else ""
            return subprocess.CompletedProcess(args, code if root == "Z" else 0, stdout, stderr)
        with patch.object(lint.subprocess, "run", side_effect=run), redirect_stdout(io.StringIO()):
            return lint.check("driver", ["X", "Y", "Z"], self.path, write=write)

    def test_refresh_keeps_the_union_and_check_is_read_only(self):
        self.assertEqual(self.replay(False), 1)
        self.assertEqual(self.path.read_text(), self.original)
        self.assertEqual(self.replay(True), 0)
        self.known.pop()
        self.assertEqual(json.loads(self.path.read_text()), self.known)
        self.assertEqual(self.replay(False), 0)

    def test_missing_olean_crash_or_incomplete_output_never_overwrites_the_list(self):
        for kwargs in ({"code": 1}, {"code": 2}, {"marker": False}, {"stderr": "stack overflow"}):
            with self.assertRaises(ValueError):
                self.replay(True, **kwargs)
            self.assertEqual(self.path.read_text(), self.original)

    def test_missing_malformed_duplicate_or_new_pairs_cannot_be_accepted(self):
        for values in (None, {}, [["wrong"]], self.known * 2, [["docBlame", "new"]]):
            self.responses["Z"] = values
            with self.assertRaises(ValueError):
                self.replay(True)
            self.assertEqual(self.path.read_text(), self.original)

    def test_concurrent_change_is_preserved(self):
        def findings(driver, module, original):
            self.path.write_text("manual edit")
            return set()
        with patch.object(lint, "findings", side_effect=findings), redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(ValueError, "changed during lint"):
                lint.check("driver", ["X"], self.path, write=True)
        self.assertEqual(self.path.read_text(), "manual edit")

    def test_restricted_configuration_cannot_prune_other_roots(self):
        roots = ["SP1ToMathlib", "ToClean", "SP1Clean"]
        config = {"lintDriver": "batteries/runLinter", "lintDriverArgs": roots}
        self.assertEqual(lint.lint_roots(config), roots)
        for change in ({"lintDriver": "other"}, {"lintDriverArgs": roots[:-1]},
                       {"lintDriverArgs": [*roots, "--only-modules=list"]}):
            with self.assertRaises(ValueError):
                lint.lint_roots({**config, **change})

    def test_refresh_preserves_existing_order(self):
        self.known.reverse()
        self.original = json.dumps(self.known)
        self.path.write_text(self.original)
        self.assertEqual(self.replay(True), 0)
        self.assertEqual(json.loads(self.path.read_text()), self.known[1:])

    def test_empty_or_duplicate_roots_are_rejected_before_invoking_batteries(self):
        with patch.object(lint.subprocess, "run") as run:
            for roots in ([], [""], ["X", "X"]):
                with self.assertRaises(ValueError):
                    lint.check("driver", roots, self.path, write=True)
        run.assert_not_called()
        self.assertEqual(self.path.read_text(), self.original)
