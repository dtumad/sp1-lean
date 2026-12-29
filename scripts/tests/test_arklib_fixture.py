"""Check every ArkLib theorem diagnostic and witness decision, including negative cases."""

import importlib.util
import json
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("check_fixture", ROOT / "backends/arklib/check_fixture.py")
fixture = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(fixture)


def report(name, axioms, severity="information"):
    return json.dumps({"severity": severity, "data": f"'{name}' depends on axioms: [{axioms}]"}) + "\n"


class StandaloneBuild(unittest.TestCase):
    def test_strict_replay_uses_the_entire_trust_inventory(self):
        modules = ["CleanArkLib", "CleanArkLib.LogUp.Claim",
                   "CleanArkLibTest", "CleanArkLibTest.LogUp.Claim"]
        result = subprocess.CompletedProcess([], 0, "All targets up-to-date (4 jobs).\n")
        with patch.object(fixture, "scope_modules", return_value=(modules, modules)) as scope:
            with patch.object(fixture.subprocess, "run", return_value=result) as run:
                fixture.check_build()
        scope.assert_called_once_with("arklib")
        self.assertEqual(run.call_args.args[0], [
            "lake", "--no-cache", "--no-build", "build", "--wfail", "--iofail",
            *("+" + name for name in modules),
        ])
        self.assertEqual(run.call_args.kwargs["cwd"], fixture.PACKAGE)

    def test_incomplete_stale_or_crashed_replay_fails(self):
        done = "All targets up-to-date (4 jobs).\n"
        for code, output in [(0, ""), (1, done), (0, "Build completed successfully (4 jobs)."),
                             (0, "Stack overflow\n" + done)]:
            result = subprocess.CompletedProcess([], code, output)
            with self.subTest(code=code, output=output), self.assertRaises(RuntimeError):
                with patch.object(fixture.subprocess, "run", return_value=result):
                    fixture.check_build()


class AxiomReports(unittest.TestCase):
    def test_wrapped_list_is_one_report(self):
        fixture.check_axiom_reports(["A", "B"], report("A", "propext,\n Classical.choice,\n Quot.sound")
                                     + report("B", "Quot.sound"))

    def test_every_result_must_match_its_declaration(self):
        good = report("A", "propext")
        for text in ["", good + good, report("B", "propext"), report("A", "propext", "warning"),
                     report("A", "propext,\n sorryAx"), report("A", "trustMe"), "truncated"]:
            with self.subTest(text=text), self.assertRaises((RuntimeError, ValueError)):
                fixture.check_axiom_reports(["A"], text)


class Batches(unittest.TestCase):
    # A public-input mutation must check the original witness twice against distinct vectors.
    def setUp(self):
        self.paths = [(Path("public"), Path("witness"), True),
                      (Path("changed"), Path("witness"), False)]
        self.accept = "0 ArkLib R1CS accepted\n"
        self.reject = "1 ArkLib R1CS rejected\n"

    def test_repeated_witness_keeps_public_order(self):
        result = subprocess.CompletedProcess([], 0, self.accept + self.reject, "")
        with patch.object(fixture.subprocess, "run", return_value=result) as run:
            fixture.check_batch(Path("sample"), self.paths)
        self.assertEqual(run.call_args.args[0][-6:], [
            "--batch", Path("sample/circuit.r1cs.json"), Path("public"), Path("witness"),
            Path("changed"), Path("witness")])

    def test_incomplete_or_misordered_results_fail(self):
        good = self.accept + self.reject
        for output in ["", self.accept, self.reject + self.accept, 2 * self.accept, good + self.reject,
                       good.replace("rejected", "accepted"), good.replace("1 ArkLib", "0 ArkLib")]:
            result = subprocess.CompletedProcess([], 0, output, "")
            with self.subTest(output=output), patch.object(fixture.subprocess, "run", return_value=result):
                with self.assertRaises(RuntimeError):
                    fixture.check_batch(Path("sample"), self.paths)

    def test_process_failure_and_invalid_expectations_fail(self):
        for status, error in [(1, ""), (0, "warning")]:
            result = subprocess.CompletedProcess([], status, self.accept + self.reject, error)
            with self.subTest(status=status), patch.object(fixture.subprocess, "run", return_value=result):
                with self.assertRaises(RuntimeError):
                    fixture.check_batch(Path("sample"), self.paths)
        for invalid in [[], [(Path("public"), Path("witness"), 1)]]:
            with self.assertRaises(ValueError):
                fixture.check_batch(Path("sample"), invalid)
