"""The ArkLib adapter audit checks one complete diagnostic per theorem."""

import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("check_fixture", ROOT / "backends/arklib/check_fixture.py")
fixture = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(fixture)


def report(name, axioms, severity="information"):
    return json.dumps({"severity": severity, "data": f"'{name}' depends on axioms: [{axioms}]"}) + "\n"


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
