"""The proof-closure report groups reachability by module and rejects incomplete reports."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from proof_closure import capstone_inputs, group, summarize, unreachable_in, validate


def report(reachable, modules, unreachable=()):
    return {"version": 1, "roots": ["Root.theorem"], "modules": modules,
            "reachable": [{"name": name, "module": module} for name, module in reachable],
            "unreachable": [{"name": name, "module": module} for name, module in unreachable]}


class ProofClosureTests(unittest.TestCase):
    def test_only_test_owners_of_roots_are_imported(self):
        snapshot = {"roots": ["T.a", "P.b", "T.c"], "declarations": [
            {"name": "T.a", "module": "SP1CleanTest.One"},
            {"name": "T.c", "module": "SP1CleanTest.One"},
            {"name": "T.unrelated", "module": "SP1CleanTest.Other"},
            {"name": "P.b", "module": "SP1Clean.Production"}]}
        self.assertEqual(capstone_inputs(snapshot), (snapshot["roots"], ["SP1CleanTest.One"]))

    def test_empty_capstone_cannot_fall_back_to_headlines(self):
        with self.assertRaises(ValueError):
            capstone_inputs({"roots": [], "declarations": []})

    def test_modules_without_reachable_declarations_are_outside(self):
        data = report([("A.x", "SP1Clean.A"), ("A.y", "SP1Clean.A"), ("B.z", "SP1Clean.B")],
                      ["SP1Clean.A", "SP1Clean.B", "SP1Clean.C"])
        summary = summarize(data, ["A.x", "C.w"])
        self.assertEqual(summary["outside"], ["SP1Clean.C"])
        self.assertEqual((summary["modules"], summary["inside"], summary["declarations"]), (3, 2, 3))
        self.assertEqual(summary["names"], {"A.x": True, "C.w": False})
        self.assertEqual(summary["reachable_modules"]["SP1Clean.A"], 2)

    def test_incomplete_reports_are_rejected(self):
        validate(report([], ["SP1Clean.A"]))
        for broken in ({"version": 2, "roots": ["r"], "modules": ["m"], "reachable": []},
                       {"version": 1, "roots": [], "modules": ["m"], "reachable": []},
                       {"version": 1, "roots": ["r"], "modules": [], "reachable": []},
                       {"version": 1, "roots": ["r"], "modules": ["m"], "reachable": []},
                       {"version": 1, "roots": ["r"], "modules": ["m"]}):
            with self.assertRaises(ValueError):
                validate(broken)

    def test_unreachable_listing_hides_compiler_auxiliaries(self):
        data = report([], ["SP1Clean.A"], [("A.dead", "SP1Clean.A"), ("A.dead.match_1", "SP1Clean.A"),
                                           ("A.Shape.casesOn", "SP1Clean.A"), ("A.Shape.mk._flat_ctor", "SP1Clean.A"),
                                           ("A.f._redArg._boxed", "SP1Clean.A"), ("B.other", "SP1Clean.B")])
        self.assertEqual(unreachable_in(data, "SP1Clean.A"), ["A.dead"])

    def test_grouping_uses_the_first_two_components(self):
        self.assertEqual(group(["SP1Clean.Soundness.A", "SP1Clean.Soundness.B", "SP1Clean.Model.C"]),
                         {"SP1Clean.Model": ["C"], "SP1Clean.Soundness": ["A", "B"]})


if __name__ == "__main__":
    unittest.main()
