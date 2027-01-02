"""The proof-closure report groups reachability by module and rejects incomplete reports."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from proof_closure import MAIN_ROOTS, capstone_inputs, group, summarize, unreachable_in, validate


def report(reachable, modules, unreachable=()):
    return {"version": 1, "roots": ["Root.theorem"], "modules": modules, "proofOnly": 0,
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

    def test_selecting_a_production_theorem_skips_test_roots(self):
        snapshot = {"roots": ["T.a", "P.b"], "declarations": [
            {"name": "T.a", "module": "SP1CleanTest.One"},
            {"name": "P.b", "module": "BootTables.Public"}]}
        self.assertEqual(capstone_inputs(snapshot, ["P.b"]), (["P.b"], []))
        self.assertEqual(capstone_inputs(snapshot, ["T.a"]), (["T.a"], ["SP1CleanTest.One"]))
        self.assertEqual(capstone_inputs(snapshot, ["T.helper"]), (["T.helper"], ["SP1CleanTest.One"]))

    def test_backend_owners_come_from_modules_and_include_the_boot_clients(self):
        snapshot = {"roots": ["SP1Clean.Export.BootTables.fact", "Library.fact", "Library.other"],
                    "declarations": [
                        {"name": "SP1Clean.Export.BootTables.fact", "module": "BootTables"},
                        {"name": "Library.fact", "module": "CleanArkLib.Table"},
                        {"name": "Library.other", "module": "CleanArkLib.Machine"},
                        {"name": "Unrelated", "module": "CleanArkLib.Spartan"}]}
        roots, extra = capstone_inputs(snapshot)
        self.assertEqual(roots, snapshot["roots"])
        self.assertEqual(extra, ["CleanArkLib.Machine", "CleanArkLib.Table"])
        self.assertTrue({"BootTables", "BootR1CS"}.issubset(MAIN_ROOTS))

    def test_default_views_must_reach_production_declarations_only_through_proofs(self):
        data = report([("Library.fact", "CleanArkLib.Table")], ["CleanArkLib.Table"])
        validate(data)  # An arbitrary custom root may only be a definition.
        with self.assertRaisesRegex(ValueError, "only through theorem proofs"):
            validate(data, require_proofs=True)
        validate({**data, "proofOnly": 1}, require_proofs=True)
        for invalid in (None, -1, True, 2):
            with self.assertRaises(ValueError):
                validate({**data, "proofOnly": invalid})

    def test_capstone_checks_production_ownership_including_non_root_dependencies(self):
        data = report([("Root.theorem", "BootTables"), ("Helper", "CleanArkLib.Table")],
                      ["BootTables", "CleanArkLib.Table"])
        capstone = {"roots": data["roots"], "declarations": [
            {"name": "Root.theorem", "module": "BootTables", "local": True},
            {"name": "Helper", "module": "CleanArkLib.Table", "local": True},
            {"name": "Upstream", "module": "ArkLib.Table", "local": False},
            {"name": "Check", "module": "SP1CleanTest.One", "local": True}]}
        validate(data, capstone=capstone)
        with self.assertRaisesRegex(ValueError, "roots differ"):
            validate({**data, "roots": ["Other.root"]}, capstone=capstone)
        data["reachable"][-1]["module"] = "BootTables"
        with self.assertRaisesRegex(ValueError, "Helper in CleanArkLib.Table"):
            validate(data, capstone=capstone)

    def test_empty_capstone_cannot_fall_back_to_headlines(self):
        with self.assertRaises(ValueError):
            capstone_inputs({"roots": [], "declarations": []})

    def test_modules_without_reachable_declarations_are_outside(self):
        data = report([("A.x", "SP1Clean.A"), ("A.y", "SP1Clean.A"), ("B.z", "SP1Clean.B")],
                      ["SP1Clean.A", "SP1Clean.B", "SP1Clean.C"], [("C.w", "SP1Clean.C")])
        summary = summarize(data, ["A.x", "C.w"])
        self.assertEqual(summary["outside"], ["SP1Clean.C"])
        self.assertEqual((summary["modules"], summary["inside"], summary["declarations"]), (3, 2, 3))
        self.assertEqual(summary["names"], {"A.x": True, "C.w": False})
        self.assertEqual(summary["reachable_modules"]["SP1Clean.A"], 2)

    def test_unknown_declaration_is_not_a_negative_result(self):
        data = report([("A.x", "SP1Clean.A")], ["SP1Clean.A"])
        with self.assertRaisesRegex(ValueError, "A.typo"):
            summarize(data, ["A.x", "A.typo"])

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
