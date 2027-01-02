"""Exercise the validation boundaries without launching Lake or allocating large heaps."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
sys.path.insert(0, str(SCRIPTS / "ci"))
import check_lean_default
import check_native
import run_bounded
import validation


class LeanOnly(unittest.TestCase):
    def setUp(self):
        self.sources = {"ToClean": "", "SP1ToMathlib": "", "SP1Clean.Base": "",
                        "SP1Clean.Chip": "import SP1Clean.Base",
                        "SP1Clean.Isa": "import LeanRV64D.Fns",
                        "SP1Clean.Dependent": "import SP1Clean.Isa",
                        "SP1CleanTest.Small": "import SP1Clean.Chip",
                        "SP1CleanTest.Export": "import Clean.Backends.Program",
                        "SP1CleanTest.Integration.Data": 'def x := include_str "data"',
                        "SP1CleanTest.Other": "import SP1CleanTest.Integration.Data"}

    def test_transitive_boundary_and_minimal_roots(self):
        self.assertEqual(list(check_lean_default.indices(self.sources)), [
            ("SP1Lean", ["SP1Clean.Chip"], 2), ("SP1LeanTest", ["SP1CleanTest.Small"], 1)])

    def test_foreign_proof_inputs_and_unknown_modules_fail(self):
        for body in ('def x := include_str "some.json"', "import SP1Clean.Missing"):
            with self.subTest(body=body), self.assertRaises(ValueError):
                list(check_lean_default.indices({**self.sources, "SP1Clean.Bad": body}))

    def test_focused_public_imports(self):
        sources = {"SP1Clean.Semantics": "public import Sail",
                   "SP1Clean.Circuits": "public import SP1Clean.Proofs.Chips.Add",
                   "SP1Clean.Proofs.Chips.Add": "import Clean.Circuit.Basic",
                   "SP1Clean.Machine": "import SP1Clean.Circuits",
                   "SP1Clean.FormalModel.Contracts.PublicValues": "module",
                   "SP1Clean.Export": ("import SP1Clean.Machine\nimport Clean.Backends.Program\n"
                                       "import SP1Clean.FormalModel.Contracts.PublicValues")}
        check_lean_default.check_entry_points(sources)
        for area, dep in (("Semantics", "SP1Clean.Circuits"), ("Proofs.Chips.Add", "Sail"),
                          ("Circuits", "LeanRV64D.Basic"), ("Machine", "Clean.Backends.Program"),
                          ("Machine", "SP1Clean.Export"), ("Export", "SP1CleanTest.Core"),
                          ("Proofs.Chips.Add", "SP1Clean.FormalModel.Contracts.PublicValues"),
                          ("Export", "SP1Clean.Core"), ("Export", "SP1Clean.Missing")):
            with self.subTest(area=area, dep=dep), self.assertRaises(ValueError):
                check_lean_default.check_entry_points({**sources, f"SP1Clean.{area}": f"import {dep}"})

    def test_standalone_protocol_imports(self):
        sources = {
            "CleanArkLibTest.Protocols": "import CleanArkLibTest.Example",
            "CleanArkLibTest.Example": "import CleanArkLib.Example",
            "CleanArkLib.Example": "public import ToClean.Example",
            "ToClean.Example": "import Clean.Air.FlatEnsemble",
        }
        check_lean_default.check_protocols(sources)
        for body in ("import SP1Clean.Core", "meta import Clean.Backends.Circom", "import Sail",
                     "import ToClean.Missing", 'def x := include_bytes "elf"'):
            with self.subTest(body=body), self.assertRaises(ValueError):
                check_lean_default.check_protocols({**sources, "ToClean.Example": body})

    def test_missing_protocol_index(self):
        with self.assertRaisesRegex(ValueError, "CleanArkLibTest.Protocols"):
            check_lean_default.check_protocols({})


class Changes(unittest.TestCase):
    def test_lean_headers(self):
        header = """-- import Fake
          /- nested /- import Fake -/ -/
          module
          public meta import
            A.B
          import all C
          /-! import Nope -/
          def test := 1"""
        self.assertEqual(list(validation.imports(header)), ["A.B", "C"])
        with self.assertRaises(ValueError):
            list(validation.imports("import «A».B"))

    def test_comments_between_import_tokens(self):
        header = """module
          public /- note /- import Fake -/ -/ import A
          meta -- a private dependency
            import B
          import all/- read private declarations -/ C
          public/- no space -/meta import D
          public section
          def text := "import Wrong" """
        self.assertEqual(list(validation.imports(header)), ["A", "B", "C", "D"])
        for fragment in ("import /- open", "import all/- note -/", "meta /- note -/ import «C»"):
            with self.subTest(fragment=fragment), self.assertRaises(ValueError):
                list(validation.imports(fragment))

    def test_deletion_and_rename(self):
        old, new = "SP1Clean/Old.lean", "SP1Clean/New.lean"
        p = validation.classify({old, new}, [{"stock": {old}}, {"export": {new}}])
        self.assertEqual(p, validation.scope("lean", "full", "stock", "export", "rust"))
        self.assertEqual(validation.native_suites(p), ["smoke", "stock"])

    def test_standalone_globs_and_root_only_boot_client(self):
        protocol = "backends/arklib/CleanArkLib/LogUp/Protocol.lean"
        test = "backends/arklib/CleanArkLibTest/Protocols.lean"
        boot = "backends/arklib/BootTables/BytePlan.lean"
        root = "backends/arklib/BootR1CS.lean"
        shared = "ToClean/Air/UnitBalance.lean"
        files = {protocol, test, boot, root, shared}
        self.assertEqual(validation.standalone_modules(files), {protocol, test})
        self.assertIn("backends/arklib/CheckR1CS.lean", validation.ROOTS["ark"])
        graphs = [{"ark": {protocol, shared}}, {"ark": {protocol, test}}]
        for path in (protocol, test, shared):
            self.assertEqual(validation.classify({path}, graphs), validation.scope("lean", "full", "ark"))
        for path in (boot, root):
            self.assertEqual(validation.classify({path}, graphs), validation.scope("lean", "full"))
        self.assertTrue(validation.classify({boot}, [{"fixtures": {boot}}])["ark"])

    def test_guard_and_unknown_scopes(self):
        self.assertEqual(validation.classify({"docs/architecture.md"}, []), validation.scope())
        self.assertEqual(validation.classify({"SP1Clean/Proofs/One.lean"}, []),
                         validation.scope("full", "lean"))
        for path in ("lakefile.toml", "lean-toolchain", "scripts/ci/validation.py",
                     "new.file", ".github/workflows/lean_action_ci.yml"):
            self.assertEqual(validation.classify({path}, []), validation.exhaustive())

    def test_lean_only_changes_keep_the_full_audit(self):
        for path in ("scripts/examples/BootRelease.lean",
                     "scripts/update_nolints.sh", "scripts/check_nolints.py",
                     "scripts/tests/test_check_nolints.py", "scripts/tests/test_capstone_contract.py"):
            self.assertEqual(validation.classify({path}, []), validation.scope("lean", "full"))

    def test_proof_with_index_and_contract_edits(self):
        proof = "SP1Clean/Export/ElfBootCore.lean"
        paths = {proof, "SP1Clean.lean", "docs/snapshots/capstone-contract.json",
                 "scripts/check_capstone_contract.py", "scripts/capstoneContract.lean", "scripts/nolints.json"}
        plan = validation.classify(paths, [{"stock": {proof}}])
        self.assertEqual(plan, validation.scope("full", "lean", "stock", "rust"))
        self.assertEqual(validation.classify(paths, [{"boot": {"SP1Clean.lean"}}]),
                         validation.scope("full", "lean", "boot"))

    def test_driver_scopes(self):
        for path, lanes in [("scripts/sp1Checks.lean", ["boot", "boundary", "stock", "rust"]),
                            ("scripts/check_backend_gadgets.py", ["gadgets", "ark"]),
                            ("scripts/examples/Add.lean", ["examples"]),
                            ("scripts/examples/BootProtocol.lean", ["boot"]),
                            ("scripts/ensembleExportFixture.lean", ["export", "rust"]),
                            ("scripts/exportBootFixtures.lean", ["fixtures", "ark"])]:
            self.assertEqual(validation.classify({path}, []), validation.scope("lean", "full", *lanes))

    def test_events(self):
        for event, branch in [("workflow_dispatch", "main"), ("push", "ci-testing")]:
            self.assertEqual(validation.select(event, f"refs/heads/{branch}", ""), validation.scope("lean"))
        self.assertEqual(validation.select("schedule", "", ""), validation.exhaustive())
        self.assertEqual(validation.select("workflow_dispatch", "", "", release=True),
                         validation.exhaustive(True))
        self.assertEqual(validation.select("pull_request", "", ""), validation.exhaustive())


class Native(unittest.TestCase):
    def test_empty_duplicate_missing_extra_and_failed(self):
        listing = [f"{s} {c}" for s, c in check_native.cases()]
        check_native.validate_listing(listing)
        for malformed in ([], listing[:-1], listing + listing[:1]):
            with self.assertRaises(ValueError):
                check_native.validate_listing(malformed)
        success = ["PASS x (1 ms)", "0 failed"]
        self.assertEqual(check_native.validate_results(success, ["x"]), {"x": 1})
        for lines in (success[:1], success[1:], success[:1] + success, [], ["FAIL x (2 ms)", "0 failed"]):
            with self.assertRaises(ValueError):
                check_native.validate_results(lines, ["x"])


class ReleaseKey(unittest.TestCase):
    @patch("builtins.print")
    @patch("check_native.invoke")
    def test_only_a_complete_full_key_run_counts(self, invoke, _print):
        message = f"PASS {check_native.FULL_KEY}"
        self.assertNotIn(check_native.FULL_KEY, {case for _, case in check_native.cases()})
        for lines in ([], ["FAIL"], ["PASS wrong_key"], [message, message], [message, "truncated"]):
            invoke.return_value = lines
            with self.assertRaises(ValueError):
                check_native.check_full_key()
        invoke.return_value = [message]
        with patch("check_native.time.monotonic_ns", side_effect=[500, 42_000_500]):
            self.assertEqual(check_native.check_full_key(), 42)
        invoke.assert_called_with(["--full-elf-key"])


@unittest.skipUnless(sys.platform in ("darwin", "linux"), "requires a supported group counter")
class Guard(unittest.TestCase):
    def test_worker_limit_never_overrides_a_smaller_request(self):
        self.assertEqual(run_bounded.worker_count(2, "1"), 1)
        self.assertEqual(run_bounded.worker_count(1, "8"), 1)
        self.assertEqual(run_bounded.worker_count(2, None), 2)
        self.assertEqual(run_bounded.worker_count(2, "default"), 2)

    def test_physical_footprint_limits(self):
        self.assertEqual(run_bounded.memory_limits("scratch", "darwin"), (4, 12))
        self.assertEqual(run_bounded.memory_limits("build", "darwin"), (4, 18))
        self.assertEqual(run_bounded.memory_limits("run", "darwin"), (12, 18))

    def test_linux_counts_shared_mappings(self):
        for mode, cap in (("scratch", 12), ("build", 18), ("run", 18)):
            self.assertEqual(run_bounded.memory_limits(mode, "linux"), (cap, cap))

    def test_exclusive_lock(self):
        with tempfile.TemporaryDirectory() as folder:
            with run_bounded.exclusive(Path(folder)):
                with self.assertRaises(run_bounded.Stopped):
                    with run_bounded.exclusive(Path(folder)):
                        self.fail("double admission")

    def test_group_measurement(self):
        self.assertGreater(dict(run_bounded.monitor()(os.getpgrp()))[os.getpid()], 0)

    def test_limits_and_failed_children(self):
        def check(code, reader, message, timeout=2):
            stats = dict(peak_bytes=0, peak_process_bytes=0)
            with self.assertRaisesRegex(run_bounded.Stopped, message):
                run_bounded.execute([sys.executable, "-c", code], os.environ, reader, 100, timeout,
                                    b"complete", stats)
        check("import time; time.sleep(5)", lambda pid: [(pid, 60), (pid+1, 50)], "process group used")
        check("import time; time.sleep(5)", lambda pid: [(pid, 10)], "deadline", timeout=0.1)
        check("raise SystemExit(2)", lambda pid: [(pid, 10)], "exited")
        check("pass", lambda pid: [(pid, 10)], "missing output")

    def assert_failed_run(self, code, mode, diagnostic):
        with tempfile.TemporaryDirectory() as directory:
            stats = f"dict(mode={mode!r}, peak_bytes=0, peak_process_bytes=0)"
            # Exercise output accounting against an actual pipe without competing for the project lock.
            probe = ("import os,sys,run_bounded as r; "
                     f"r.execute([sys.executable, '-c', {code!r}], os.environ, r.monitor(), "
                     f"r.GIB, 10, b'', {stats})")
            result = subprocess.run([sys.executable, "-c", probe], cwd=directory, capture_output=True,
                                    env={**os.environ, "PYTHONPATH": str(SCRIPTS)})
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(diagnostic, result.stderr)

    def test_crash_with_success_exit(self):
        code = "import sys; sys.stdout.write('stack overflow')"
        self.assert_failed_run(code, "run", b"fatal runtime diagnostic")

    def test_build_needs_a_final_lake_result(self):
        code = "print('Build completed successfully (2 jobs).\\nStarting another target')"
        self.assert_failed_run(code, "build", b"incomplete Lake build")


if __name__ == "__main__":
    unittest.main()
