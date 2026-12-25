"""A stale generated file or incomplete Rust run must never satisfy export validation."""

from pathlib import Path
import hashlib
import subprocess
import os
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_ensemble_export import check_rust_log, exclusive_run, stage_inputs
import check_ensemble_export as exports
import json


class BuildCompletionTests(unittest.TestCase):
    def test_lake_status_matches_requested_mode(self):
        build = "Built ensembleExport\nBuild completed successfully (8193 jobs).\n"
        fresh = "All targets up-to-date (8193 jobs).\n"
        self.assertTrue(exports.build_complete(build, False))
        self.assertTrue(exports.build_complete("Build completed successfully (1 job).", False))
        self.assertTrue(exports.build_complete(fresh, True))
        self.assertFalse(exports.build_complete(build, True))
        self.assertFalse(exports.build_complete(fresh, False))

    def test_shell_driver_preserves_output_and_requires_the_final_marker(self):
        status = "All targets up-to-date (2 jobs).\n"
        script = Path(__file__).resolve().parents[1] / "lake_build.py"
        for output, success in [(status, True), ("stack overflow\n" + status, False),
                                (status + "building the gadget executable\n", False)]:
            result = subprocess.run([sys.executable, script, "--no-build"], input=output,
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode == 0, success)
            self.assertEqual(result.stdout, output)

    def test_incomplete_or_superseded_status_fails(self):
        for log in ("", "All targets up-to-date", "All targets up-to-date (0 jobs).",
                    "Nothing to build.", "All targets up-to-date (1 jobs).", "All targets up-to-date (2 job).",
                    "Stack overflow\nAll targets up-to-date (8193 jobs).",
                    "All targets up-to-date (8193 jobs).\nStack overflow"):
            with self.subTest(log=log):
                self.assertFalse(exports.build_complete(log, True))


class InputStagingTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.source = self.root / "fresh"
        self.source.mkdir()
        self.inputs = self.root / "compile-inputs"

    def stage(self, files):
        hashes = {}
        for name, content in files.items():
            (self.source / name).write_bytes(content)
            hashes[name] = hashlib.sha256(content).hexdigest()
        return stage_inputs(self.source, self.inputs, hashes)

    def test_regeneration_preserves_unchanged_inputs_and_updates_changed_bytes(self):
        self.stage({"a.rs": b"original", "b.json": b"reference"})
        for path in self.inputs.iterdir():
            os.utime(path, ns=(1_000_000_000, 1_000_000_000))
        before = (self.inputs / "b.json").stat()
        result = self.stage({"a.rs": b"changed", "b.json": b"reference"})
        self.assertEqual(result, {"changed": ["a.rs"], "removed": [], "unchanged": 1})
        self.assertEqual((self.inputs / "a.rs").read_bytes(), b"changed")
        after = (self.inputs / "b.json").stat()
        self.assertEqual((after.st_ino, after.st_mtime_ns), (before.st_ino, before.st_mtime_ns))

    def test_removed_artifact_cannot_mask_a_stale_rust_include(self):
        self.stage({"a.rs": b"a", "retired.rs": b"retired"})
        result = self.stage({"a.rs": b"a"})
        self.assertEqual(result["removed"], ["retired.rs"])
        self.assertFalse((self.inputs / "retired.rs").exists())

    def test_missing_or_corrupt_fresh_artifact_does_not_fall_back_to_cache(self):
        self.stage({"a.rs": b"old", "b.rs": b"cached"})
        (self.source / "a.rs").write_bytes(b"new")
        for name in ["missing.rs", "b.rs"]:
            with self.subTest(name=name):
                hashes = {"a.rs": hashlib.sha256(b"new").hexdigest(), name: "0" * 64}
                with self.assertRaises((FileNotFoundError, ValueError)):
                    stage_inputs(self.source, self.inputs, hashes)
                self.assertEqual((self.inputs / "a.rs").read_bytes(), b"old")

    def test_corrupt_cached_file_is_replaced_by_fresh_output(self):
        self.stage({"a.rs": b"correct"})
        (self.inputs / "a.rs").write_bytes(b"corrupt")
        self.assertEqual(self.stage({"a.rs": b"correct"})["changed"], ["a.rs"])
        self.assertEqual((self.inputs / "a.rs").read_bytes(), b"correct")

    def test_second_run_cannot_modify_inputs_while_first_holds_lock(self):
        path = self.root / "inputs.lock"
        with exclusive_run(path):
            with self.assertRaisesRegex(RuntimeError, "already running"):
                with exclusive_run(path):
                    self.fail("concurrent run acquired the same inputs")
        with exclusive_run(path):
            pass


class SharedInventoryTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.expected = ["installed_first.rs", "installed_second.rs"]
        self.record = {"components": [f"shared_component_{i}.rs" for i in range(3)],
                       "assemblies": {"installed_first": [0, 1, 0, 2], "installed_second": [2, 1]}}
        exports.write_json(self.root / "shared_assemblies.json", self.record)
        self.library = self.root / "shared_assemblies.rs"
        self.library.write_text("""#[path = "shared_component_1.rs"]
pub mod shared_component_1;
#[path = "shared_component_2.rs"]
pub mod shared_component_2;
""")
        self.first = self.root / self.expected[0]
        self.first.write_text("""#[path = "shared_component_0.rs"]
pub mod shared_component_0;
pub use self::shared_component_0 as component_0;
pub use shared::shared_component_1 as component_1;
pub use self::shared_component_0 as component_2;
pub use shared::shared_component_2 as component_3;

pub mod verifier {}
""")
        (self.root / self.expected[1]).write_text("""pub use shared::shared_component_2 as component_0;
pub use shared::shared_component_1 as component_1;

pub mod verifier {}
""")

    def test_repeated_slots_share_one_local_declaration(self):
        self.assertEqual(exports.shared_artifact_names(self.root, self.expected),
                         self.record["components"])

    def test_catalog_cannot_omit_a_profile_or_reference_an_unowned_file(self):
        invalid = [
            {"components": ["../external.rs"]},
            {"assemblies": {"installed_first": [0]}},
            {"assemblies": {"installed_first": [0], "installed_second": [3]}},
            {"components": self.record["components"] + ["shared_component_3.rs"]},
        ]
        for change in invalid:
            with self.subTest(change=change):
                exports.write_json(self.root / "shared_assemblies.json", {**self.record, **change})
                with self.assertRaises(ValueError):
                    exports.shared_artifact_names(self.root, self.expected)

    def test_missing_duplicate_misplaced_and_reordered_bindings_fail(self):
        catalog, first = self.library.read_text(), self.first.read_text()
        local = first[:first.index("pub use")]
        for path, changed in [
            (self.library, catalog + local),
            (self.library, catalog.translate(str.maketrans("12", "21"))),
            (self.first, first.removeprefix(local)),
            (self.first, local + first),
            (self.first, first.replace("self::", "shared::")),
            (self.first, first.replace("component_2;", "component_0;")),
            (self.first, first.replace("shared_component_1", "shared_component_2")),
        ]:
            with self.subTest(changed=changed):
                original = path.read_text()
                path.write_text(changed)
                with self.assertRaises(ValueError):
                    exports.shared_artifact_names(self.root, self.expected)
                path.write_text(original)

    def test_every_installed_fixture_is_imported_by_a_registered_rust_test(self):
        profiles = {Path(name).stem for name in exports.artifact_names()
                    if name.startswith("installed_") and name.endswith(".rs")}
        callers = {}
        for target in exports.RUST_TESTS:
            if not target.startswith("assembly_"):
                continue
            source = (exports.ROOT / "rust/sp1-comparison/tests" / f"{target}.rs").read_text()
            imports = re.findall(r"^fixture!\(\w+,\s*(\w+)\);", source, re.MULTILINE)
            self.assertTrue(imports, target)
            for name in imports:
                callers.setdefault(name, set()).add(target)
        self.assertEqual(set(callers), profiles)
        # A fixture may be exercised in multiple binaries, even with a single local module.
        boundaries = {"assembly_boundaries_export", "assembly_stopped_export"}
        self.assertLessEqual(boundaries, callers["installed_assembly"])
        self.assertLessEqual(boundaries | {"assembly_halt_export"}, callers["installed_empty"])
        self.assertLessEqual({"assembly_ordinary_export", "assembly_enter_export"},
                             callers["installed_ordinary_empty"])


class CargoCoverageTests(unittest.TestCase):
    def package(self):
        return {"features": {"inventory": [], "clean-export": [],
                "instruction-export": ["inventory", "clean-export"],
                "assembly-export": ["instruction-export"], "mprotect": ["inventory"]},
                "targets": [{"name": name, "kind": ["test"], "required-features": [
                    "inventory" if name == "release_semantics" else
                    "assembly-export" if name.startswith("assembly_") else "instruction-export"]}
                    for name in [*exports.RUST_TESTS, "release_semantics"]]}

    def test_all_targets_owned_and_enabled(self):
        exports.check_target_coverage(self.package())

    def test_new_auto_discovered_target_cannot_be_silently_omitted(self):
        package = self.package()
        package["targets"].append({"name": "forgotten", "kind": ["test"]})
        with self.assertRaisesRegex(ValueError, "Unassigned or missing"):
            exports.check_target_coverage(package)

    def test_removed_or_duplicated_target_is_rejected(self):
        for targets in (self.package()["targets"][:-1], self.package()["targets"] * 2):
            with self.assertRaisesRegex(ValueError, "Unassigned or missing"):
                exports.check_target_coverage({**self.package(), "targets": targets})

    def test_target_behind_unselected_feature_is_rejected(self):
        package = self.package()
        package["targets"][0]["required-features"] = ["unselected"]
        with self.assertRaisesRegex(ValueError, "disabled"):
            exports.check_target_coverage(package)

    def test_inventory_suite_must_be_enabled_independently(self):
        package = self.package()
        package["targets"][-1]["required-features"] = ["assembly-export"]
        with self.assertRaisesRegex(ValueError, "independent inventory"):
            exports.check_target_coverage(package)


class RustCompletionTests(unittest.TestCase):
    demo = ("Plonky3 verified 130 tables, 1313 rows and 58 public header cells\n"
            "Same proof with final PC advanced by 4 rejected\n")

    def test_demo_requires_both_verifier_outcomes_once(self):
        exports.check_demo_log("Compiling\n" + self.demo)
        for log in (self.demo * 2, self.demo.splitlines()[0] + "\n", self.demo.splitlines()[1] + "\n",
                    self.demo.replace("130", "0"), "warning: generated code\n" + self.demo,
                    self.demo + "unexpected output\n"):
            with self.subTest(log=log), self.assertRaises(ValueError):
                exports.check_demo_log(log)

    @staticmethod
    def binary(name, count):
        return (f"Running tests/{name}.rs (target/{name})\n"
                f"test result: ok. {count} passed; 0 failed; 0 ignored; "
                "0 measured; 0 filtered out; finished in 0.01s\n")

    def test_codegen_profile_is_local_to_the_comparison_crate(self):
        def compare(command, log, env):
            self.assertEqual(command[0], "cargo")
            self.assertEqual(command[2:4], ["--locked", "--release"])
            self.assertEqual([command[i + 1] for i, arg in enumerate(command) if arg == "--config"], [
                "profile.release.package.sp1-clean-comparison.opt-level=0",
                "profile.release.package.sp1-clean-comparison.debug-assertions=false",
            ])
            self.assertEqual(env["RUST_MIN_STACK"], requested or str(8 * 1024 * 1024))
            if command[1] == "run":
                self.assertEqual(command[-2:], ["--example", "addi_to_plonky3"])
                self.assertEqual(command[command.index("--features") + 1], "instruction-export,assembly-export")
                self.assertEqual(log.name, "addi_to_plonky3.log")
                demos.append(log)
                return self.demo
            self.assertEqual(command[1], "test")
            targets = [command[i + 1] for i, arg in enumerate(command) if arg == "--test"]
            return "".join(self.binary(name, exports.RUST_TESTS[name]) for name in targets)

        with tempfile.TemporaryDirectory() as out, patch.object(exports, "check_cargo_targets"), \
                patch.object(exports, "timed_run", side_effect=compare):
            for requested in (None, "16777216"):
                env = {"RUST_MIN_STACK": requested} if requested else {}
                demos = []
                exports.compare_rust(Path(out), env)
                self.assertEqual(len(demos), 1)
                exports.compare_rust(Path(out), env, "assembly_payload_export", "mprotect")
                exports.compare_rust(Path(out), env, "assembly_halt_export", "default")
                self.assertEqual(len(demos), 1)
                exports.compare_rust(Path(out), env, "assembly_payload_export", "default")
                self.assertEqual(len(demos), 2)
                self.assertEqual(env, {"RUST_MIN_STACK": requested} if requested else {})

    def test_requires_each_named_binary_not_just_matching_total_counts(self):
        log = self.binary("first", 3) + self.binary("second", 3)
        self.assertEqual(check_rust_log(log, {"first": 3, "second": 3}),
                         {"first": "target/first", "second": "target/second"})
        with self.assertRaises(ValueError):
            check_rust_log(log.replace("second", "different"), {"first": 3, "second": 3})

    def test_duplicate_partial_filtered_and_warning_runs_fail(self):
        complete = self.binary("first", 3)
        for log in [complete + complete, "Running tests/first.rs (target/first)\n",
                    complete.replace("0 filtered", "1 filtered"),
                    complete + "warning: generated code warning\n"]:
            with self.subTest(log=log), self.assertRaises(ValueError):
                check_rust_log(log, {"first": 3})


class ExportHandoffTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.identity = {"sourceRevision": "head", "sourceDigest": "tree",
                         "cleanRevision": "emitter", "sp1Revision": "release"}
        for target, value in [("artifact_names", ["fixture.rs", "fixture.reference.json"]),
                              ("source_identity", self.identity)]:
            mock = patch.object(exports, target, return_value=value)
            mock.start()
            self.addCleanup(mock.stop)
        self.first, self.second = self.root / "first", self.root / "second"
        self.verified = self.root / "verified"
        for directory in [self.first, self.second]:
            directory.mkdir()
            (directory / "fixture.rs").write_text("generated")
            (directory / "fixture.reference.json").write_text("{}")
            exports.write_json(directory / "generation.json", {
                "source": self.identity, "executable": "driver",
                "artifacts": exports.artifact_hashes(directory),
            })

    def change_record(self, directory, update):
        path = directory / "generation.json"
        record = json.loads(path.read_text())
        update(record)
        exports.write_json(path, record)

    def test_verified_handoff_preserves_and_authenticates_every_artifact(self):
        exports.verify(self.first, self.second, self.verified)
        self.assertEqual(exports.validate_inputs(self.verified), exports.artifact_hashes(self.first))
        (self.verified / "fixture.rs").write_text("changed after comparison")
        with self.assertRaisesRegex(ValueError, "matching deterministic"):
            exports.validate_inputs(self.verified)

    def test_stale_source_or_pins_cannot_be_compared(self):
        for field in self.identity:
            with self.subTest(field=field):
                self.change_record(self.second, lambda r: r["source"].update({field: "stale"}))
                with self.assertRaisesRegex(ValueError, "source/pins"):
                    exports.verify(self.first, self.second, self.verified)
                self.assertFalse(self.verified.exists())
                self.change_record(self.second, lambda r: r.update(source=self.identity))

    def test_different_executables_cannot_claim_determinism(self):
        self.change_record(self.second, lambda r: r.update(executable="other driver"))
        with self.assertRaisesRegex(ValueError, "different exporter"):
            exports.verify(self.first, self.second, self.verified)

    def test_missing_extra_or_corrupt_generation_never_publishes_inputs(self):
        for mutation in ["missing", "extra", "corrupt"]:
            with self.subTest(mutation=mutation):
                target = self.second / "fixture.rs"
                if mutation == "missing":
                    target.unlink()
                elif mutation == "extra":
                    (self.second / "unexpected.rs").write_text("extra")
                else:
                    target.write_text("different bytes")
                with self.assertRaises(ValueError):
                    exports.verify(self.first, self.second, self.verified)
                self.assertFalse(self.verified.exists())
                target.write_text("generated")
                (self.second / "unexpected.rs").unlink(missing_ok=True)

    def test_two_successful_but_different_generations_reject(self):
        (self.second / "fixture.rs").write_text("nondeterministic output")
        self.change_record(self.second, lambda r: r.update(artifacts=exports.artifact_hashes(self.second)))
        with self.assertRaisesRegex(ValueError, "Nondeterministic"):
            exports.verify(self.first, self.second, self.verified)

    def test_one_generation_cannot_be_compared_with_itself(self):
        with self.assertRaisesRegex(ValueError, "independent"):
            exports.verify(self.first, self.first, self.verified)

    def test_unverified_generation_is_not_a_rust_input(self):
        with self.assertRaises(FileNotFoundError):
            exports.validate_inputs(self.first)
        record = json.loads((self.first / "generation.json").read_text())
        exports.write_json(self.first / "provenance.json", record)
        with self.assertRaisesRegex(ValueError, "deterministic"):
            exports.validate_inputs(self.first)


if __name__ == "__main__":
    unittest.main()
