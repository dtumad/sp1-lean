"""A partial or skipped validation graph must never satisfy the required CI check."""

import copy
import json
import tempfile
import importlib.util
from pathlib import Path
import re
import sys
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
from check_ensemble_export import RUST_TESTS, rust_groups

spec = importlib.util.spec_from_file_location("full_validation", SCRIPTS / "ci/check_full_validation.py")
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)
import validation


class FullValidationTests(unittest.TestCase):
    def setUp(self):
        self.jobs = {name: {"result": "success"} for name in gate.REQUIRED}
        plan = validation.exhaustive()
        self.jobs["guards"]["outputs"] = {"plan": json.dumps(plan)}
        self.jobs["build"]["outputs"] = {
            "full-build": "true", "suites": " ".join(validation.native_suites(plan)), "full-key": "false",
            "audit": "success", "fixtures": "success", "examples": "success", "gadgets": "success",
            "proof": "success", "driver": "success", "replay": "skipped",
        }

    def test_complete_graph_passes(self):
        gate.validate(self.jobs)

    def test_every_non_success_and_missing_job_fails(self):
        for name in gate.REQUIRED:
            for status in ["failure", "cancelled", "skipped", None]:
                with self.subTest(name=name, status=status):
                    jobs = copy.deepcopy(self.jobs)
                    jobs[name]["result"] = status
                    with self.assertRaises(ValueError):
                        gate.validate(jobs)
            jobs = copy.deepcopy(self.jobs)
            del jobs[name]
            with self.assertRaises(ValueError):
                gate.validate(jobs)

    def test_core_build_is_not_full_validation(self):
        for outputs in [{}, {"full-build": "false"}]:
            self.jobs["build"]["outputs"] = outputs
            with self.assertRaisesRegex(ValueError, "scope mismatch"):
                gate.validate(self.jobs)

    def test_workflow_requires_all_jobs_and_every_rust_group(self):
        workflow = (SCRIPTS.parent / ".github/workflows/lean_action_ci.yml").read_text()
        gate_job = workflow.split("  validate-pr:\n", 1)[1]
        needs = re.search(r"needs: \[([^]]+)\]", gate_job)[1]
        self.assertEqual(set(needs.split(", ")), gate.REQUIRED)
        self.assertIn("always()", gate_job)
        rust_job = workflow.split("  export-rust:\n", 1)[1].split("  validate-pr:\n")[0]
        self.assertIn("configuration: [default, mprotect]", rust_job)
        batches = re.findall(r"^          - name: (\w+)\n            groups: ([\w ]+)$", rust_job, re.M)
        self.assertEqual(len({name for name, _ in batches}), len(batches))
        self.assertCountEqual([group for _, members in batches for group in members.split()], list(rust_groups()))
        self.assertIn("FAMILIES: ${{ matrix.batch.groups }}", rust_job)
        self.assertIn('entry="$CONFIGURATION-$group"', rust_job)
        flattened = {name: count for group in rust_groups().values() for name, count in group.items()}
        self.assertEqual(flattened, RUST_TESTS)

    def test_partial_selection_is_enforced(self):
        plan = validation.scope("lean", "full", "stock")
        jobs = {key: {"result": "skipped"} for key in gate.REQUIRED}
        jobs["guards"] = {"result": "success", "outputs": {"plan": json.dumps(plan)}}
        jobs["build"] = {"result": "success", "outputs": {
            "full-build": "true", "suites": "smoke stock", "full-key": "false", "audit": "success",
            "fixtures": "skipped", "examples": "skipped", "gadgets": "skipped",
            "proof": "success", "driver": "success", "replay": "skipped",
        }}
        self.assertFalse(gate.validate(jobs)["exhaustive"])
        jobs["build"]["outputs"]["suites"] = "smoke"
        with self.assertRaises(ValueError):
            gate.validate(jobs)
        jobs["guards"]["outputs"]["plan"] = json.dumps({**plan, "exhaustive": True})
        with self.assertRaises(ValueError):
            gate.validate(jobs)

    def test_ordinary_run_typechecks_driver_without_replay(self):
        for key, value in [("proof", "skipped"), ("driver", "skipped"),
                           ("replay", "success"), ("replay", None)]:
            jobs = copy.deepcopy(self.jobs)
            jobs["build"]["outputs"][key] = value
            with self.subTest(key=key, value=value), self.assertRaisesRegex(ValueError, key):
                gate.validate(jobs)

    def test_release_needs_key_and_all_conditional_steps(self):
        self.jobs["guards"]["outputs"]["plan"] = json.dumps(validation.exhaustive(release=True))
        with self.assertRaisesRegex(ValueError, "release key"):
            gate.validate(self.jobs)
        self.jobs["build"]["outputs"]["full-key"] = "true"
        self.jobs["build"]["outputs"].update(driver="skipped", replay="success")
        self.assertTrue(gate.validate(self.jobs)["release"])
        for step in ("fixtures", "examples", "gadgets", "audit", "proof", "replay"):
            jobs = copy.deepcopy(self.jobs)
            jobs["build"]["outputs"][step] = "skipped"
            with self.assertRaisesRegex(ValueError, step):
                gate.validate(jobs)

    def test_matrix_receipts_require_both_configurations_on_this_sha(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for config in ("default", "mprotect"):
                path = root / f"{config}-test"
                path.write_text(f"head {path.name}\n")
            gate.check_matrix(root, "head", ["test"])
            with self.assertRaises(ValueError):
                gate.check_matrix(root, "wrong", ["test"])
            path.unlink()
            with self.assertRaises(ValueError):
                gate.check_matrix(root, "head", ["test"])

    def test_artifact_handoffs_survive_rerunning_only_failed_jobs(self):
        workflow = (SCRIPTS.parent / ".github/workflows/lean_action_ci.yml").read_text()
        downloads = re.findall(r"uses: actions/download-artifact@v4\n        with:\n          name: (.+)", workflow)
        self.assertEqual(len(downloads), 4)
        for name in downloads:
            self.assertIn("github.run_id", name)
            self.assertNotIn("github.run_attempt", name)
        for stem in ["driver", "${{ matrix.generation }}", "verified"]:
            self.assertIn("name: ensemble-" + stem + "-${{ github.run_id }}\n          overwrite: true", workflow)


if __name__ == "__main__":
    unittest.main()
