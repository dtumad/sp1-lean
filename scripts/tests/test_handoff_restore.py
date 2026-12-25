"""Regressions for scripts/ci/handoff_restore.py: which hand-off a run may use, and when to wait."""

import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


SPEC = importlib.util.spec_from_file_location(
    "handoff_restore", Path(__file__).resolve().parents[1] / "ci" / "handoff_restore.py"
)
hr = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(hr)

A, B = "a" * 40, "b" * 40
PARENT = {"id": 23, "event": "pull_request", "head_sha": A, "head_repository": {"full_name": "owner/repo"}}


class ManifestTests(unittest.TestCase):
    def test_manifest_requires_all_local_pins(self):
        expected = b"".join(f"hash  {key}\n".encode() for key in hr.INPUTS)
        with tempfile.TemporaryDirectory() as tmp, patch.object(hr.subprocess, "check_output", return_value=expected):
            manifest = Path(tmp) / "manifest"
            manifest.write_bytes(expected)
            hr.check_inputs(manifest)
            for bad in [b"", expected.splitlines(keepends=True)[0], expected + b"extra\n",
                        expected.replace(b"hash", b"wrong")]:
                manifest.write_bytes(bad)
                with self.assertRaises(OSError):
                    hr.check_inputs(manifest)


class WantedShaTests(unittest.TestCase):
    def test_main_merge_uses_second_parent(self):
        self.assertEqual(hr.wanted_sha("main", None, [A, B]), B)

    def test_main_non_merge_has_none(self):
        self.assertIsNone(hr.wanted_sha("main", None, [A]))

    def test_stacked_pr_uses_first_parent(self):
        self.assertEqual(hr.wanted_sha("pr", "claude/parent", [A, B]), A)

    def test_pr_on_main_uses_lineage_cache(self):
        self.assertIsNone(hr.wanted_sha("pr", "main", [A, B]))
        self.assertIsNone(hr.wanted_sha("pr", None, [A, B]))


class DecideTests(unittest.TestCase):
    def decide(self, artifacts, runs):
        return hr.decide(artifacts, runs, "owner/repo", A)

    def test_untrusted_producer_falls_back(self):
        artifact = {"id": 1, "name": hr.ARTIFACT_PREFIX + A, "workflow_run": {"id": 23}}
        run = dict(PARENT, status="completed", conclusion="success")
        self.assertEqual(self.decide([artifact], [run]), ("restore", 1))
        for change in ({"id": 99}, {"conclusion": "failure"}, {"conclusion": "cancelled"},
                       {"event": "push"}, {"head_sha": B}, {"head_repository": None},
                       {"head_repository": {"full_name": "elsewhere/repo"}}):
            self.assertEqual(self.decide([artifact], [{**run, **change}]), ("fallback", None))
        self.assertEqual(self.decide([artifact], []), ("fallback", None))

    def test_newest_live_artifact_is_restored(self):
        arts = [{"id": 1, "created_at": "2026-11-17T01:00:00Z"}, {"id": 2, "created_at": "2026-11-17T02:00:00Z"},
                {"id": 3, "created_at": "2026-11-17T03:00:00Z", "expired": True}]
        for art in arts:
            art.update(name=hr.ARTIFACT_PREFIX + A, workflow_run={"id": 42})
        run = dict(PARENT, id=42, status="completed", conclusion="success")
        self.assertEqual(self.decide(arts, [run]), ("restore", 2))

    def test_running_parent_waits(self):
        for status in ("queued", "in_progress", "waiting", "pending", "requested"):
            with self.subTest(status=status):
                self.assertEqual(self.decide([], [dict(PARENT, status=status)]), ("wait", None))

    def test_ineligible_runs_never_delay_fallback(self):
        run = dict(PARENT, status="in_progress")
        for change in ({"id": None}, {"event": "push"}, {"event": "workflow_dispatch"}, {"head_sha": B},
                       {"head_repository": None}, {"head_repository": {"full_name": "elsewhere/repo"}}):
            with self.subTest(change=change):
                self.assertEqual(self.decide([], [{**run, **change}]), ("fallback", None))
        self.assertEqual(self.decide([], [{"status": "queued"}]), ("fallback", None))

    def test_upload_waits_for_workflow_success(self):
        artifact = {"id": 1, "name": hr.ARTIFACT_PREFIX + A, "workflow_run": {"id": 23}}
        running = dict(PARENT, status="in_progress")
        self.assertEqual(self.decide([artifact], [running]), ("wait", None))
        passed = dict(PARENT, status="completed", conclusion="success")
        self.assertEqual(self.decide([artifact], [passed, dict(running, id=24)]), ("restore", 1))

    def test_finished_parent_without_artifact_falls_back(self):
        run = dict(PARENT, status="completed", conclusion="success")
        self.assertEqual(self.decide([], [run]), ("fallback", None))
        expired = {"id": 4, "name": hr.ARTIFACT_PREFIX + A, "workflow_run": {"id": 23}, "expired": True}
        self.assertEqual(self.decide([expired], [run, dict(PARENT, id=24, event="push", status="queued")]),
                         ("fallback", None))


if __name__ == "__main__":
    unittest.main()
