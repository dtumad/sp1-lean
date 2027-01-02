#!/usr/bin/env python3
"""Validate the selected CI graph and every expected Rust matrix result."""

import json
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from validation import FLAGS, INTEGRATIONS, native_suites

EXPORT = {"export-generate", "export-verify", "export-rust"}
REQUIRED = {"guards", "build", "ark", "rust", "sail"} | EXPORT


def validate(jobs):
    if set(jobs) != REQUIRED:
        raise ValueError(f"Incomplete validation graph: {set(jobs) ^ REQUIRED}")
    outputs = jobs["guards"].get("outputs", {})
    plan = json.loads(outputs.get("plan", "null"))
    if not isinstance(plan, dict) or set(plan) != FLAGS or any(type(v) is not bool for v in plan.values()):
        raise ValueError("missing or malformed validation scope")
    if not plan["full"] and any(plan[k] for k in INTEGRATIONS | {"release", "exhaustive"}):
        raise ValueError("partial build cannot run integrations")
    if plan["full"] and not plan["lean"] or plan["release"] and not plan["exhaustive"]:
        raise ValueError("inconsistent validation scope")
    if plan["exhaustive"] and not all(plan[k] for k in INTEGRATIONS):
        raise ValueError("incomplete exhaustive validation")
    expected = {"guards"}
    if plan["lean"]:
        expected.add("build")
    if plan["export"]:
        expected.update(EXPORT)
    expected.update(k for k in ("ark", "rust", "sail") if plan[k])
    for name, job in jobs.items():
        wanted = "success" if name in expected else "skipped"
        if job.get("result") != wanted:
            raise ValueError(f"{name}: expected {wanted}, got {job.get('result')}")
    if plan["lean"]:
        actual = jobs["build"].get("outputs", {})
        if actual.get("full-build") != str(plan["full"]).lower():
            raise ValueError("Lean build scope mismatch")
        if plan["full"] and actual.get("suites") != " ".join(native_suites(plan)):
            raise ValueError("native suite mismatch")
        if plan["full"] and actual.get("full-key") != str(plan["release"]).lower():
            raise ValueError("release key check mismatch")
        required = {step: plan[step] for step in ("fixtures", "examples", "gadgets")}
        required.update(audit=plan["full"], proof=plan["full"],
                        driver=plan["full"] and not plan["release"], replay=plan["release"])
        for step, selected in required.items():
            if actual.get(step) != ("success" if selected else "skipped"):
                raise ValueError(f"unexpected or missing {step} outcome")
    return plan


def check_matrix(folder, revision, groups):
    expected = {f"{config}-{group}" for group in groups for config in ("default", "mprotect")}
    actual = {path.name for path in folder.iterdir()}
    if actual != expected:
        raise ValueError(f"Rust matrix mismatch: {actual ^ expected}")
    for name in expected:
        if (folder / name).read_text().strip() != f"{revision} {name}":
            raise ValueError(f"invalid matrix receipt: {name}")


if __name__ == "__main__":
    plan = validate(json.loads(os.environ["REQUIRED_JOBS"]))
    if plan["export"]:
        sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
        from check_ensemble_export import rust_groups
        check_matrix(Path(".lake/ci/receipts"), os.environ["GITHUB_SHA"], rust_groups())
    print("PASS: all selected jobs and native suites completed")
