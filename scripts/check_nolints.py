"""Audit the exact union of the configured Batteries lints after a full build."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from lean_flags import load_lakefile


ROOT = Path(__file__).resolve().parents[1]


def pairs(text):
    values = json.loads(text)
    if not isinstance(values, list) or any(
            not isinstance(row, list) or len(row) != 2 or
            not all(isinstance(item, str) and item for item in row)
            for row in values):
        raise ValueError("expected an array of [linter, declaration] pairs")
    result = {tuple(row) for row in values}
    if len(result) != len(values):
        raise ValueError("duplicate nolints entry")
    return result


def lint_roots(config):
    """Never let a temporary core-only Lake configuration prune the full inventory."""
    if config.get("lintDriver") != "batteries/runLinter":
        raise ValueError("review changed lint driver")
    roots = config.get("lintDriverArgs")
    if not isinstance(roots, list) or set(roots) != {"SP1Clean", "ToClean", "SP1ToMathlib"}:
        raise ValueError("review changed environment lint coverage before refreshing nolints")
    return roots


def findings(driver, module, original):
    # Batteries writes unfiltered results before checking them against the
    # input file. With our known findings as input, only exit zero is valid.
    with tempfile.TemporaryDirectory(prefix="sp1-lint-") as tmp:
        path = Path(tmp) / "scripts/nolints.json"
        path.parent.mkdir()
        # Leading whitespace parses as JSON but cannot be emitted by Json.pretty.
        seed = " " + original
        path.write_text(seed)
        result = subprocess.run([driver, "--no-build", "--update", module],
                                cwd=tmp, capture_output=True, text=True)
        marker = f"-- Linting passed for {module}."
        if result.returncode or marker not in result.stdout.splitlines() or result.stderr:
            raise ValueError(f"lint failed for {module}\n{result.stdout}{result.stderr}")
        data = path.read_text()
        if data == seed:
            raise ValueError(f"missing findings for {module}")
        return pairs(data)


def check(driver, roots, path, *, write):
    if not roots or not all(isinstance(m, str) and m for m in roots) or len(set(roots)) != len(roots):
        raise ValueError("expected distinct lint roots")
    original = path.read_text()
    known = pairs(original)
    actual = set()
    for root in roots:
        result = findings(driver, root, original)
        print(f"{root} reported {len(result)} known lint findings", flush=True)
        actual.update(result)
    if actual - known:
        raise ValueError(f"new lint findings: {sorted(actual - known)}")
    stale = known - actual
    if not stale:
        print(f"PASS: lint inventory matches all {len(roots)} roots ({len(actual)} entries)")
        return 0
    if not write:
        for linter, name in sorted(stale):
            print(f"stale {linter} {name}")
        return 1
    # Stage the update alongside the destination so failure cannot leave a
    # partial or single-root list in the checkout.
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        output = Path(tmp) / path.name
        # Preserve the reviewed order so a refresh consists only of deletions.
        retained = (row for row in json.loads(original) if tuple(row) in actual)
        body = ",\n ".join(json.dumps(row, ensure_ascii=False) for row in retained)
        output.write_text(f"[{body}]\n")
        shutil.copymode(path, output)
        if path.read_text() != original:
            raise ValueError(f"{path.name} changed during lint")
        output.replace(path)
    print(f"PASS: removed {len(stale)} stale entries after checking all {len(roots)} roots")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("--check", action="store_true", help="report stale entries without writing")
    args = parser.parse_args()
    # Lake configures the search paths from the package root. Pass their
    # absolute forms to Batteries when changing its working directory.
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
        if key in os.environ:
            os.environ[key] = os.pathsep.join(os.path.abspath(x) for x in os.environ[key].split(os.pathsep))
    config = load_lakefile(str(ROOT / "lakefile.toml"))
    return check(args.driver.resolve(strict=True), lint_roots(config),
                 ROOT / "scripts/nolints.json", write=not args.check)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError) as exc:
        raise SystemExit(f"FAIL: {exc}")
