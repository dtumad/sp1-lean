#!/usr/bin/env python3
"""Check the compiled native driver against the reviewed suite and case inventory."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
DRIVER = ROOT / ".lake/build/bin/sp1Checks"
INVENTORY = json.loads((ROOT / "scripts/native_checks.json").read_text())
FULL_KEY = "StockPreprocessing.full_elf_key"


def cases():
    rows = [(suite, case) for suite, names in INVENTORY.items() for case in names]
    if not rows or not all(INVENTORY.values()) or len({key for _, key in rows}) != len(rows):
        raise ValueError("empty suite or duplicate native check")
    return rows


def validate_listing(lines):
    if lines != [f"{suite} {name}" for suite, name in cases()]:
        raise ValueError("sp1Checks --list disagrees with scripts/native_checks.json")


def validate_results(lines, names):
    if not names or not lines or lines[-1] != "0 failed":
        raise ValueError("empty or incomplete native run")
    timings = {}
    for line in lines[:-1]:
        match = re.fullmatch(r"PASS (\S+) \((\d+) ms\)", line)
        if not match or match[1] in timings:
            raise ValueError(f"invalid native result: {line[:150]}")
        timings[match[1]] = int(match[2])
    if list(timings) != names:
        raise ValueError(f"native test inventory mismatch, expected {names}, ran {list(timings)}")
    return timings


def invoke(args, verbose=True):
    command = [str(DRIVER), *args]
    lines = []
    with subprocess.Popen(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True) as child:
        for line in child.stdout:
            if verbose:
                print(line, end="", flush=True)
            if len(lines) <= len(cases()) + 1:
                lines.append(line.rstrip("\r\n")[:1024])
        if child.wait():
            raise subprocess.CalledProcessError(child.returncode, command)
    return lines


def check_full_key():
    """Require the release-only driver's complete reply and time the entire invocation."""
    print(f"Checking {FULL_KEY}", flush=True)
    start = time.monotonic_ns()
    if invoke(["--full-elf-key"]) != [f"PASS {FULL_KEY}"]:
        raise ValueError("incomplete full ELF key check")
    return (time.monotonic_ns() - start) // 1_000_000


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suites", nargs="*", help="default: all regular suites")
    parser.add_argument("--full-elf-key", action="store_true", help="also recompute the large stock key")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if set(args.suites) - INVENTORY.keys() or len(args.suites) != len(set(args.suites)):
        parser.error(f"expected distinct suite names from {list(INVENTORY)}")
    validate_listing(invoke(["--list"], False))
    timings = {}
    for suite in args.suites or [None]:
        names = [key for group, key in cases() if suite is None or group == suite]
        timings.update(validate_results(invoke(["--suite", suite] if suite else []), names))
    if args.full_elf_key:
        timings[FULL_KEY] = check_full_key()
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps({"milliseconds": timings, "fullKey": args.full_elf_key},
                                          indent=2) + "\n")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"FAIL: {error}")
