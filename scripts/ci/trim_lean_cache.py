#!/usr/bin/env python3
"""Measure or discard Lake's transient Lean inputs after the build has stopped."""

import argparse
from pathlib import Path


def trim(root: Path, apply: bool) -> tuple[int, int]:
    # Lake writes the setup file immediately before elaborating a module.
    # Keep the outputs and traces used by --no-build and diagnostic replay.
    lake = root.resolve() / ".lake"
    count = size = 0
    for folder in (lake, *(lake / "packages").glob("*/.lake")):
        ir = folder / "build" / "ir"
        if not ir.is_dir() or ir.resolve() != ir:
            continue
        for path in ir.rglob("*.setup.json"):
            if path.is_symlink() or not path.is_file():
                continue
            # Skip files without the corresponding compiler output.
            module = path.name.removesuffix(".setup.json")
            if not path.with_name(module + ".c").is_file():
                continue
            count += 1
            size += path.stat().st_size
            if apply:
                path.unlink()
    return count, size


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true", help="delete the inputs instead of reporting their size")
    args = parser.parse_args()
    count, size = trim(Path(__file__).resolve().parents[2], args.apply)
    print(f"{'Discarded' if args.apply else 'Found'} {count} compiler setup files ({size:,} bytes)")


if __name__ == "__main__":
    main()
