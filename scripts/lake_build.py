"""Completion checks for nonempty strict Lake builds, in addition to the process exit code."""

import re

DIAGNOSTIC = re.compile(rb"stack overflow|memory_exception|out of memory|internal panic|"
                        rb"std::bad_alloc|segmentation fault|maximum memory consumption", re.I)


def build_complete(output: str, no_build: bool = False) -> bool:
    """Match Lake.Build.Run.reportResult for the requested mode and reject zero-exit crashes."""
    status = "All targets up-to-date" if no_build else "Build completed successfully"
    last_line = output.rstrip().rpartition("\n")[2]
    jobs = r" \((?:1 job|(?:[2-9]|[1-9][0-9]+) jobs)\)\."
    return (re.fullmatch(re.escape(status) + jobs, last_line) is not None
            and not DIAGNOSTIC.search(output.encode()))
