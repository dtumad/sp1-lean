#!/usr/bin/env python3
"""Run one bounded SP1 process group across worktrees. Linux and macOS, Python 3.9+.

Examples (from the project root):
  python3 scripts/run_bounded.py build ToClean.Air.EnsembleCheck
  python3 scripts/run_bounded.py scratch .lake/dev/probe.lean
  python3 scripts/run_bounded.py run .lake/build/bin/sp1Checks --suite smoke

Lake owns the build. As in leanVM's formal/lake-build.py we budget memory separately
from elaborator threads, and count physical footprint on macOS. These are sampled
limits. On Linux we conservatively sum RSS including shared mappings.
"""
from __future__ import annotations

import argparse
import contextlib
import ctypes
import fcntl
import json
import math
import os
from pathlib import Path
import selectors
import shutil
import signal
import subprocess
import sys
import tempfile
import time

from lake_build import DIAGNOSTIC, build_complete
from lean_flags import flags_for, load_lakefile

ROOT = Path(__file__).resolve().parents[1]
GIB = 1024 ** 3


class Stopped(Exception):
    """A guard failed, even if the child exited successfully."""


def mac_usage(group):
    lib = ctypes.CDLL("/usr/lib/libproc.dylib", use_errno=True)
    size = 64
    while True:
        pids = (ctypes.c_int * size)()
        # PROC_PGRP_ONLY. proc_listpids returns the number of bytes written.
        n = lib.proc_listpids(2, group, pids, ctypes.sizeof(pids))
        if n < 0:
            raise OSError(ctypes.get_errno(), "cannot enumerate process group")
        if n < ctypes.sizeof(pids):
            break
        size *= 2
    for pid in pids[:n // ctypes.sizeof(ctypes.c_int)]:
        usage = (ctypes.c_uint64 * 12)()  # rusage_info_v0, ri_phys_footprint is word 9
        if lib.proc_pid_rusage(pid, 0, usage):
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                continue
            raise OSError(ctypes.get_errno(), f"cannot measure pid {pid}")
        yield pid, usage[9]


def linux_usage(group):
    page = os.sysconf("SC_PAGE_SIZE")
    for path in Path("/proc").glob("[0-9]*/stat"):
        try:
            fields = path.read_bytes().rsplit(b") ", 1)[1].split()
        except (FileNotFoundError, ProcessLookupError):
            continue
        if int(fields[2]) == group:
            yield int(path.parent.name), int(fields[21]) * page


def monitor():
    if sys.platform == "darwin":
        read = mac_usage
    elif sys.platform == "linux":
        read = linux_usage
    else:
        raise Stopped("process monitoring requires macOS or Linux")
    if dict(read(os.getpgrp())).get(os.getpid(), 0) <= 0:
        raise Stopped("process group memory monitoring unavailable")
    return read


@contextlib.contextmanager
def exclusive(directory):
    with (directory / "sp1-run.lock").open("a+") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            lock.seek(0)
            raise Stopped(f"another SP1 task holds the lock ({lock.read().strip()})") from exc
        lock.seek(0)
        lock.truncate()
        lock.write(f"pid {os.getpid()}, {ROOT}\n")
        lock.flush()
        yield


def stop(child):
    # A failed parent can leave grandchildren holding the pipe or running quietly.
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(child.pid, sig)
        except ProcessLookupError:
            break
        except PermissionError:
            # Some macOS sandboxes allow signals to individual children only.
            read = mac_usage if sys.platform == "darwin" else linux_usage
            for pid, _ in read(child.pid):
                with contextlib.suppress(ProcessLookupError):
                    if os.getpgid(pid) == child.pid:
                        os.kill(pid, sig)
        if sig == signal.SIGTERM:
            time.sleep(0.25)
    child.wait(timeout=5)


def execute(command, env, read, limit, timeout, expect, stats):
    start = time.monotonic()
    child = subprocess.Popen(command, env=env, start_new_session=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, bufsize=0)
    tail = b""
    seen = not expect
    next_sample = start
    try:
        with selectors.DefaultSelector() as selector:
            selector.register(child.stdout, selectors.EVENT_READ)
            while True:
                now = time.monotonic()
                if now - start > timeout:
                    raise Stopped(f"deadline exceeded ({timeout}s)")
                if now >= next_sample:
                    sizes = [size for _, size in read(child.pid)]
                    if not sizes and child.poll() is None:
                        raise Stopped("lost process group monitoring")
                    used = sum(sizes)
                    stats["peak_bytes"] = max(stats["peak_bytes"], used)
                    stats["peak_process_bytes"] = max([stats["peak_process_bytes"], *sizes])
                    if used > limit:
                        raise Stopped(f"process group used {used / GIB:.2f} GiB, limit {limit / GIB:g}")
                    next_sample = now + 0.2
                if not selector.get_map():
                    if child.poll() is not None:
                        break
                    time.sleep(0.05)
                elif selector.select(0.1):
                    data = child.stdout.read(65536)
                    if not data:
                        selector.unregister(child.stdout)
                        continue
                    sys.stdout.buffer.write(data)
                    sys.stdout.buffer.flush()
                    window = tail + data
                    if DIAGNOSTIC.search(window):
                        raise Stopped("fatal runtime diagnostic")
                    seen = seen or expect in window
                    tail = window[-max(256, len(expect)):]
        status = child.wait(timeout=max(0.01, timeout - (time.monotonic() - start)))
        if status:
            raise Stopped(f"command exited {status}")
        if not seen:
            raise Stopped(f"missing output {expect!r}")
        # Lake can print successful intermediate builds before a failed final target.
        if stats.get("mode") == "build" and not build_complete(
                tail.decode(errors="replace"), "--no-build" in command):
            raise Stopped("incomplete Lake build")
        if any(size for _, size in read(child.pid)):
            raise Stopped("process group still active")
    except BaseException:
        stop(child)
        raise
    finally:
        child.stdout.close()
        stats["seconds"] = round(time.monotonic() - start, 3)


def memory_limits(mode: str, platform: str) -> tuple[int, int]:
    """Default and maximum requested group footprint in GiB."""
    ceiling = 12 if mode == "scratch" else 18
    # On macOS the charge is physical memory. Leave room for independent
    # checkouts. Rust comparisons and environment-wide lint need more than
    # Lean compilation. Linux counts shared pages once per mapping.
    if platform == "darwin":
        return (12 if mode == "run" else 4), ceiling
    return ceiling, ceiling


def worker_count(ceiling: int, requested: str | None) -> int:
    """Preserve an explicit lower parallelism limit independently for each tool."""
    if requested and requested.isdecimal() and (limit := int(requested)) > 0:
        return min(limit, ceiling)
    return ceiling


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--timeout", type=int, help="seconds, defaults to 600 scratch, 18000 build, 1800 run")
    parser.add_argument("--gib", type=float, help="set a group limit in GiB (max 12 scratch, 18 build/run)")
    parser.add_argument("--expect", default="", help="required terminal output from a custom command")
    parser.add_argument("--lib", help="apply library options and reject warnings on a scratch file")
    parser.add_argument("mode", choices=["build", "scratch", "run"])
    parser.add_argument("args", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    scratch = args.mode == "scratch"
    default, budget = memory_limits(args.mode, sys.platform)
    gib = args.gib if args.gib is not None else default
    if not math.isfinite(gib) or not 0 < gib <= budget:
        parser.error(f"--gib must be in (0, {budget}]")
    if args.timeout is not None and args.timeout <= 0:
        parser.error("expected positive timeout")
    if (scratch and len(args.args) != 1) or (args.mode == "run" and not args.args):
        parser.error("expected a scratch file or command")
    timeout = args.timeout or dict(build=18000, scratch=600, run=1800)[args.mode]
    common = subprocess.check_output(["git", "-C", ROOT, "rev-parse", "--git-common-dir"], text=True)
    cache = ROOT / ".lake" / "bounded"
    cache.mkdir(parents=True, exist_ok=True)
    with exclusive(ROOT / common.strip()), tempfile.TemporaryDirectory(dir=cache) as tmp:
        read = monitor()
        history = cache / "runs.jsonl"
        peak = 0
        if history.exists():
            for line in history.read_text().splitlines():
                row = json.loads(line)
                if row["mode"] == "build":
                    peak = max(peak, row["peak_process_bytes"])
        # Reserve one GiB for Lake and the linker. Start conservatively on a cold tree.
        ceiling = 2 if peak and 2 * peak + GIB < gib * GIB else 1
        jobs = worker_count(ceiling, os.environ.get("LEAN_NUM_THREADS"))
        cargo = worker_count(ceiling, os.environ.get("CARGO_BUILD_JOBS"))
        env = dict(os.environ, LEAN_NUM_THREADS=str(jobs), CARGO_BUILD_JOBS=str(cargo))
        command, expect = args.args, args.expect
        if args.mode == "build":
            # VCVio invokes cc by name. Match CI without changing the user's toolchain.
            if sys.platform == "linux" and (clang := shutil.which("clang")):
                (Path(tmp) / "cc").symlink_to(clang)
                env["PATH"] = os.pathsep.join((tmp, env["PATH"]))
            command = ["lake", "--no-cache", "build", "--wfail", "--iofail", *args.args]
            expect = ""  # build_complete checks the final line in either Lake mode.
        elif scratch:
            flags = flags_for(load_lakefile(str(ROOT / "lakefile.toml")), args.lib)
            if args.lib:
                flags.append("-DwarningAsError=true")
            obj = Path(tmp) / "probe.olean"
            command = ["lake", "env", "lean", *flags, "-o", str(obj), str(Path(args.args[0]).resolve())]
        stats = dict(mode=args.mode, jobs=jobs, cargo_jobs=cargo, limit_bytes=int(gib * GIB),
                     peak_bytes=0, peak_process_bytes=0, passed=False,
                     revision=subprocess.check_output(["git", "-C", ROOT, "rev-parse", "HEAD"],
                                                      text=True).strip())
        try:
            execute(command, env, read, gib * GIB, timeout, expect.encode(), stats)
            if scratch and (not obj.exists() or not obj.stat().st_size):
                raise Stopped("no compiled output")
            stats["passed"] = True
        finally:
            with history.open("a") as log:
                print(json.dumps(stats), file=log)
            print(f"\nbounded {args.mode}: {stats.get('seconds', 0):.1f}s, "
                  f"sampled peak {stats['peak_bytes'] / GIB:.2f} GiB, {jobs} Lake threads", file=sys.stderr)


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
    try:
        main()
    except (Stopped, OSError, subprocess.SubprocessError) as error:
        sys.exit(f"FAIL: {error}")
