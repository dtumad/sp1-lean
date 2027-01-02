#!/usr/bin/env python3
"""Choose integration checks from the union of the base and proposed Lean import graphs."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys

# Independent executable roots. The tiny local assemblies always run on code changes.
ROOTS = {
    "boot": ["SP1CleanTest/Alignment/Core/BootExecution.lean",
             "SP1CleanTest/Alignment/Core/BootElf.lean"],
    "boundary": ["SP1CleanTest/Alignment/Core/SparseBoundaryPayload.lean"],
    "stock": ["SP1CleanTest/Integration/StockGlobalMemory.lean",
              "SP1CleanTest/Integration/StockPreprocessing.lean",
              "SP1CleanTest/Integration/StockExecutionChain.lean"],
    "export": ["scripts/ensembleExportFixture.lean"],
    "gadgets": ["scripts/backendGadgets.lean"],
    "fixtures": ["scripts/exportBootFixtures.lean"],
    "examples": [f"scripts/examples/{name}.lean" for name in ("Add", "Branch", "LoadByte")],
    "ark": ["backends/arklib/CleanArkLib.lean", "backends/arklib/CleanArkLibTest.lean",
            "backends/arklib/CheckR1CS.lean"],
}
# The strict build, lint and contract audit always run for these. A new proof file
# commonly includes its root import and a reviewed contract update in the same diff.
FULL_LEAN_ONLY = {
    "scripts/examples/BootRelease.lean",
    "docs/snapshots/capstone-contract.json", "scripts/capstoneContract.lean",
    "scripts/check_capstone_contract.py", "scripts/nolints.json", "scripts/check_modules.py",
    "scripts/layering.txt", "scripts/layering_allowlist.txt",
    "scripts/update_nolints.sh", "scripts/check_nolints.py",
    "scripts/tests/test_check_nolints.py", "scripts/tests/test_capstone_contract.py",
}
LIBRARY_INDICES = {"SP1Lean.lean", "SP1LeanTest.lean", "SP1Clean.lean", "ToClean.lean", "SP1ToMathlib.lean"}
DRIVERS = {path: lane for lane, roots in ROOTS.items() for path in roots if path.startswith("scripts/")}
DRIVERS.update({
    # Exercise the underlying ELF on ordinary changes. The dense replay is a release check.
    "scripts/examples/BootProtocol.lean": "boot",
    "scripts/check_ensemble_export.py": "export",
    "scripts/check_examples.py": "examples",
    "scripts/check_backend_gadgets.sh": "gadgets",
    "scripts/check_backend_gadgets.py": "gadgets",
})
INTEGRATIONS = set(ROOTS) | {"rust", "sail"}
FLAGS = INTEGRATIONS | {"lean", "full", "exhaustive", "release"}
MODULE = re.compile(r"[A-Za-z_][\w'.]*")
COMMENT = re.compile(r"/-|-/")


def skip_space(text, pos):
    """Lean permits comments between any two import tokens."""
    while pos < len(text):
        if text[pos].isspace():
            pos += 1
        elif text.startswith("--", pos):
            end = text.find("\n", pos)
            pos = end + 1 if end >= 0 else len(text)
        elif text.startswith("/-", pos):
            depth = 1
            for token in COMMENT.finditer(text, pos + 2):
                depth += 1 if token[0] == "/-" else -1
                if not depth:
                    pos = token.end()
                    break
            else:
                raise ValueError("unclosed Lean comment")
        else:
            break
    return pos


def imports(text):
    """Collect the dependencies of a Lean header or fail closed on unfamiliar imports."""
    pos = skip_space(text, 0)
    while word := MODULE.match(text, pos):
        if word[0] in {"module", "prelude", "public", "meta", "private"}:
            pos = skip_space(text, word.end())
            continue
        if word[0] != "import":
            return
        pos = skip_space(text, word.end())
        name = MODULE.match(text, pos)
        if name and name[0] == "all":
            name = MODULE.match(text, skip_space(text, name.end()))
        if not name or (name.end() < len(text) and not text[name.end()].isspace()
                        and not text.startswith(("--", "/-"), name.end())):
            raise ValueError("unknown Lean import syntax")
        yield name[0]
        pos = skip_space(text, name.end())


def git(*args):
    return subprocess.check_output(["git", *args])


def standalone_modules(files):
    """Match the two library globs in the standalone Lake package."""
    return {path for path in files if path.endswith(".lean") and
            path.startswith(("backends/arklib/CleanArkLib/", "backends/arklib/CleanArkLibTest/"))}


def dependencies(revision):
    """Read blobs without switching the shared checkout or running Lean."""
    files = {}
    for entry in git("ls-tree", "-r", "-z", revision).split(b"\0"):
        if entry.endswith(b".lean"):
            meta, path = entry.split(b"\t", 1)
            if not meta.startswith(b"100"):
                raise ValueError("unsupported Lean source mode")
            files[path.decode()] = meta.split()[2]
    graphs = {}
    missing = set()
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as reader:
        def direct(path):
            if path not in graphs:
                if path not in files:
                    raise ValueError(f"missing root {path}")
                reader.stdin.write(files[path] + b"\n")
                reader.stdin.flush()
                size = int(reader.stdout.readline().split()[2])
                body = reader.stdout.read(size).decode()
                if reader.stdout.read(1) != b"\n":
                    raise ValueError("short blob")
                deps = []
                for mod in imports(body):
                    rel = mod.replace(".", "/") + ".lean"
                    for candidate in (rel, "backends/arklib/" + rel):
                        if candidate in files:
                            deps.append(candidate)
                            break
                    else:
                        if mod.split(".")[0] in {"SP1Clean", "SP1CleanTest", "ToClean",
                                                 "SP1ToMathlib", "CleanArkLib", "CleanArkLibTest",
                                                 "BootTables", "BootR1CS"}:
                            missing.add(mod)
                graphs[path] = deps
            return graphs[path]

        result = {}
        try:
            for lane, roots in ROOTS.items():
                todo = list(roots)
                if lane == "ark":
                    todo.extend(standalone_modules(files))
                seen = result[lane] = set()
                while todo:
                    path = todo.pop()
                    if path not in seen:
                        seen.add(path)
                        todo.extend(direct(path))
        finally:
            reader.stdin.close()
        if reader.wait() or missing:
            raise ValueError(f"incomplete import graph: {sorted(missing)[:3]}")
    return result


def scope(*enabled):
    return {key: key in enabled for key in sorted(FLAGS)}


def exhaustive(release=False):
    return scope("exhaustive", "lean", "full", *INTEGRATIONS, *(["release"] if release else []))


def classify(paths, graphs):
    if not paths:
        return exhaustive()
    enabled = set()
    for path in paths:
        if path.endswith(".md") and (path.startswith("docs/") or "/" not in path):
            continue
        enabled.update(("lean", "full"))
        if path in FULL_LEAN_ONLY:
            continue
        if path in {"scripts/sp1Checks.lean", "scripts/native_checks.json", "scripts/check_native.py"}:
            enabled.update(("boot", "boundary", "stock"))
        elif path in DRIVERS:
            enabled.add(DRIVERS[path])
        elif path.startswith("rust/sp1-comparison/"):
            enabled.update(("rust", "export", "stock"))
        elif path.startswith(("export/", "tools/backend-gadgets/")):
            enabled.update(("fixtures", "gadgets", "ark", "export"))
        elif path in LIBRARY_INDICES or (path.endswith(".lean") and path.startswith(
                ("SP1Clean/", "SP1CleanTest/", "ToClean/", "SP1ToMathlib/", "backends/arklib/"))):
            for graph in graphs:
                enabled.update(lane for lane, deps in graph.items() if path in deps)
        else:
            # Includes workflows, unknown tooling, locks and toolchains.
            return exhaustive()
    if "fixtures" in enabled or "gadgets" in enabled:
        enabled.add("ark")
    if "export" in enabled or "stock" in enabled:
        enabled.add("rust")
    return scope(*enabled)


def select(event, ref, base, clean=False, alignment=False, release=False):
    if event == "schedule" or clean or alignment or release:
        return exhaustive(release)
    if event == "workflow_dispatch" or (event == "push" and ref == "refs/heads/ci-testing"):
        return scope("lean")
    if event not in ("pull_request", "push") or not re.fullmatch("[0-9a-f]{40}", base):
        return exhaustive()
    try:
        paths = {p.decode() for p in git("diff", "--no-renames", "-z", "--name-only", base, "HEAD").split(b"\0") if p}
        return classify(paths, [dependencies(base), dependencies("HEAD")])
    except (ValueError, OSError, IndexError, subprocess.CalledProcessError) as exc:
        print(f"Cannot establish affected checks ({exc}), running all checks", file=sys.stderr)
        return exhaustive()


def native_suites(plan):
    return ["smoke"] + [s for s in ("boot", "boundary", "stock") if plan[s]]


if __name__ == "__main__":
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    inputs = event.get("inputs") or {}
    plan = select(os.environ["GITHUB_EVENT_NAME"], os.environ["GITHUB_REF"],
                  event.get("pull_request", {}).get("base", {}).get("sha", event.get("before", "")),
                  *(inputs.get(k) == "true" for k in ("clean_build", "alignment", "release")))
    print("plan=" + json.dumps(plan, sort_keys=True))
    print("suites=" + " ".join(native_suites(plan)))
