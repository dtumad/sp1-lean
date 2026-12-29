"""Check the public entry points and generate the two independent Lean indices."""
import argparse
from functools import lru_cache
from pathlib import Path
import re

from ci.validation import imports
from lean_flags import load_lakefile

ROOT = Path(__file__).resolve().parents[1]
TREES = ("SP1Clean", "SP1CleanTest", "SP1ToMathlib", "ToClean")
MODEL = {"LeanRV64D", "Sail", "LeanRV64DRvfi"}
BACKENDS = ("Clean.Backends", "Clean.Circuit.WitnessExport", "ToClean.Backends")
FOREIGN = re.compile(r"\b(?:include_str|include_bytes|IO\.FS\.read\w*|IO\.Process\.\w+)\b")


def indices(sources):
    graph = {name: list(imports(body)) for name, body in sources.items()}
    for name, body in sources.items():
        if FOREIGN.search(body) and not name.startswith("SP1CleanTest.Integration."):
            raise ValueError(f"{name} reads external inputs outside the integration tests")

    @lru_cache(None)
    def independent(name):
        if name.split(".")[0] in MODEL:
            return False
        if name.startswith(("SP1CleanTest.Integration.", "scripts.")):
            return False
        if name.split(".")[0] in TREES and name not in graph:
            raise ValueError(f"unresolved import {name}")
        return all(independent(dep) for dep in graph.get(name, []))

    for name in ("ToClean", "SP1ToMathlib"):
        if not independent(name):
            raise ValueError(f"{name} depends on the generated model or an integration")

    @lru_cache(None)
    def exporter(name):
        return under(name, BACKENDS) or any(
            exporter(dep) for dep in graph.get(name, []))

    for root, tree in (("SP1Lean", "SP1Clean"), ("SP1LeanTest", "SP1CleanTest")):
        selected = {n for n in graph if n.startswith(tree + ".") and independent(n)
                    and (tree != "SP1CleanTest" or not exporter(n))}
        if not selected:
            raise ValueError(f"empty target {root}")
        # Only list tips. Each remaining module is imported transitively by one of them.
        tips = selected.difference(dep for n in selected for dep in graph[n])
        yield root, sorted(tips), len(selected)


def under(module, prefixes):
    return any(module == prefix or module.startswith(prefix + ".") for prefix in prefixes)


def check_imports(sources, root, *, local, dependencies, forbidden):
    """Walk every local import, including ordinary proof and meta imports."""
    seen = set()
    todo = [root]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        if under(name, forbidden):
            raise ValueError(f"{root} imports {name} across its public boundary")
        package = name.partition(".")[0]
        if package not in local:
            if package not in dependencies:
                raise ValueError(f"{root} imports {name} outside its dependencies")
            continue
        if name not in sources or FOREIGN.search(sources[name]):
            raise ValueError(f"{root} has missing or external input in {name}")
        todo.extend(imports(sources[name]))


def check_example(sources, root):
    """Keep the standalone example independent of SP1, Sail and exporter code."""
    check_imports(sources, root,
                  local={"SP1ToMathlib", "ToClean", "CleanArkLib", "CleanArkLibTest"},
                  dependencies={"Lean", "Std", "Mathlib", "Cslib", "Clean", "PolyFun", "VCVio", "ArkLib", "CompPoly"},
                  forbidden=BACKENDS)


def check_entry_points(sources):
    """Keep the four focused imports independent of the aggregate indices and tests."""
    dependencies = {"Lean", "Std", "Mathlib", "Cslib", "Clean", "PolyFun", "Aesop", "Batteries"}
    local = {"SP1Clean", "SP1ToMathlib", "ToClean"}
    # Native execution needs only the endpoint carrier. Stock records belong to the Core adapter.
    before_export = (*BACKENDS, "SP1Clean.Export", "SP1Clean.FormalModel.Contracts.PublicValues")
    for area, forbidden in {
        "Semantics": (*before_export, "SP1Clean.Native", "SP1Clean.Circuits.Gadgets", "SP1Clean.Proofs"),
        "Circuits": (*before_export, "SP1Clean.Proofs.Completeness", "SP1Clean.Alignment"),
        "Machine": before_export,
        "Export": (),
    }.items():
        check_imports(sources, f"SP1Clean.{area}", local=local,
                      dependencies=dependencies if area == "Circuits" else dependencies | MODEL,
                      forbidden=("SP1Clean.Core", *forbidden))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the two import-only roots")
    args = parser.parse_args()
    config = load_lakefile(str(ROOT / "lakefile.toml"))
    if (config["defaultTargets"] != ["SP1Lean", "ToClean", "SP1ToMathlib"] or
            config["testDriver"] != "SP1LeanTest"):
        raise ValueError("default build or test target changed")
    sources = {".".join(p.relative_to(ROOT).with_suffix("").parts): p.read_text()
               for tree in TREES for p in (ROOT / tree).rglob("*.lean")}
    for tree in ("SP1Clean", "ToClean", "SP1ToMathlib"):
        sources[tree] = (ROOT / f"{tree}.lean").read_text()
    check_entry_points(sources)
    stale = []
    for name, tips, count in indices(sources):
        path = ROOT / f"{name}.lean"
        body = "-- Generated by scripts/check_lean_default.py --write\n"
        body += "module\n\n"
        body += "".join(f"public import {tip}\n" for tip in tips)
        body += f"\n/-! # {name} entry point without generated models or external test data -/\n"
        if args.write:
            path.write_text(body)
        elif not path.exists() or path.read_text() != body:
            stale.append(name)
        print(f"{name} covers {count} modules")
    adapter = ROOT / "backends/arklib"
    sources.update({".".join(p.relative_to(adapter).with_suffix("").parts): p.read_text()
                    for tree in ("CleanArkLib", "CleanArkLibTest") for p in (adapter / tree).rglob("*.lean")})
    for root in ("CleanArkLibTest.Counter", "CleanArkLibTest.Memory", "CleanArkLibTest.LogUp",
                 "CleanArkLibTest.Extraction"):
        check_example(sources, root)
    if stale:
        raise SystemExit(f"Stale indices {stale}. Run python3 scripts/check_lean_default.py --write")


if __name__ == "__main__":
    main()
