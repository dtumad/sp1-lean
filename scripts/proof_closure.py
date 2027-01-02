#!/usr/bin/env python3
"""Report which repository modules the audited capstone or headline results depend on, following theorem proofs.

Default builds the full library first; --no-build reuses an existing full build. A fresh output
file and silent diagnostics are required even on exit zero, because the Lean frontend can return
zero after a stack overflow. Both default views must reach declarations absent from a second
traversal that stops at theorem statements.

This is a retirement report, not a gate: a module outside the closure may still guard a distinct
claim through a test or be planned material for an open obligation.
"""

import argparse
import re
from collections import defaultdict
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check_trust import MAIN_ROOTS
from lake_build import build_complete

ROOT = Path(__file__).resolve().parent.parent
# Compiler-generated auxiliaries are hidden from per-module listings; their owners are listed.
AUXILIARY = re.compile(
    r"\.(match_\d+|proof_\d+|eq_\d+|eq_def|_sunfold|_unfold|_cstage\d*|_spec_\d+|_unsafe_rec|"
    r"brecOn|below|binductionOn|casesOn|recOn|rec|noConfusion|noConfusionType|ctorIdx|"
    r"injEq|inj|sizeOf_spec|_sizeOf_\d+|_sizeOf_inst|ext_iff|_auxLemma\.\d+|_simp_\d+|"
    r"_flat_ctor|_boxed|_redArg|_proof_\d+)$|\._@\.|\._redArg\.")


def validate(data, *, require_proofs=False, capstone=None):
    if (data.get("version") != 1 or not data.get("roots") or not data.get("modules")
            or not isinstance(data.get("reachable"), list)
            or type(data.get("proofOnly")) is not int or not 0 <= data["proofOnly"] <= len(data["reachable"])
            or not isinstance(data.get("unreachable"), list)):
        raise ValueError("incomplete proof-closure report")
    if require_proofs and not data["proofOnly"]:
        raise ValueError("no production declarations reached only through theorem proofs")
    if capstone is not None:
        if data["roots"] != capstone["roots"]:
            raise ValueError("proof-closure roots differ from the capstone")
        # A missing backend can leave a plausible SP1-only count. Every production
        # declaration in the reviewed statements must also occur under its owning module.
        required = {(entry["name"], entry["module"]) for entry in capstone["declarations"]
                    if entry["local"] and entry["module"].split(".")[0] != "SP1CleanTest"}
        reached = {(entry["name"], entry["module"]) for entry in data["reachable"]}
        missing = required - reached
        if missing:
            name, module = min(missing)
            raise ValueError(f"{len(missing)} capstone declarations missing, including {name} in {module}")


def unreachable_in(data, module):
    """Declarations of one module outside the closure, without compiler auxiliaries."""
    return sorted(entry["name"] for entry in data.get("unreachable", [])
                  if entry["module"] == module and not AUXILIARY.search(entry["name"]))


def summarize(data, names=()):
    """Group the report by module; names are checked against the reachable set."""
    reachable_modules = defaultdict(int)
    reachable_names = set()
    for entry in data["reachable"]:
        reachable_modules[entry["module"]] += 1
        reachable_names.add(entry["name"])
    missing = set(names) - reachable_names
    if missing:
        missing.difference_update(entry["name"] for entry in data["unreachable"])
        if missing:
            raise ValueError(f"not in the loaded production declarations: {', '.join(sorted(missing))}")
    modules = list(data["modules"])
    outside = sorted(module for module in modules if module not in reachable_modules)
    return {
        "modules": len(modules),
        "inside": len(modules) - len(outside),
        "outside": outside,
        "declarations": len(reachable_names),
        "names": {name: name in reachable_names for name in names},
        "reachable_modules": dict(reachable_modules),
    }


def group(modules):
    """Group module names by their first two path components for a compact listing."""
    groups = defaultdict(list)
    for module in modules:
        parts = module.split(".")
        groups[".".join(parts[:2])].append(".".join(parts[2:]) or parts[-1])
    return dict(sorted(groups.items()))


def capstone_inputs(snapshot, selected=()):
    """Keep extra imports to the selected owners when the snapshot identifies them."""
    roots = snapshot["roots"]
    if not roots:
        raise ValueError("capstone snapshot has no roots")
    owners = {entry["name"]: entry["module"] for entry in snapshot["declarations"]}
    # A proof-only lemma may not occur in the semantic manifest. Preserve the full
    # search space for those requests, including the modules imported by test roots.
    imports = selected if selected and all(name in owners for name in selected) else roots
    extra_modules = {owners[name] for name in imports if owners[name].split(".")[0] not in MAIN_ROOTS}
    return selected or roots, sorted(extra_modules)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-build", action="store_true")
    roots = parser.add_mutually_exclusive_group()
    roots.add_argument("--view", choices=("capstone", "headline"), default="capstone",
                       help="use the audited capstone roots (default) or the headline roots")
    roots.add_argument("--root", action="append", default=[],
                        help="override the default roots (repeatable)")
    parser.add_argument("--name", action="append", default=[],
                        help="report whether this local production declaration is reachable (repeatable)")
    parser.add_argument("--module", action="append", default=[],
                        help="list this module's declarations outside the closure (repeatable)")
    parser.add_argument("--json", type=Path, help="also write the raw report here")
    args = parser.parse_args()
    roots, extra_modules = [], []
    snapshot = None
    if args.view == "capstone" or args.root:
        snapshot = json.loads((ROOT / "docs/snapshots/capstone-contract.json").read_text())
        roots, extra_modules = capstone_inputs(snapshot, args.root)
    # The standalone example is independent of the two boot clients.
    modules = list(dict.fromkeys([*MAIN_ROOTS, "CleanArkLib.Counter", *extra_modules]))
    if not args.no_build:
        build = subprocess.run(["lake", "build", "--wfail", "--iofail", *modules],
                               cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(build.stdout, end="")
        if build.returncode or not build_complete(build.stdout):
            print("FAIL: proof-closure dependency build did not complete cleanly")
            return 1
    with tempfile.TemporaryDirectory(prefix="sp1-proof-closure-") as temporary:
        output = Path(temporary) / "closure.json"
        environment = {**os.environ, "PROOF_CLOSURE_OUT": str(output)}
        environment.pop("PROOF_CLOSURE_ROOTS", None)
        if roots:
            environment["PROOF_CLOSURE_ROOTS"] = ",".join(roots)
        probe = Path(temporary) / "proofClosure.lean"
        imports = "".join(f"import {module}\n" for module in modules)
        probe.write_text(imports + (ROOT / "scripts/proofClosure.lean").read_text())
        result = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT,
                                env=environment, capture_output=True, text=True)
        diagnostics = result.stdout + result.stderr
        if result.returncode or diagnostics.strip() or not output.is_file():
            print(diagnostics, end="")
            print("FAIL: proof-closure report did not complete cleanly")
            return 1
        data = json.loads(output.read_text())
    try:
        validate(data, require_proofs=not args.root, capstone=None if args.root else snapshot)
        summary = summarize(data, args.name)
        for module in args.module:
            if module not in data["modules"]:
                raise ValueError(f"not in the loaded production modules: {module}")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    if args.json:
        args.json.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    label = "custom" if args.root else args.view
    print(f"{label} view: {len(data['roots'])} roots")
    if args.root or args.view == "headline":
        print(", ".join(data["roots"]))
    print(f"{summary['declarations']} reachable declarations ({data['proofOnly']} only through proofs); "
          f"{summary['inside']} of {summary['modules']} repository modules inside the closure")
    if not args.name and not args.module:
        for prefix, members in group(summary["outside"]).items():
            print(f"outside {prefix} ({len(members)}): {', '.join(sorted(members))}")
    for name, inside in summary["names"].items():
        print(f"{'inside ' if inside else 'outside'} {name}")
    for module in args.module:
        names = unreachable_in(data, module)
        print(f"{module}: {len(names)} declarations outside the closure")
        for name in names:
            print(f"  {name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
