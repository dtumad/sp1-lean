"""Check generated arithmetic assignments from snarkjs or Clean against ArkLib R1CS."""

import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path

PACKAGE = Path(__file__).resolve().parent
ROOT = PACKAGE.parents[1]
GADGETS = ROOT / "export/backend-gadgets"
CLI = ROOT / "tools/backend-gadgets/node_modules/snarkjs/build/cli.cjs"


def check_axiom_reports(names, output):
    # One JSON diagnostic per declaration, even when Lean wraps a long name or axiom list.
    reports = output.splitlines()
    if len(reports) != len(names):
        raise RuntimeError(f"expected {len(names)} axiom reports, got {len(reports)}")
    for name, line in zip(names, reports):
        report = json.loads(line)
        if report.get("severity") != "information":
            raise RuntimeError(f"unexpected diagnostic for {name}: {line}")
        message = " ".join(report["data"].split())
        match = re.fullmatch(r"'" + re.escape(name) + r"' depends on axioms: \[(.*)\]", message)
        if not match or set(match[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError(f"unexpected axiom report for {name}: {message}")


def check_modules():
    # The pinned Spartan dependency emits informational diagnostics of its own.
    # Require completely silent elaboration for every local adapter and test module.
    for root in ("CleanArkLib", "CleanArkLibTest"):
        sources = [PACKAGE / (root + ".lean"), *sorted((PACKAGE / root).glob("*.lean"))]
        for source in sources:
            with tempfile.TemporaryDirectory() as directory:
                output = Path(directory) / "probe.olean"
                result = subprocess.run(
                    ["lake", "env", "lean", "--json", "-o", output, source],
                    cwd=PACKAGE, capture_output=True, text=True,
                )
                if result.returncode or result.stdout or result.stderr or not output.is_file() or not output.stat().st_size:
                    raise RuntimeError(f"{source.name}: incomplete or noisy elaboration: {result.stdout}{result.stderr}")

    # Classic import exposes transitive proof bodies to the axiom inventory.
    audited = {
        "CleanArkLib.Machine": ["TableSystem.satisfies_iff_valid", "TableSystem.compiled_satisfies",
                                "TableSystem.exists_satisfies_iff_statement", "TableSystem.language_iff"],
        "CleanArkLib.Counter": ["Counter.compiled", "Counter.language_iff", "Counter.endpoints"],
        "CleanArkLib.CommittedTables": ["CommittedTables.passes_of_valid", "CommittedTables.fixed_falseAcceptance",
                                        "CommittedTables.falseAcceptance_le", "CommittedTables.falseStatement",
                                        "CommittedTables.perfectCompleteness"],
        "CleanArkLib.CommittedCounter": ["Counter.degree_eq", "Counter.degree_le", "Counter.falseStatement",
                                         "Counter.perfectCompleteness"],
        "CleanArkLib.Table": ["TableSystem.balance_iff", "TableSystem.satisfies_iff_native"],
        "CleanArkLib.Wiring": ["TableSystem.Wiring.Same.balance", "TableSystem.Wiring.Row.ledger",
                               "TableSystem.Wiring.Row.gated_iff"],
        "CleanArkLib.Assertion": ["AssertionR1CS.checkWith_iff", "AssertionR1CS.check_of_spec", "AssertionR1CS.language_with_iff",
                                  "AssertionR1CS.private_language_with_iff", "AssertionR1CS.language_iff",
                                  "AssertionR1CS.spec_iff"],
        "CleanArkLib.AssertionSpartan": ["AssertionR1CS.spartan_language_iff", "AssertionR1CS.perfectCompleteness",
                                         "AssertionR1CS.falseAcceptance"],
        "CleanArkLib.ChannelBalance": ["repeatedChannelBound", "channel_perfectCompleteness", "channel_falseAcceptance",
                                      "channel_repeatedFalseAcceptance", "channel_sampledLedger"],
        "CleanArkLib.CommittedCheck": ["CommittedCheck.honest_perfectCompleteness",
                                       "CommittedCheck.falseAcceptance_sq_le", "CommittedCheck.falseAcceptance_le",
                                       "CommittedCheck.hash_falseAcceptance_sq_le"],
        "CleanArkLib.CommittedSlots": ["CommittedSlots.valid_iff_native", "CommittedSlots.passes_of_valid", "CommittedSlots.fixed_falseAcceptance",
                                       "CommittedSlots.falseAcceptance_sq_le", "CommittedSlots.falseAcceptance_le",
                                       "CommittedSlots.perfectCompleteness"],
        "CleanArkLib.Flatten": ["check_iff_sat", "compiled_layout", "constraints_of_check",
                                "assertion_of_check", "check_of_constraints"],
        "CleanArkLib.SlotSpartan": ["slot_spartan_language_iff"],
        "CleanArkLib.Spartan": ["relation_repartition", "spartanStatement_iff",
                                "spartan_perfectCompleteness", "spartan_falseStatement"],
    }
    names = ["CleanArkLib." + name for group in audited.values() for name in group]
    names.extend("Backends.Circom.ProductWitness." + name for name in (
        "processOps_layout", "extend?_complete", "extend_satisfies", "compileConstraintsFromPlan_rows",
        "compileConstraintsFromPlan_layout", "extend_plan_satisfies", "assertionPlan_layout", "assertionPlan_signal",
    ))
    probe = "".join(f"import {module}\n" for module in audited)
    probe += "".join(f"#print axioms {name}\n" for name in names)
    result = subprocess.run(
        ["lake", "env", "lean", "--json", "--stdin"], input=probe, cwd=PACKAGE, capture_output=True, text=True,
    )
    if result.returncode or result.stderr:
        raise RuntimeError(result.stdout + result.stderr)
    check_axiom_reports(names, result.stdout)
    print("PASS local adapter modules and transitive proof axioms")


def check_batch(fixture, pairs):
    # Keep a distinct public file for the mutation. Do not collapse repeated witnesses.
    if not pairs or any(type(expected) is not bool for _, _, expected in pairs):
        raise ValueError(f"{fixture.name}: expected a nonempty batch of Boolean decisions")
    paths = [path for public, witness, _ in pairs for path in (public, witness)]
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "CheckR1CS.lean", "--batch", fixture / "circuit.r1cs.json", *paths],
        cwd=PACKAGE, capture_output=True, text=True,
    )
    expected = [f"{i} ArkLib R1CS {'accepted' if valid else 'rejected'}"
                for i, (_, _, valid) in enumerate(pairs)]
    if result.returncode or result.stderr or result.stdout.splitlines() != expected:
        raise RuntimeError(f"{fixture.name}: expected {expected}, got {result.returncode}: {result.stdout}{result.stderr}")


def check_fixture(fixture, mutation_case=None, *, lean_witnesses=False):
    layout = json.loads((fixture / "layout.json").read_text())
    names = layout["inputNames"]
    public_names = layout.get("publicInputNames", names)
    system = json.loads((fixture / "circuit.r1cs.json").read_text())
    if (public_names != names[:len(public_names)] or system["nOutputs"] != 0
            or system["nPubInputs"] != len(public_names)
            or system["nPrvInputs"] != len(names) - len(public_names)):
        raise ValueError(f"{fixture.name}: input names disagree with the verifier layout")
    cases = json.loads((fixture / "cases.json").read_text())
    ids = [case["id"] for case in cases]
    if not ids or len(ids) != len(set(ids)) or (mutation_case is not None and mutation_case not in ids):
        raise ValueError(f"{fixture.name}: missing or duplicate witness cases")
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        pairs = []
        binary = scratch / "trace.wtns"
        for index, case in enumerate(cases):
            public = scratch / f"public-{index}.json"
            witness = scratch / f"trace-{index}.json"
            inputs = fixture / "inputs" / (case["id"] + ".json")
            values = json.loads(inputs.read_text())
            public.write_text(json.dumps([values[name] for name in public_names]))
            lean_witness = fixture / "witnesses" / (case["id"] + ".json")
            if lean_witnesses:
                witness = lean_witness
            else:
                subprocess.run(["node", CLI, "wtns", "calculate", fixture / "circuit.wasm", inputs, binary], check=True)
                subprocess.run(["node", CLI, "wtns", "export", "json", binary, witness], check=True)
            assignment = json.loads(witness.read_text())
            if not lean_witnesses and lean_witness.parent.is_dir() and assignment != json.loads(lean_witness.read_text()):
                raise ValueError(f"{fixture.name}/{case['id']}: Lean and WASM signal vectors disagree")
            if assignment[1:1 + len(names)] != [values[name] for name in names]:
                raise ValueError(f"{fixture.name}/{case['id']}: witness inputs disagree with supplied fields")
            pairs.append((public, witness, case["accepted"]))
            if case["id"] == mutation_case:
                if not public_names or case["accepted"] is not True:
                    raise ValueError(f"{fixture.name}: mutation requires an accepted case with public inputs")
                signals = json.loads(public.read_text())
                signals[0] = "1" if signals[0] == "0" else "0"
                changed = scratch / "changed-public.json"
                changed.write_text(json.dumps(signals))
                pairs.append((changed, witness, False))
        check_batch(fixture, pairs)
    extra = " and rejected a changed public input" if mutation_case is not None else ""
    print(f"PASS ArkLib checked {len(cases)} {fixture.name} witnesses{extra}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixture", type=Path, help="check all cases in one generated fixture directory")
    parser.add_argument("--lean-witnesses", action="store_true", help="read complete Lean-generated signal vectors")
    args = parser.parse_args()
    if args.lean_witnesses and not args.fixture:
        parser.error("--lean-witnesses requires --fixture")
    if args.fixture:
        check_fixture(args.fixture.resolve(), lean_witnesses=args.lean_witnesses)
        raise SystemExit(0)
    check_modules()
    check_fixture(GADGETS / "channel-balance", "cancel-padded")
    check_fixture(GADGETS / "channel-scan", "cancel-padded")
    check_fixture(GADGETS / "finite-lookup", "duplicate-hit")
    check_fixture(ROOT / "export/boot-branch-r1cs", "taken")
    check_fixture(ROOT / "export/boot-join-r1cs", "taken")
    check_fixture(ROOT / "export/boot-hint-r1cs", "one")
