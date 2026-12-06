"""Check the pinned arithmetic fixtures through snarkjs witness generation and ArkLib."""

import json
import subprocess
import tempfile
from pathlib import Path

PACKAGE = Path(__file__).resolve().parent
ROOT = PACKAGE.parents[1]
GADGETS = ROOT / "export/backend-gadgets"
CLI = ROOT / "tools/backend-gadgets/node_modules/snarkjs/build/cli.cjs"


def check(fixture, public, witness, expected):
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "CheckR1CS.lean", fixture / "circuit.r1cs.json", public, witness],
        cwd=PACKAGE, capture_output=True, text=True,
    )
    verdict = "ArkLib R1CS accepted" if expected else "ArkLib R1CS rejected"
    if (result.returncode, result.stdout.strip(), result.stderr) != (0 if expected else 1, verdict, ""):
        raise RuntimeError(f"expected {verdict}, got {result.returncode}: {result.stdout}{result.stderr}")


def check_fixture(fixture, mutation_case):
    layout = json.loads((fixture / "layout.json").read_text())
    names = layout["inputNames"]
    public_names = layout.get("publicInputNames", names)
    system = json.loads((fixture / "circuit.r1cs.json").read_text())
    if (public_names != names[:len(public_names)] or system["nOutputs"] != 0
            or system["nPubInputs"] != len(public_names)
            or system["nPrvInputs"] != len(names) - len(public_names)):
        raise ValueError(f"{fixture.name}: input names disagree with the verifier layout")
    cases = json.loads((fixture / "cases.json").read_text())
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        public, binary, witness = (scratch / name for name in ("public.json", "trace.wtns", "trace.json"))
        for case in cases:
            inputs = fixture / "inputs" / (case["id"] + ".json")
            values = json.loads(inputs.read_text())
            public.write_text(json.dumps([values[name] for name in public_names]))
            subprocess.run(["node", CLI, "wtns", "calculate", fixture / "circuit.wasm", inputs, binary], check=True)
            subprocess.run(["node", CLI, "wtns", "export", "json", binary, witness], check=True)
            check(fixture, public, witness, case["accepted"])
            if case["id"] == mutation_case:
                signals = json.loads(public.read_text())
                signals[0] = "1" if signals[0] == "0" else "0"
                public.write_text(json.dumps(signals))
                check(fixture, public, witness, False)
    print(f"PASS ArkLib checked {len(cases)} {fixture.name} witnesses and rejected a changed public input")


if __name__ == "__main__":
    check_fixture(GADGETS / "channel-balance", "cancel-padded")
    check_fixture(GADGETS / "finite-lookup", "duplicate-hit")
    check_fixture(ROOT / "export/boot-branch-r1cs", "taken")
