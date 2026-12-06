"""Check the pinned channel-balance fixture through snarkjs witness generation and ArkLib."""

import json
import subprocess
import tempfile
from pathlib import Path

PACKAGE = Path(__file__).resolve().parent
ROOT = PACKAGE.parents[1]
FIXTURE = ROOT / "export/backend-gadgets/channel-balance"
CLI = ROOT / "tools/backend-gadgets/node_modules/snarkjs/build/cli.cjs"


def check(public, witness, expected):
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "CheckR1CS.lean", FIXTURE / "circuit.r1cs.json", public, witness],
        cwd=PACKAGE, capture_output=True, text=True,
    )
    verdict = "ArkLib R1CS accepted" if expected else "ArkLib R1CS rejected"
    if (result.returncode, result.stdout.strip(), result.stderr) != (0 if expected else 1, verdict, ""):
        raise RuntimeError(f"expected {verdict}, got {result.returncode}: {result.stdout}{result.stderr}")


def main():
    names = json.loads((FIXTURE / "layout.json").read_text())["inputNames"]
    cases = json.loads((FIXTURE / "cases.json").read_text())
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        public, binary, witness = (scratch / name for name in ("public.json", "trace.wtns", "trace.json"))
        for case in cases:
            inputs = FIXTURE / "inputs" / (case["id"] + ".json")
            values = json.loads(inputs.read_text())
            public.write_text(json.dumps([values[name] for name in names]))
            subprocess.run(["node", CLI, "wtns", "calculate", FIXTURE / "circuit.wasm", inputs, binary], check=True)
            subprocess.run(["node", CLI, "wtns", "export", "json", binary, witness], check=True)
            check(public, witness, case["accepted"])
            if case["id"] == "cancel-padded":
                signals = json.loads(public.read_text())
                signals[0] = "0"
                public.write_text(json.dumps(signals))
                check(public, witness, False)
    print(f"PASS ArkLib checked {len(cases)} channel ledgers and rejected a changed public input")


if __name__ == "__main__":
    main()
