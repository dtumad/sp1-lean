# Standalone Clean backend conformance

The fixtures compile SP1's zero and range gadgets and the fixed-size channel balance
and finite-lookup assertions through the pinned Circom backend over the BN254 scalar field. They compare Lean's
witness cells with the WASM generator and independently check the complete R1CS.

Prepare the repository's pinned Lean dependencies, install Node **22.16.0**, then explicitly
install the locked checker:

```sh
npm ci --prefix tools/backend-gadgets
scripts/check_backend_gadgets.sh
```

The runner also works by absolute path from another directory. It checks prerequisites
and pins before building, and never installs tools or updates dependencies. No `circom`
executable is needed. It uses the package-local **snarkjs 0.7.6**, not a global installation.
The first native build can compile many C objects even when Lean oleans are cached.

The exporter is a native executable with a Sail-free import closure:

```sh
LEAN_NUM_THREADS=2 lake --no-cache build --wfail --iofail backendGadgets
.lake/build/bin/backendGadgets export/backend-gadgets
```

`scripts/backendGadgets.lean` is the sole writer of `export/backend-gadgets/`. The checker
regenerates into an ignored scratch directory and compares the complete inventory and
every byte against the committed artifacts before running any external checks. Regenerate
the committed tree only when intentionally changing the fixture or pinned backend.

| Public circuit | Inputs | Lean witness cells | Lean assertions | Full R1CS constraints | Total signals |
|---|---:|---:|---:|---:|---:|
| `IsZeroOperation.circuit` | 1 | 2 | 3 | 3 | 4 |
| `IsZeroWordOperation.circuit` | 4 | 11 | 17 | 16 | 16 |
| `WordRangeCheck.circuit` | 4 | 64 | 68 | 68 | 69 |
| `LogUpCircuit.circuit 2 3` | 9 | 36 | 39 | 48 | 61 |
| `LogUpCircuit.Fingerprint.circuit 2 3` | 20 | 0 | 9 | 24 | 36 |
| `FiniteLookup.installed` (three pairs) | 2 | 12 | 13 | 17 | 19 |

The channel scan's 20 fixture inputs include three challenges, nine ledger cells and
eight prefix cells. A pair of distinct messages agrees at one of the fixture challenges.
A second challenge distinguishes them. This exercises both sides of the single-challenge
error bound.

The table records Clean's O0 output, including signal zero and every auxiliary
wire. Symbolic lowering can absorb a product into an assertion. Clean also drops
constant tautologies and repeated equations. The zero gadgets allocate their
existing `populateFE` columns and invoke the public assertion with gate `1`.
The range adapter invokes the public bit-decomposition circuit.

Each gadget directory contains WASM, binary and JSON R1CS, explicit `layout.json`,
individual input JSON files, and `cases.json`. Field elements use exact decimal strings.
The layout comes from Clean's actual `signalOfVar`, including its outputs-first order.
For each input, the exporter evaluates the same program with Lean's prover environment
and records every original input and witness cell. The checker runs:

```sh
node tools/backend-gadgets/node_modules/snarkjs/build/cli.cjs wtns calculate CIRCUIT.wasm INPUT.json WITNESS.wtns
node tools/backend-gadgets/node_modules/snarkjs/build/cli.cjs wtns check CIRCUIT.r1cs WITNESS.wtns
```

It compares all mapped original cells with Lean, then checks the **entire R1CS**, including
auxiliaries. Clean's WASM accepts the Circom sanity-check flag but does not check assertions;
successful witness calculation alone never counts as circuit acceptance here. The checker
requires an explicit snarkjs witness verdict, so process failure cannot impersonate a
negative test. The channel balance, channel scan and finite lookup fixtures each
exercise rejection of a corrupted auxiliary wire. The three other fixtures use
only the constant and original Lean cells.

The first 29 input cases cover zero, nonzero, field limits, values above 64/128 bits, each word
limb, maximum 16-bit limbs, and out-of-range limbs. Their mutations include altered
results, nonzero-input inverses and Boolean or reconstruction bits.
Five valid mutations preserve the zero gadgets' deliberate freedom: on a zero operand,
the inverse is unconstrained by the original contract. They must remain R1CS-satisfying,
even though they differ from the canonical `populateFE` witness. Mutations use the same
explicit original-cell signal map; the Lean assertion evaluator independently checks
their expected acceptance before export.

The three-slot channel fixture compares both coordinates of each message and checks signed
weights. Its five cases cover padding, duplicates, empty activity, and two distinct causes
of imbalance. Mutations activate a padding row, forge an equality bit and corrupt an auxiliary
signal. All nine original input cells are public in this conformance fixture.

The finite-lookup fixture embeds the three rows `(7, 8)`, `(7, 8)`, and `(9, 11)`.
Only the two query coordinates are inputs. The four cases check a duplicate match, a
last-row match, a query assembled from different rows, and a missing query. Mutations
corrupt a coordinate equality bit and a backend auxiliary.

The exporter prepares a single Clean plan for both artifacts. R1CS compilation
rejects lookup and interaction operations. Plan preparation rejects native
closures. WASM generation rejects `dataGet`, `hintGet` and an unbound loop
index, even when arithmetic compilation can succeed independently.
The arithmetic fixture installs the finite table explicitly before invoking this checker.
