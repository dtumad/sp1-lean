# Library examples

From a [prepared checkout](contributing.md), run the ADD, branch and LoadByte
examples together or select one by name. The [counter](#a-small-complete-machine)
has a separate driver and needs no generated model.

```sh
python3 scripts/check_examples.py
python3 scripts/check_examples.py branch --json
```

The shared runner builds the selected test modules, checks every expected case and writes
results.json, commands.log and provenance.json under .lake/build/examples. It verifies prepared
dependency checkouts and records revision, dirty state, pins and CI identifiers. Invalid output,
diagnostics after a zero exit, mismatched expectations and changing sources fail. Reports are
executable evidence, not proof certificates; the central trust scan covers theorem dependencies.

## A compiled SP1 guest with public output

The freestanding Rust guest reads one private byte, selects `A` or `B`, writes it to the
public-values descriptor and commits the eight SHA-256 digest words. It publishes the empty deferred-proof digest before HALT,
as in the stock runtime. Both inputs retire 159 instructions. The fixture contains the executable bytes and the released Core records
for a single execution shard and a cut after instruction 16, in both public-value layouts.
The Rust oracle runs the released executor and tracer. The Lean regression passes the ELF
claim, hint, nonce and cuts to `compileElfCore?`. It compares every generated 187-field array
and memory batch with the Rust records, then checks the output bytes and terminal SDK digest
using the generated arrays. A store/load fixture
also exercises deferred packing with four global events per record. Each local memory endpoint pair also agrees with the released tracer.
Both guest paths pair the exact receive messages with the sent messages and the 32 loaded words. Changing one send breaks that pairing.
At each address the fixture also checks that the first word and clock in each shard
match the preceding post. Reversing the two execution shards breaks this chronological
check while preserving the same sets of signed messages and their multiplicities.
The packed shard has 88 Global interactions. The split has 68 and 124. Their signed
curve contributions can change places and still close the whole-chain sum, while the
per-shard opening rejects that change. [Guest and fixture](../rust/sp1-comparison/tests/fixtures/public-output)

After the [full build](contributing.md#full-validation), run the two suites
that cover this example.

```sh
python3 scripts/run_bounded.py run python3 scripts/check_native.py smoke stock
```

The smoke suite computes a complete 32-leaf,
11-column BaseFold commitment and compares it with the released CPU prover. For the guest
and an instruction mutation it compares the full fixed Program table, evaluates the stacked
coefficients at four released domain positions, and checks their Merkle paths through the
stock key. A data-only mutation changes the initial memory digest and preserves the fixed-table
commitment. The feature-enabled test also checks the three addresses derived from the ELF
trap symbol and the supervisor AIR rejection of that configuration. The release check
recomputes all 8,388,608 leaves of the original guest key. It has a 90-minute budget.

```sh
python3 scripts/run_bounded.py --timeout 5400 run python3 scripts/check_native.py smoke stock --full-elf-key
```

[Stock setup fixture](../rust/sp1-comparison/tests/fixtures/public-output/key.json) · [Independent Rust setup](../rust/sp1-comparison/tests/support/preprocessing.rs)

To rebuild the fixture's ELF with the
SP1 `succinct` Rust toolchain (rustc 1.93.0-dev, LLVM 21.1.8), run from the repository root:

```sh
guest=rust/sp1-comparison/tests/fixtures/public-output
mkdir -p .lake/build
rustc +succinct --edition=2021 --crate-name public_output_guest \
  --target riscv64im-succinct-zkvm-elf -C opt-level=s -C panic=abort \
  -C relocation-model=static -C metadata=elf_guest -C link-arg="-T$guest/link.ld" \
  -C link-arg=--no-relax -C link-arg=-zmax-page-size=16 \
  "$guest/guest.rs" -o .lake/build/public-output.elf
python3 -c 'import json, pathlib, sys; p = pathlib.Path; assert p(sys.argv[1]).read_bytes() == bytes(json.loads(p(sys.argv[2]).read_text())["elf"])' \
  .lake/build/public-output.elf "$guest/core.json"
```

## ADD and a complete Memory boundary

[AddEnsemble](../SP1CleanTest/Alignment/Examples/AddEnsemble.lean) checks ADD x1,x2,x3 with
x2=100, x3=23 and x1=123, PC 65536→65540 and clock 9→17. It starts at an arbitrary local
boundary. The [shared fixture](../SP1CleanTest/Alignment/Support/HostFinalMemoryFixture.lean)
checks the public verifier, actual physical rows, fixed lookups and all registered balances.

The active and empty witnesses accept. Missing/duplicated RAM authentication, wrong final
clock, missing untouched-register authentication, changed untouched x31/RAM and a missing bank
terminal reject. These cases exercise complete change coverage, not just locally valid arithmetic.

## A compiler-derived branch

[BranchEnsembleRoundTrip](../SP1CleanTest/Alignment/Audit/BranchEnsembleRoundTrip.lean) joins
an official Sail step to canonical projection, event compilation and raw acceptance of the
actual HostFinalMemory assembly with the immutable commitment statement installed.
BEQ x1,x2,+4092 has PC 65536→69628 and clock 1→9.

The fixture retains every installed component and all 32 verifier-fixed source-register rows,
including unused rows at count zero. The JSON report records physical rows, complete interactions
and the separate public verifier. Full RawChannel membership equivalence permits deduplicating
the registry while retaining every interaction occurrence and each assertion-check channel.

Original/empty witnesses accept. Wrong next PC, missing/duplicate authentication, a changed
untouched target register and malformed seed indices/lengths reject. The runner computes the
compiler and physical witness; the official Sail step is theorem evidence, not execution of a
noncomputable full Sail state. This closes one concrete construction, not general totality.

## Verified LoadByte replacement

[LoadByteStaticChip](../SP1Clean/Proofs/Chips/LoadByteStaticChip/Transport.lean) replaces one
paired U8Range request with two upstream fixed ByteTable lookups. Gating the lookup inputs
preserves inactive-row freedom. Semantic assumptions, arithmetic assertions and generated witness
cells agree with the original circuit. The proof retains arbitrary residual providers, including
reader demand with the same key as the removed occurrence. Generation and evaluation data are
independent. The constraint transport fixes one evaluation environment; applying it after changing
canonical inventory still requires residual-lookup agreement. The executable cases check both
assemblies at their own derived data.

The 69 cases cover LB/LBU, every byte offset, boundary byte values, inactive byte 300, repeated
keys and three malformed rows. On the 64-active-plus-one-inactive workload:

| Metric | Original | Replacement |
|---|---:|---:|
| Dedicated / residual provider rows | 65 / 800 | 0 / 800 |
| Assembly cells | 18,594 | 17,359 |
| Assertions | 16,786 | 15,616 |
| Raw interactions | 2,360 | 2,230 |
| Fixed lookup occurrences | 0 | 130 |

The fixed table has 256 rows. These are counts for the dedicated-provider assembly, not backend
timings, R1CS costs or a whole-machine speedup. Executable tests close Byte balance; State,
Memory and Program remain visible demand. The [assembly transport theorem](../SP1Clean/Proofs/Completeness/LoadByteStatic.lean)
`SP1Clean.Soundness.LoadByteStatic.assembly_acceptance` carries its own full balance
premises.

## A small complete machine

[Counter](../ToClean/Examples/Counter.lean) proves both directions for an actual Clean
ensemble over ZMod 97: natural endpoints in 0..15 and at most 15 increments. The transition
checks its predecessor in 0..14 and successor = predecessor + 1. The separate verifier enforces
each endpoint's 0..15 range through polynomial assertions and supplies the State endpoints.
Only transition rows enter the physical inventory and derived prover data. Ranked ledger recovery
orders all rows. Its data-only compiler is proved sound and complete without readiness premises.

[Counter tests](../SP1CleanTest/Alignment/Examples/Counter.lean) cover empty/maximal traces,
shuffled rows, missing/duplicate rows, bad endpoints/event counts and field wraparound:
(96,0) satisfies field addition but fails the actual fixed lookup. State balance alone accepts
an empty 16-to-16 trace; the verifier's public checks reject it. A trace of `n` increments has
`2*n + 2` State occurrences and four additional public-check occurrences, including for `n = 0`.

```sh
python3 scripts/run_bounded.py build SP1CleanTest.Alignment.Examples.Counter
python3 scripts/run_bounded.py --expect "Compiled 2 -> 5:" run lake env lean scripts/counterExample.lean
```

The [standalone table example](machine-tables.md) takes the same counter through the
ArkLib relation and the adaptive commitment experiment. The executable cases above use
the same `EnsembleCheck` inventory as those proofs.

[StateBalance](../ToClean/Examples/StateBalance.lean) separately shows why balance
alone is insufficient: a disconnected cycle can balance without an exhaustive ranked trail.
It is a graph counterexample, not a full SP1 AIR exploit. The
[independent backend gadgets](../tools/backend-gadgets/README.md) exercise another boundary,
including alternate valid witnesses and R1CS mutations.
