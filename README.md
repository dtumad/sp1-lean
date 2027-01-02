<div align="center">

![SP1 Lean](./.github/assets/header.png)

Verified RISC-V circuits in Lean, built with the public Clean DSL

</div>

This library proves what it means for an SP1-style RISC-V execution to satisfy
a set of Clean circuits. It connects configured Sail instructions to whole
executions and gives a public ArkLib table relation for bounded ELF boot.

## Which theorem should I read?

| Question | Start here |
|---|---|
| How does a PolyFun trace become Clean rows and an ArkLib assignment? | [`Counter.language_iff`](backends/arklib/CleanArkLib/Counter.lean) and the [standalone example](docs/machine-tables.md) |
| Which events do the native rows certify? | [`Payload.exact_execution`](SP1Clean/Export/NativeShardRealization.lean) fixes the complete event tape and checks the boundary header. |
| Does this ELF execute on these private hints? | [`Public.elf_executes_iff`](backends/arklib/BootTables/Public.lean) equates execution with a satisfying assignment extracting the same hints throughout the release preset. |
| What does a randomized check add? | [`Practical.Setup.same_tapes`](backends/arklib/BootTables/Language.lean) characterizes the tapes recognized by two disclosure games. A [short Lean proof](scripts/examples/BootRelease.lean) connects this to the release witness. The [replay](docs/committed-boot.md#run-the-example) checks two branches and VCVio read accounting. |

The disclosure games reveal the entire assignment. A prover can get an opening
with a given tape accepted with probability above `2⁻¹²⁸` exactly when some
satisfying assignment **in that installation** carries that tape. The smaller
installation can miss valid executions. A single accepted replay cannot
establish the probability bound. See [what the results leave open](docs/committed-boot.md#limits).

## Native shard completeness

For a fixed guest image, complete source and target snapshots, commitments and limits within
the installed shard preset, **some witness checks at a given header on a given event tape
if and only if the header is canonical and the tape is a release execution between those
snapshots satisfying those commitments and limits**. The proof
covers 25 ordinary instruction families and eight host calls. Ordinary instructions use the
configured Sail semantics. An actual JAL or JALR link written to a nonzero register must fit
the released 48-bit encoding.
The [fixed-tape checker](SP1Clean/Export/BoundaryPayloadTape.lean) checks the raw witness
and matches the proposed tape against the ECALL cells and endpoint clocks.
[Formal ensemble and exact-tape equivalence](SP1Clean/Export/NativeShardRealization.lean) · [Release domain](SP1Clean/FormalModel/ShardRelease.lean)

The executable compiler takes the public context and event labels and builds all 130 tables.
Lean proves that the resulting rows satisfy the constraints and that all 70 registered
channels balance and fit the field at the generated heights. In the reverse direction,
raw AIR acceptance at any header and heights recovers the execution, including the complete
boundary-size limit at every retirement. This direction is independent of the compiler preset.
[Constructive proof](SP1Clean/Export/BoundaryPayloadCompleteness.lean) · [Raw soundness](SP1Clean/Export/BoundaryPayloadSoundness.lean)

Shards may be empty, continue an execution, or end in HALT. For one image and commitment
statement, independently compiled shards join when their complete realized states agree.
The limits apply to each shard. For a chain starting at boot and ending
with a stopped host, Lean recovers the final HALT and its exit operand on the concatenated tape.
[Shard-chain equivalence and boot-to-HALT](SP1Clean/Export/BoundaryPayloadChainCompleteness.lean)

For a supervisor ELF file, private hints suffice to compile a native witness for the
claimed exit code, public output and commitments. Within the installed preset, a witness
checks exactly when the file has a bounded execution with those observations. The
separate `checkElfBootCore` recomputes the initial digest in the SP1 machine key from the
same file. It computes each supervisor shard’s Global count and curve contribution from
the authenticated retirement tape and opened memory rows, then checks that the chain
ends at the released curve offset. `checkElfMachineCore` derives the supervisor machine
key from the ELF and the selected public-values layout (`.base` or `.mprotect`).
This includes the commitment to Byte, Program and Range.
[Machine key and execution theorem](SP1Clean/Export/ElfMachineKey.lean) · [ELF boot theorems](SP1Clean/Export/ElfBoot.lean) · [Core openings](SP1Clean/Export/ElfBootCore.lean) · [Program setup](SP1Clean/Export/KeyedBootCore.lean)

The [ArkLib boot relation](backends/arklib/BootTables/Public.lean) checks that bounded
language on one field assignment. `Public.elf_executes_iff` preserves each private
hint suffix. The ELF claim and a public policy fix the [130 table layouts](docs/semantics.md#what-the-public-elf-claim-fixes),
the eight provider checks and the terminal expressions. Registers and RAM share
one edit vector. The relation uses row equations, natural occurrence bounds and
exact signed balance on all 70 native channels. It also checks the auxiliary
ledgers used by the providers. The [worked example](docs/machine-tables.md)
shows how this deterministic result relates to PolyFun and Clean. Cryptographic
soundness of the SP1 proof system remains open.

`compileElfCore?` takes a supervisor ELF claim, the public-values layout, private hints,
shard cuts, memory placement and a proof nonce. On success it constructs each shard’s
[187-element record](SP1Clean/FormalModel/Contracts/PublicValues.lean) with 160 named fields
in the base layout or 176 in the `mprotect` layout plus zero padding. Decoding recovers
every named field. Lean also proves the opening of every
generated Global contribution. At arbitrary CPU cuts, the finalizers
from a bounded boot execution open the outgoing Sail register and RAM values. The
[local memory history](SP1Clean/Export/ShardMemoryHistory.lean) accounts for every address
and carries the previous posts’ clocks through the cuts. For
[fresh HINT_READ destinations](SP1Clean/Export/ShardMemoryFreshness.lean), the
words and timestamps pair across arbitrary cuts, including empty shards. Overwriting
a loaded word can break that pairing even in a single shard. Record count,
definedness of the ordered curve scan, physical batch validity and the SDK's
output policy still matter. [Constructor and proofs](SP1Clean/Export/ShardCoreRecords.lean) · [Compiled guest](docs/examples.md)

**Native WRITE observations.** An accepted witness for the 117-table observer determines the
chronological WRITE calls and their x12 lengths and guest-buffer bytes from the source snapshot
and physical Memory history. The authenticated bytes determine what the shard appends to stdout,
stderr and public output.
Direct hints and supplied hook replies bind to a unique persistent store, including nodes
later popped. The stock SP1 public-output check compares the committed public-values digest.
[WRITE transcript](SP1Clean/Export/WriteRealizedTranscript.lean) · [Unique hint store](SP1Clean/Export/WriteAllocationStoreUnique.lean) · [Stock public-output check](SP1Clean/FormalModel/Contracts/StockPublicOutput.lean)

**Earlier assemblies.** The 118-table constructor also supports all eight host calls. More
than $2^{24}$ distinct boundary RAM words makes its Byte occurrence count exceed the field
limit. At its generated table heights, every public header then fails the raw statement.
[Sparse RAM bound](SP1Clean/Export/WriteSparseByteCapacity.lean) · [Theorem at generated heights](SP1Clean/Export/NativeShardCompilation.lean) · [Capstone obligations](https://github.com/dtumad/sp1-lean/issues/12)

The 100-table assembly's fixed RAM providers use one row per maximal constant-byte run before
padding. An empty shard with $2^{29}$ identical live bytes needs four rows per endpoint RAM
provider. The wider native preset also admits an empty shard whose alternating bytes force at
least $2^{31}$ rows. For that execution the 100-table assembly has no witness at any header or
heights. [Canonical runs](SP1Clean/Semantics/Memory/MemoryIntervals.lean) · [Checked capacity examples](SP1CleanTest/Alignment/Core/FixedRamCapacity.lean)

## Supervisor Keccak

A separate supervisor profile supports `KECCAK_PERMUTE` alongside ordinary instructions
and the eight inline calls. The [mixed-trace compiler](SP1Clean/Proofs/Completeness/KeccakCertified.lean)
certifies the CPU and controller rows for each call. The
[permutation theorem](SP1Clean/Native/Chips/Keccak/PhysicalRounds.lean) characterizes
Keccak-f[1600] on 25 words and constructs a 32-row table for its 24 rounds.

The [remaining integration work](docs/semantics.md#supervisor-keccak) includes authenticating
the 50 memory accesses per call in the shard history. The 130-table shard and ArkLib ELF
theorems still cover the eight-call profile. Message padding and hashing arbitrary byte
strings lie outside the permutation theorem.

## Use and explore

With Lean and Git, build the reusable libraries and the SP1 chips independent of the
generated ISA model. These targets need no Rust, Node, Sail generator or external fixtures.

```sh
lake build
lake test
```

For the configured RISC-V proofs and integration checks, see the
[build guide](docs/contributing.md) for prerequisites.

```sh
python3 scripts/prepare_sail.py
lake env git -C .lake/packages/VCVio submodule update --init --depth 1
lake exe cache get
python3 scripts/run_bounded.py build LeanRV64D SP1Core ToClean SP1ToMathlib SP1CoreTest SP1Clean SP1CleanTest BootTables BootR1CS sp1Checks
python3 scripts/run_bounded.py run python3 scripts/check_examples.py --no-build
python3 scripts/run_bounded.py run python3 scripts/check_native.py smoke
```

The examples check an ADD assembly, a compiler-derived taken branch, and a verified LoadByte
fixed-table replacement, with malformed witnesses that must reject. A small
[counter machine](ToClean/Examples/Counter.lean) illustrates a closed semantics-to-AIR
equivalence without the full SP1 proof stack. See [contributing](docs/contributing.md) for setup
and full validation, and [examples](docs/examples.md) for the precise claims.

With Rust, [follow one ADDI row into a Plonky3 proof](docs/plonky3-demo.md).
The example completes the row with Clean's emitted code, verifies the guest's entire
trace, then changes the final PC and checks that the same proof fails.

## Read the library

| Document | Purpose |
|---|---|
| [Committed ELF](docs/committed-boot.md) | Runnable verifier, theorem dependencies, statistical error and field counts |
| [Machine to tables](docs/machine-tables.md) | Standalone counter, shared interfaces and commitment assumptions |
| [Semantics and scope](docs/semantics.md) | Execution contract, supported domain, proved results and limitations |
| [Architecture](docs/architecture.md) | Module ownership, public boundaries and consolidation direction |
| [Contributing](docs/contributing.md) | Build, tests, proof workflow and dependency changes |
| [Assurance](docs/assurance.md) | Trust policy, semantic review and reproducible checks |
| [Export and integration](docs/export.md) | Existing backends and the Clean-native Rust migration |

Lean is the implementation source. The integration direction is Clean's built-in Lean → Rust
AIR/witness export, with comparison against a pinned SP1 release in Rust. The reverse-extraction
pipeline is retired; its historical evidence remains in Git. [Tracking issues](docs/roadmap.md)
distinguish remaining export coverage from semantic proofs and the eventual cryptographic verifier.

Pins live in [Lake's manifest](lake-manifest.json), [the toolchain](lean-toolchain) and
[external provenance](scripts/provenance.json). Do not run bare `lake update`.
Proofs are kernel checked; the [assurance guide](docs/assurance.md) discloses generated Sail hooks
and the narrowly permitted native proof dependencies. No deployed SP1 verifier soundness or
formally verified Rust lowering is claimed.

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT), at your option.
