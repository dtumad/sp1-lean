<div align="center">

![SP1 Lean](./.github/assets/header.png)

Verified RISC-V circuits in Lean, built with the public Clean DSL

</div>

This library gives SP1-style RISC-V chips semantic specifications, native Clean implementations,
soundness and completeness proofs, and bridges to the generated RISC-V Sail model. It also
contains the execution model, authenticated memory/host boundaries, and whole-machine proof
infrastructure needed to assemble those chips.

## Native shard completeness

**Constructive completeness.** Every release-encodable local execution within the fixed-provider
preset supplies a witness at its canonical public header. The 123-table allocation-bounded verifier
accepts exactly the supplied event tape on that witness. All 62 registered channels balance and
fit the field, including repeated messages and padding. The 125-table hint-occupancy verifier
also accepts the execution at the generated heights and funds all 64 channels.
[Completeness theorems](SP1Clean/Export/NativeShardCompleteness.lean) · [Exact-tape checker](SP1Clean/Export/SpatialTapeStatement.lean) · [Physical channel inventory](SP1Clean/Export/SpatialChannelCount.lean)

**Soundness.** Raw acceptance recovers a path between the supplied complete Sail, host and clock
endpoints, covering all 25 ordinary instruction families and all eight host calls. The
allocation-bounded verifier proves the header, commitments and limits on ticks, events, bytes
read, padded bytes written and hint allocations. The 125-table verifier also proves the peak
live hint count and peak live hint bytes. On that path, the remaining condition for the full
release statement is the peak size of the complete boundary across all execution cuts.
[Execution and resource bounds](SP1Clean/Export/SpatialAllocationSoundness.lean) · [Hint peaks and remaining condition](SP1Clean/Export/HintOccupancyCapstone.lean)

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

## Use and explore

```sh
python3 scripts/prepare_sail.py
lake build --wfail --iofail
lake test
lake build --wfail --iofail SP1Clean SP1CleanTest
python3 scripts/check_examples.py
```

The examples check an ADD assembly, a compiler-derived taken branch, and a verified LoadByte
fixed-table replacement, with malformed witnesses that must reject. A small
[counter machine](SP1CleanTest/Alignment/Examples/Counter.lean) illustrates a closed semantics-to-AIR
equivalence without the full SP1 proof stack. See [contributing](docs/contributing.md) for setup
and full validation, and [examples](docs/examples.md) for the precise claims.

## Read the library

| Document | Purpose |
|---|---|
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
and the narrowly permitted native proof dependencies. No cryptographic verifier soundness or
formally verified Rust lowering is claimed.

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT), at your option.
