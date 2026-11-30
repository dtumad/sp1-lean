<div align="center">

![SP1 Lean](./.github/assets/header.png)

Verified RISC-V circuits in Lean, built with the public Clean DSL

</div>

This library gives SP1-style RISC-V chips semantic specifications, native Clean implementations,
soundness and completeness proofs, and bridges to the generated RISC-V Sail model. It also
contains the execution model, authenticated memory/host boundaries, and whole-machine proof
infrastructure needed to assemble those chips.

**Soundness.** Raw acceptance of the 100-table assembly yields a trace between the supplied
complete Sail, host and clock states for all 25 ordinary instruction families and seven host calls.
On the native preset, every clause of the released execution statement follows for a shard
whose public clock advances by fewer than 16 ticks. For an arbitrary-length accepted shard,
the remaining comparison is the peak boundary payload on that same trace.
[Installed theorem](SP1Clean/Export/InstalledAssembly.lean) · [Short shards](SP1Clean/Export/ShortShard.lean) · [General release criterion](SP1Clean/Export/InstalledExecutionResources.lean)

**Constructive completeness.** A release-encodable bounded execution supplies instruction rows for all 25 ordinary
families and all eight modeled host calls, the four observation tables, and a persistent hint
store that retains popped nodes. Each WRITE length and
aligned guest-buffer read has an original generated Memory row with the required address,
value and clock interval. From those reads, the compiler builds five observer tables with checked
constraints, exact heights and five balanced channels. The same execution supplies all eighteen
commitment tables and four ordinary observation tables. Both commitment-state channels balance
at the supplied snapshots, including repeated writes to a lane. The compiler also funds the Program ROM and both register and RAM snapshots from the actual reads
and finalizers. The constructor takes the other supervisor tables as a typed argument.
[Remaining supervisor slots](SP1Clean/Export/WriteMixedFixedResources.lean) · [Native observer construction](SP1Clean/Export/WriteObservationReadBuild.lean)

The native 117-table observer extends WRITE with read-only guest-memory observations. A single
pass over the mixed execution constructs the dispatcher and the four allocation tables.
Every hint node retains its permanent pointer, and every padded word binds to the actual
bytes even after a pop. At the fixed-provider preset, one physical witness combines the
generated read, dispatch, allocation and outgoing queue tables.
Five read and two commitment ledgers balance. Four classifier handoffs and four allocation or
block channels also pass the field-count test and match all active messages. Raw native
acceptance determines a unique persistent store, including the bytes of nodes popped during
the shard, and its sealed head recovers the entire outgoing hint queue. The stock SP1
statement exposes the committed public-values digest.
[Joint construction](SP1Clean/Export/WriteJointObservation.lean) · [Unique queue store](SP1Clean/Export/WriteAllocationStoreUnique.lean) · [Stock statement](SP1Clean/FormalModel/Contracts/StockPublicOutput.lean)

The remaining capstone must construct one witness for all installed tables and prove its
channel balances and physical capacity. [Mixed instruction rows](SP1Clean/Proofs/Completeness/MixedSyscallTable.lean) · [WRITE read funding](SP1Clean/Export/WriteMixedReadFunding.lean) · [Hint inventory](SP1Clean/Proofs/Completeness/HintInventory.lean) · [Capstone obligations](https://github.com/dtumad/sp1-lean/issues/12)

The fixed RAM providers use one row per maximal constant-byte run before padding. An empty
shard with $2^{29}$ identical live bytes needs four rows for each endpoint RAM provider.
The native preset also admits an empty shard whose alternating bytes force at least $2^{31}$
rows. That execution has no installed witness at any public header or heights.
[Canonical runs](SP1Clean/Semantics/Memory/MemoryIntervals.lean) · [Checked capacity examples](SP1CleanTest/Alignment/Core/FixedRamCapacity.lean)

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
