# Roadmap

The [native formal ensemble](../SP1Clean/Export/NativeShardRealization.lean) proves
soundness and constructs witnesses for the installed shard preset. The
[partition compiler](../SP1Clean/Export/BoundaryPayloadPartition.lean) cuts a single
admitted tape into accepted shards. The [commitment scan](../SP1Clean/Export/ShardCommitmentChain.lean)
binds the public banks across the cuts.

The [packed table relation](../backends/arklib/BootTables.lean) has public capacities
and [field offsets](../SP1Clean/Export/BootGeometry.lean). The next milestone is
to fix every provider and verifier expression from the public ELF claim and row
budget. Private hints and the outgoing state still specialize the installation.
The [semantic contract](semantics.md), [architecture](architecture.md) and
[assurance boundaries](assurance.md) distinguish the claims under review.

| Owner | Scope |
|---|---|
| [#16](https://github.com/dtumad/sp1-lean/issues/16) | Native-owned types, Semantics/Circuits/Machine/Export organization, model and inventory consolidation |
| [#33](https://github.com/dtumad/sp1-lean/issues/33) | Lean module system and public visibility, including generated Sail |
| [#28](https://github.com/dtumad/sp1-lean/issues/28) | Clean built-in export, final facade and executable data-only compiler |
| [#29](https://github.com/dtumad/sp1-lean/issues/29) | Released Core memory handoffs, SDK output, Rust comparison and costs |
| [#6](https://github.com/dtumad/sp1-lean/issues/6) | Durable replacement of the generated RvfiDii elaboration workaround |
| [#41](https://github.com/dtumad/sp1-lean/issues/41) | Measured residual build hotspots |
| [#152](https://github.com/dtumad/sp1-lean/issues/152) | Clean API adoption and retirement of local extensions |

Keep the Lean-only default independent of generated sources and external tools.
A migration is complete once its consumers use the new interface, superseded code
has been removed and the strict build, lint, tests and compiled trust checks pass.
Preserve independent Rust comparison for changes to exported circuits or pins.
Measure proof performance before changing expensive consumers.
