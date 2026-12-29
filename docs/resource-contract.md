# Native resource contract

A shard has two kinds of cost. A run spends ticks, moves bytes and changes the amount of
live data. A witness occupies rows and emits a finite list of interactions on each channel.
The [semantic predicate](../SP1Clean/FormalModel/Shard.lean) measures the first.
The [physical inventory](../ToClean/Air/Footprint.lean) measures the second.

## What the final assembly proves

Use the results in `SP1Clean.Export.NativeShard.SpatialReads.Payload` for the complete
native shard, including WRITE and the other seven host calls. An installation fixes the
image, complete source and target snapshots, immutable commitment declarations and limits.

| Question | Result |
|---|---|
| What does raw Clean acceptance imply? | [`soundness`](../SP1Clean/Export/BoundaryPayloadSoundness.lean) recovers the canonical header and a tape satisfying `ReleaseStatementExecution` for the supplied limits. It applies at arbitrary accepted heights. |
| Can we build an accepted witness for that particular tape? | [`complete`](../SP1Clean/Export/BoundaryPayloadCompleteness.lean) constructs it when the limits are componentwise at most `fixedProviderPreset`. It proves that `compileBoundary?` returns the witness and that the checker accepts those events. |
| Is a specific header and tape accepted? | [`exact_execution`](../SP1Clean/Export/NativeShardRealization.lean) gives the equivalence under the same preset hypothesis. The release predicate also checks the [link encoding and commitment matches](../SP1Clean/FormalModel/ShardRelease.lean). |
| What changes at the public ELF boundary? | [`elf_executes_iff`](../backends/arklib/BootTables/Public.lean) uses `releaseLayout` and preserves the particular private hint suffix. The installed relation checks the boot data and endpoint inside the assignment. See the [proof map](machine-tables.md). |

The [native limits](../SP1Clean/Semantics/Resources/ResourceLimits.lean) allow $2^{24}$ elapsed
ticks, $2^{21}$ events and $p-1$ units for each other field. The
[fixed provider preset](../SP1Clean/Export/InstalledFixedPreset.lean) tightens two ceilings at
the KoalaBear prime. It permits at most $2^{29}+124$ boundary bytes and $2^{24}$ cumulative
host write bytes. The alternating-memory example below shows why the broader native profile
alone cannot suffice for the fixed providers.

## Ranges and representation

`AddressRange` contains half-open bounds. `MemorySpan` checks the natural sum before
narrowing to the encoded width and determines the eight-byte cells touched by a request.
An empty request may start at the upper endpoint. Every start must lie between the bounds.

The guest accesses `[2^16, 2^48)`. The complete Sail snapshot can also contain bytes below
the guest range, in `[0, 2^16)`. Both ranges come from `NativeLayout`. The broader Sail
semantics permits misaligned accesses. The native encoding requires width alignment for
ordinary loads and stores, including loads to x0.

The clock has two 24-bit limbs. Each active CPU source has phase one modulo eight.
The [CPU reader](../SP1Clean/Native/Readers/CPUState.lean) enforces this with a 13-bit
lookup on `(clk_0_16 - 1) / 8`. The phase leaves room for all four local clock offsets.
The native profile records it explicitly because Sail retirement alone does not imply it.
An empty identity, including an already stopped identity, keeps its clock. The final PC
and clock must fit their encodings even when there is no next fetch.
[Encoding proof](../SP1Clean/Soundness/HostFinalMemoryEncoding.lean)

## Quantities and proof ownership

Every ceiling is inclusive. [`ResourceUsage.Fits`](../SP1Clean/Semantics/Resources/ResourceUsage.lean)
covers the first ten quantities below. `PhysicalFits` handles the final two separately.

| Quantity | Measurement | Enforcement / construction owner |
|---|---|---|
| events, ticks | Actual event tape and 8/264-tick durations | Ordered CPU occurrences and public clock boundary |
| readBytes | Requested WRITE bytes. VERIFY reads none | Bound host requests and byte observations in `HostFootprint`/`MemorySpan` |
| writeBytes | Actual emitted host bytes, including mandatory HINT_READ padding | Word/write inventory and permission checks with hint word construction |
| allocatedHints | Cumulative fresh hints, including hook replies, independently of later pops | Persistent queue and fresh-node inventory |
| liveHints, liveHintBytes | Maximum actual queue occupancy over complete prefixes | Queue state and authenticated peaks |
| requests | Peak complete request-list length, including incoming observations | Request tables and host interpreter |
| outputBytes | Accumulated public/stdout/stderr bytes | Complete host boundary and WRITE observations |
| boundaryBytes | Live nonzero RAM plus length-prefixed host payload and Sail output strings, maximized over boundaries | Source verifier and charged changes at every retirement |
| tableRows | Physical rows in each table, including providers/refresh/padding | Actual table inventory and all-table construction |
| channelOccurrences | Complete occurrence count in each registered channel | Clean ledger capacity and exact footprint accounting |

## From endpoint checks to the peak over all cuts

The [endpoint subcircuit](../SP1Clean/Native/Operations/ResourceBoundary.lean) checks finite
occupancy, elapsed ticks and final PC and clock ranges. The outgoing State token binds
the clock. Ordinary events cost eight ticks and host calls cost 264. An elapsed-tick
bound alone cannot enforce a tighter independent event count or a byte budget.
The [endpoint regression](../SP1CleanTest/Core/ShardResources.lean) passes both endpoints
while exceeding the padded-write limit.

The full assembly counts the fetched events, authenticates the host effects and checks
changes in occupancy. The [persistent hint inventory](../SP1Clean/Proofs/Completeness/HintInventory.lean)
has the initial node count plus every allocation in the prefix. Popping a hint preserves
its historical pointer. Every historical hint once contributed its length to the live-byte
peak. The two count bounds at the native prime also keep the allocation frontier within 48 bits.

A run adds work across successive pieces and takes the maximum of live quantities over all
cuts. Empty pieces still check their incoming occupancy. The finite snapshot counts live
nonzero RAM after removing shadowed writes and zeros. Its payload measure also counts
length-prefixed host data and Sail output strings. It measures variable content, excluding
fixed platform fields.

The [two-store example](../SP1CleanTest/Alignment/Core/BoundaryPayload.lean) writes one
to a zero byte and clears it. A carried output stream puts both endpoints at $p-1$ bytes
while the intermediate state costs $p$. The [prefix proof](../SP1Clean/Export/BoundaryPayloadSoundness.lean)
uses `boundary_at_cut_le` for every position of the recovered execution. Thus an assignment
for the final assembly cannot certify that tape under the smaller ceiling.

## Exact physical accounting

`ToClean/Air/Footprint.lean` measures the public verifier's operations and every physical table.
For each raw channel, `channelOccurrences` adds the verifier's occurrence count to each table's
height times its circuit's syntactic interaction width. `channelOccurrences_eq_length` proves
this is exactly the evaluated ledger length. Repeated keys, zero multiplicities, refreshes and
inactive padding all spend capacity. No deduplication or multiplicity filter is involved.
`PhysicalFits` checks every table height and every registered channel against numeric ceilings.
`ChannelCapacity` is precisely Clean's existing strict field-characteristic bound.

The final compiler proves the registered ledgers fit the field for its actual witness,
including the [additional boundary payload channels](../SP1Clean/Export/BoundaryPayloadFieldFit.lean).
A tighter user-selected `PhysicalFits` bound requires a separate proof. In particular,
setting `tableRows` to zero leaves semantic admissibility unchanged. The [public ELF layout](../backends/arklib/BootTables/Public.lean)
has its own per-family capacity policy.

In a nonempty address window the fixed RAM inventory has one row plus the number of changes
between neighboring byte values. The empty window has no logical rows. Every row covers
a nonempty run, and every byte has exactly one covering row. Any sound interval table
with complete coverage must contain at least as many rows. Clean pads the inventory to a
power of two and charges one occurrence per physical row. On KoalaBear the provider itself
fits exactly when there are fewer than $2^{30}$ interior changes.
[Maximal runs and minimality](../SP1Clean/Semantics/Memory/MemoryIntervals.lean) ·
[Installed RAM bound](../SP1Clean/Export/FixedRamCapacity.lean)

A region of $2^{29}$ identical nonzero bytes, surrounded by zeros, needs three runs and four
padded rows. An alternating-byte region can exceed $2^{30}$ changes while leaving both endpoints
within the native byte ceiling. In the checked alternating example the installed raw statement
fails for every public header and height vector, even though the empty release trace is valid.
[Capacity examples](../SP1CleanTest/Alignment/Core/FixedRamCapacity.lean)

For a public boundary payload ceiling of at most 536,871,036 bytes, the 125-byte minimum
boundary overhead and the bound of two changes per live byte give at most $2^{30}$ rows per
endpoint RAM provider. Each then leaves at least 1,056,964,608 occurrences on its own KoalaBear
channel. Every checked instruction also pays for a distinct live source byte. Every writable
gap ends at an instruction start or the address limit. Those facts bound each fixed Program and
permission provider by $2^{29}$ rows at the same ceiling. The remaining providers, consumers, public operations and
padding also spend capacity on their respective channels.
[Fixed image capacity](../SP1Clean/Export/FixedImageCapacity.lean)

The source boundary pays an eight-byte length prefix and the actual payload of every initial
hint. That covers a node and every mandatory padded word in its fixed inventory, including the
extra word for aligned buffers. For any boundary ceiling at most $p-1$, each source provider has
at most $2^{28}$ physical rows. Its channel retains exactly one occurrence per row. Fresh nodes
allocated during the shard have a separate inventory and cost.
[Fixed hint providers](../SP1Clean/Export/FixedHintCapacity.lean)

Every HINT_READ with payload length `n` pays for exactly `n / 8` continuing words and one
final word, including empty and word-aligned payloads. In each physical word row the installed
circuit emits eight write-permission requests, two Memory occurrences, two host RAM occurrences
and twelve Byte occurrences. The call handler emits another twelve Byte occurrences. These
counts include padding and retain the cancelling RAM pair. At the separate demand heights of
these three tables, permission occurrences cost at most twice the charged write bytes, each RAM
ledger at most half, and Byte at most six times. Other producers and the providers also use
these shared channels. The final bound combines their physical counts.
[Semantic charge](../SP1Clean/Semantics/Resources/HintReadDemand.lean) · [Physical bounds](../SP1Clean/Proofs/Completeness/HintReadCapacity.lean)

Each ordinary event enters one of 25 chronological instruction buckets. Empty buckets
have height zero. The sum of independently padded heights is at most twice the ordinary
event count. DivRem uses a nonzero inactive divisor. Every row emits a successor receipt,
including a zero-weight occurrence on the suffix. The [instruction tables](../SP1Clean/Proofs/Completeness/MixedInstructionTables.lean)
use the frontier before the event. [ECALL decoding](../SP1Clean/Proofs/Completeness/MixedSyscallRows.lean)
recovers all eight kinds of successful host calls from the 65-column instruction rows.

The [mixed bump inventory](../SP1Clean/Proofs/Completeness/MixedBumpInventory.lean)
includes at most three register refreshes per instruction or ECALL. StateBump handles
carries out of the 24-bit clock limb and either lower 16-bit PC limb. At the preset,
MemoryBump has at most $2^{23}$ rows and StateBump at most $2^{21}$. Both emit six Byte
occurrences per physical row and two on their own channel.
[Carry examples](../SP1CleanTest/Alignment/Core/MixedStateBumpEdges.lean) ·
[Constructed tables](../SP1Clean/Export/InstalledBumpTables.lean)

## Representation and retirement

The following smaller results have independent hypotheses and uses.

- The [ordinary compiler footprint](../SP1Clean/Proofs/Completeness/PhysicalFootprint.lean)
  counts one row per event or provider occurrence, an empty SyscallInstrs table and one
  mandatory Halt padding row. [State and Memory](../SP1Clean/Proofs/Completeness/ChipLedger.lean)
  require chronological agreement or chains by location. [Consumer closure](../SP1Clean/Proofs/Completeness/ConsumerClosure.lean)
  derives Program polarity directly. Its Byte balance result assumes nonpositive demand
  on the provider-free ledger. Both channel counts apply after rebuilding providers.
- The [public endpoint extension](../SP1Clean/Soundness/ResourceFootprint.lean) preserves
  all prior ledgers and charges six fresh occurrences. A positive interaction width on a
  registered channel bounds that table's height. Silent tables need separate height bounds.
- The [seven-handler assembly](../SP1Clean/Export/InstalledExecutionResources.lean)
  excludes WRITE. Its intermediate release criterion isolates the peak payload condition.
  [Growth by at most eight bytes per ordinary retirement](../SP1Clean/Export/InstalledBoundaryGrowth.lean)
  suffices to recover the broader native bound at the fixed preset. The
  [short shard](../SP1Clean/Export/ShortShard.lean) and [chain](../SP1Clean/Export/ShortShardChain.lean)
  proofs give separate results from endpoint clock gaps.
- The [preserved access plan](../SP1Clean/Proofs/Completeness/SemanticAccess.lean) and
  [release rows](../SP1Clean/Proofs/Completeness/ReleaseInstructionRows.lean) recover
  refreshes and ordered accesses for each instruction family at the preceding mixed
  frontier. Alignment comes from the decoded access and link bounds from the release claim.

The native proof concerns Lean's execution and constraint relations. The
[released SP1 comparison](export.md) checks a separate implementation boundary.
