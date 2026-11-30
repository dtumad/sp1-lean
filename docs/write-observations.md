# Released WRITE observations

SP1 v6.10.0 reads the byte count from x12. It rounds the buffer address down to an eight-byte boundary and reads `ceil(((address % 8) + length) / 8)` words with `mr_slice_no_trace`. It converts each word to little-endian bytes, drops the head offset, and takes exactly the requested length. An unaligned, empty buffer consequently observes one word and emits zero bytes. Both JIT and portable implementations leave the cells' timestamps unchanged. The JIT register accessor reads x12 directly. [Released WRITE](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/executor/src/minimal/write.rs#L186-L206) · [JIT accessors](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/jit/src/context.rs#L150-L212) · [Portable word observation](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/executor/src/minimal/arch/portable/mod.rs#L176-L180)

The execution tracer records the ECALL's x11, x10 and x5 accesses. Its syscall dispatcher returns `Ok(None)` for WRITE. The released SyscallInstrs row has no x12 or buffer-word transition for WRITE. A compiler can recover the values of x12 and the covered RAM cells from the complete incoming Sail state and the genuine execution prefix. The native read-only observer recovers those same values from the authenticated incoming snapshot and preceding rows of the physical Memory history. [Released ECALL records](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/executor/src/tracing.rs#L905-L931) · [Released syscall dispatch](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/executor/src/vm/syscall.rs#L403-L413)

The native `HostCallChip` publishes the incoming clock, raw syscall code, x10, x11 and returned x5. Its complete Memory ledger equals that of the released instruction for every physical row, including padding. `HostRamReadChip` advances the predecessor timestamp of every traced RAM read. The eight-handler native verifier ties the read-only operands to the active WRITE and its host effect while preserving that Memory history. [Native execution theorem](../SP1Clean/Export/NativeShardSoundness.lean)

The local host boundary stores raw stdout/stderr bytes before the released formatter's UTF-8 conversion and line-oriented output. Public-value bytes append to the public output, and descriptor 14 prepends the buffer to the hint queue. Seven builtin hook descriptors consume the next declared reply only when its low-u32 descriptor and input bytes match. The returned hints precede the existing queue in the declared order. Matching a transcript authenticates that request and response association. Proving that the released builtin computes those response bytes requires formalizing each hook or explicitly binding an external result. The semantic construction uses this existing transcript boundary. [Released descriptor dispatch](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/executor/src/minimal/write.rs#L209-L242) · [Descriptor values](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/primitives/src/consts.rs#L95-L144)

The `WriteObservations.of_admissibleExecution` theorem constructs the released read packet at every actual WRITE cut, decodes the exact little-endian slice, and proves the descriptor effect. The executable observer’s `read?_eq_some_iff` theorem characterizes its accepted packets by the actual x12 value and every ordered word in that same Sail state. The `HostCallProjection.memory_values` theorem preserves every ECALL Memory interaction. The `traced_ram_incompatible` theorem identifies the timestamp change produced by a traced RAM read. [Kernel-checked construction](../SP1Clean/Proofs/Completeness/WriteObservations.lean)

At a physical cut, `wordAt` starts with the supplied snapshot and scans only preceding active rows in State-channel order. It takes the value of a push at the architectural effect slot for the queried key. When no such push exists, the row’s grounded read-backs and frame proof preserve the held value. The proof uses the original messages of active guest events, including HINT_READ RAM effects. All padding occurrences and weights stay in the canonical ledger. Multiple probes can use the same preceding write, including at the same cut. [Physical prefix proof](../SP1Clean/Soundness/WriteObservationHistory.lean)

The native `checkWriteInputs` procedure compares the proposed code, descriptor, and address with x5, x10, and x11. It compares the four proposed x12 limbs and every aligned word with the same prefix. `makePacket?` computes the length and word limbs from that history. `installed_cuts` derives the predecessor state for each cut of the currently supported host assembly from its constraints and balanced channels. State-channel ordering is proof-derived. On supplied ordered rows, the prefix checker establishes the read-only inputs. The eight-handler verifier uses the active ECALL, the dispatcher and the realized host transcript to recover the complete step. [Packet checker and constructor](../SP1Clean/Proofs/Completeness/WriteObservationPacket.lean) · [Installed-prefix theorem](../SP1Clean/Proofs/Completeness/WriteObservationCuts.lean)

## Committed public values and complete host effects

The guest library hashes the bytes passed to the public-values descriptor after issuing WRITE.
At HALT it emits eight COMMIT words. The released instruction AIR binds each selected digest
word to x11, and the SDK checks the hash of the supplied public-value bytes against that digest.
This is the release-facing public output contract. A guest can also issue ECALL directly.
The stronger native host contract tracks the actual buffer at each WRITE, raw stdout/stderr
bytes, queued hints and matched requests and replies. Values enqueued by WRITE can affect a
later HINT_READ even when the caller only inspects the final guest state.
[Guest WRITE wrapper](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/zkvm/entrypoint/src/syscalls/io.rs#L13-L31) · [Guest HALT](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/zkvm/entrypoint/src/syscalls/halt.rs#L24-L42) · [COMMIT AIR](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/machine/src/syscall/instructions/air.rs#L350-L367) · [SDK verification](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/sdk/src/prover.rs#L172-L220)

Lean exposes the SDK check as `StockPublicOutput.acceptsCore` for a list of typed Core shard
records and `Claim.accepts` for the exit code and digest shared by Core and Compressed. The last
Core record supplies the claim. Its 32 bytes match either SHA-256 or BLAKE3 of the supplied
public bytes. The default status requires success. The native header and the release commitment
adapter project to the same claim when their exit codes agree. Version, layout and cryptographic
proof checks surround this public-output check in the SDK.
[Formal statement](../SP1Clean/FormalModel/Contracts/StockPublicOutput.lean) · [Release-vector tests](../SP1CleanTest/Core/StockPublicOutput.lean)

## Physical memory versions

Each incoming CPU clock falls between two successive effect-slot pushes at a given register
or RAM location. The original typed Memory messages supply both clocks and the held four-limb
word. The incoming snapshot supplies the first value. The final version extends through the
outgoing cut. If a location has no effect-slot push, its snapshot value covers every cut.
The interval inventory preserves repeated pushes in physical order. From the installed
constraints and ledger balance, Lean identifies the unique clock-selected version with the
paired Sail state. The packet theorem applies that join to x12 and to every aligned buffer
word, including when several calls observe the same cell.
[Physical intervals](../SP1Clean/Soundness/WriteVersionIntervals.lean) · [Installed cut theorem](../SP1Clean/Proofs/Completeness/WriteObservationCuts.lean) · [Packet characterization](../SP1Clean/Proofs/Completeness/WriteObservationPacket.lean)

At SP1's finer Memory-record times an access supplies its pulled word from the previous clock
up to its own push. The last pushed word survives after that time. The existing per-location
balance proof supplies these record handoffs even for aliased touch slots. The native observer
registers its probe alongside the physical producers. On the 117-table observer, one replay
from the incoming snapshot supplies the reads for every chronological WRITE. For an untouched
word, the spatial compiler intersects a fixed snapshot interval with the gap between consecutive
original Memory keys to supply the matching probes at their CPU cuts.
[Typed Memory record intervals](../SP1Clean/Proofs/Completeness/MemoryVersionHistory.lean)

## Native probe table

An active `WriteProbe.component` row pulls one private version containing the location, a
closed clock interval, and a four-limb word. The circuit enforces a canonical x12 or aligned
RAM key, 16-bit limbs, and inclusive integer clock comparisons. It pushes the same key and
word together with the absolute incoming clock. The demand guard compares that full receipt
with the requested read. Padding gives both messages zero multiplicity. Probes use neither
a guest event nor a new guest Memory timestamp.
[Observer circuit](../SP1Clean/Proofs/Operations/WriteProbe.lean) · [Physical signed messages](../SP1Clean/Proofs/Operations/WriteProbeLedger.lean)

`installed_table` builds an ordinary Clean table from a finite list of requests at checked
physical execution cuts. Repeated requests retain their positions and values. Genesis admits
clock zero and a final version admits the largest 48-bit clock. When a physical provider
offers a smaller range inside an authentic version, `installed_read_of_restriction` identifies
the checked result with the held Sail word at the same cut. The enclosing host assembly must
authenticate every version supply and balance both private channels.
[Interval encoding and replay](../SP1Clean/Proofs/Completeness/WriteProbeInputs.lean) · [Table generation](../SP1Clean/Proofs/Completeness/WriteProbeTables.lean)

## Physical sources

The two verifier-fixed x12 rows bind the first and last CPU cuts to the actual snapshot
register. Register refreshes retain both original bus timestamps and the unchanged word.
The ordinary, ECALL and HINT_READ components publish each original Memory predecessor from
its previous timestamp through the incoming CPU clock. A genuine push at the incoming
clock is value-preserving. The eight-tick gap between CPU cuts ensures that truncating a
mutating access's predecessor interval at its incoming clock retains every eligible probe.
The chronological selector picks the first later push, or the final suffix when none exists.
[Incoming-cut proof and selector](../SP1Clean/Proofs/Completeness/WriteAccessIntervals.lean)

Both ordered finalizers publish the actual last Memory record through the largest 48-bit
clock. Valid queries outside the touched inventory enter both sorted boundaries. The batch
builder runs the source and final circuits at every new key and returns their physical row
arrays. The snapshot circuit supplies the authentic zero-timestamp word. Its unit Memory push
cancels the finalizer's unit pull, and the suffix covers every representable clock.
[Sparse boundary construction](../SP1Clean/Proofs/Completeness/WriteSparseBoundaries.lean) · [Fixed x12 rows](../SP1Clean/Native/Operations/WriteProbeRegisterBoundary.lean)

The 25 protected ordinary families, ECALL, both HINT_READ word variants, the register refresh
and both ordered finalizers form a 31-component source group. The raw LogUp bound counts
the supplier height plus each source height times its number of pull sites, including padding.
When this total fits the prime field, raw receipt balance and the supplier’s physical constraints
trace each positive version to a specific original source. All original guest Memory multiplicities and padding are preserved. At canonical
ordinary-block data, mixed execution constructs each protected ordinary table with one to
three predecessor occurrences on every physical row. ECALL contributes three and each
HINT_READ word contributes one. The observer retains each publisher at its original physical
position. On the 118-table native shard, the eight-handler soundness theorem recovers State
and Memory histories on the same accepted witness. The realized Memory replay covers CPU,
HINT_READ and refresh occurrences and supplies each WRITE's register and RAM queries.
[Realized Memory replay](../SP1Clean/Export/WriteRealizedReplay.lean) · [Source inventory](../SP1Clean/Soundness/WriteAccessInventory.lean) · [Mixed ordinary construction](../SP1Clean/Proofs/Completeness/WriteOrdinaryTables.lean) · [Mixed refresh construction](../SP1Clean/Export/WriteRefreshTables.lean)

## Read-only probe demand

Along a successful execution, let `C` count WRITE packets, `W` count the aligned words
in those packets and `B` count the bytes requested through x12. The packet lengths sum
to the existing `readBytes` charge. Each ECALL consumes 264 ticks and rounding the two
buffer endpoints gives `8W ≤ B + 14C`. These bounds cover ignored descriptors as well as
callbacks and ordinary outputs.

At `fixedProviderPreset`, `C ≤ 63,550` and `W ≤ 266,449,516`. Together at most
266,513,066 x12 and RAM probes fit a power-of-two height of `2^28` for the native table's
one row per probe. Each physical row contributes one occurrence to each of its two private
channels, including zero-weight padding. [Semantic packet accounting](../SP1Clean/Proofs/Completeness/WriteProbeDemand.lean) · [Preset bound](../SP1Clean/Export/WriteProbeCapacity.lean)

The six-table compiler routes x12 and touched words to their temporal predecessors. It
routes untouched words through the intersection of a fixed source interval and a gap in
the original Memory keys. One probe table serves both groups. Its receipts agree with
the original packet demand in clock, key, four value limbs and multiplicity. At native
limits, all five read protocols have exact physical counts, signed balance, field fit and
matching active occurrences. The 121-table spatial installation retains all 31
original publisher arrays, places the five existing read roles at slots 98–102, and
adds the opening and its fixed word source at 118 and 119. The event counter occupies
slot 120. Its complete event ledger contains one site per padded ROM row and one
terminal debit for the routed tape. The compiler checks the row constraints of all 121
tables with the prover data derived from their combined physical rows. The cumulative
read extension checks all 123 tables. Its addition rows record the lengths of the
actual dispatcher at slot 106, and its final sum equals the execution's read-byte use.
The compiler proves whole-shard balance and field fit for the 31-publisher readback
channel, versions, read receipts, packet headers, buffer cursors, fixed aligned
words and ordered gaps. The opening rows use the actual gaps between touched Memory
keys. Each opening reads the fixed source and the ordered gap and publishes the clipped
version at its actual count. The four endpoint comparisons use 22 local cells each.
The successor uses six and represents the rank of the greatest key as `2^48`, below the
exclusive terminal `2^48 + 1`. The guarded row has 418 cells and 413 local constraints.
Its three signed interactions contribute zero shared Byte sites.
[Six-table compiler](../SP1Clean/Export/WriteSplitPacketTables.lean) · [Physical installation](../SP1Clean/Export/SpatialReadCompilation.lean) · [Gap funding](../SP1Clean/Export/OrderedMemoryGapFunding.lean)

## Physical buffer coverage

Each native buffer span consumes the authenticated WRITE header. It seeds a cursor at
`address / 8` and closes it at `(address + length + 7) / 8`, using the full byte sum.
Each buffer word consumes one read-only receipt for the aligned RAM address at the
incoming ECALL clock and advances that cursor by one. Balance forces every index in
the interval to occur exactly once. An empty unaligned buffer observes its containing
word. An empty aligned buffer at `2^48` has no word rows and preserves the one-past
endpoint. The span and word rows forward the complete checked header and raw word to
the host-effect receivers. [Physical components](../SP1Clean/Proofs/Operations/WriteBufferPhysical.lean) · [Exact coverage](../SP1Clean/Soundness/WriteBufferCoverage.lean) · [Table construction](../SP1Clean/Proofs/Completeness/WriteBufferTables.lean)

## Native stream and queue endpoints

The native WRITE observer decorates 31 of the supervisor’s 98 tables and adds 19
observation and allocation tables. The public shard adds the immutable commitment
declaration source as its 118th table. [Public shard construction](../SP1Clean/Export/NativeShardCompilation.lean)

The classified WRITE header opens a guest interval at the incoming ECALL clock.
Each grouped word consumes its original eight observed lanes. The receipt checks the selected
lanes against one or two aligned destination blocks and checks the last block's actual extent.
This preserves empty and ignored writes, repeated positions, and writes crossing a block
boundary. The public verifier seeds all four chronological counters and requires the final
stdout, stderr, public-output and hook positions from the two snapshots. Hook metadata includes
the supplied reply's descriptor, request length and number of returned hints. For an admissible
execution, the dispatcher gets its incoming clock from the last WRITE, or from the source clock
when there has been none. Its four counters come from the actual host prefix. Each WRITE
generates one active physical row, including empty and ignored writes. Its outgoing cursor
agrees with the post-call snapshot, and demand padding fits the call-count bound. The constructor
visits each CPU event once, carrying the previous WRITE clock and persistent queue cursor.
A missing required guest read fails the same replay.
[Dispatcher construction](../SP1Clean/Proofs/Completeness/WriteDispatchTable.lean) · [Ordered replay](../SP1Clean/Proofs/Completeness/WriteDispatchReplay.lean)

A direct hint or hook emits a queue-allocation ticket. The opening table consumes the
ticket, and the step table authenticates the new nodes. The seed and word tables bind each
fresh pointer to its padded payload. Direct-hint placements read their private blocks from
the same funded word array. [Installed allocation tables](../SP1Clean/Export/WriteInstalledAllocations.lean) · [Allocation and block ledgers](../SP1Clean/Export/WriteFundedInstallation.lean)

At the native read and tick limits the call demand pads to at most `2^16` rows and grouped
word demand to at most `2^28`. Each word emits two physical block occurrences. The 75-column decoder uses 64 local
bit witnesses to produce the eight little-endian lanes of the authenticated word. Its only
channel interactions are the original word pull and the octet push at the same key and clock.
Dispatch uses four shared SP1 Byte occurrences per padded call. Fixed payload blocks and metadata rows fit heights `2^29` and `2^30` under the
existing endpoint budgets. These bounds measure this fragment. Other components on the same
channel also contribute to the complete assembly total.
[Joint occurrence formula](../SP1Clean/Proofs/Completeness/WritePlacementCapacity.lean) · [Paid fixed heights](../SP1Clean/Proofs/Completeness/WriteFixedDataCapacity.lean)

To recover the outgoing hints, follow the final private head through the persistent store.
Each node lookup fixes its tail and length. Each word lookup fixes eight bytes and the
last-word flag, including the padding word of an empty hint. Reaching pointer zero after
the last target buffer establishes equality of the complete queue. This permits a final
head or allocation frontier larger than the queue length after a pop.
[Snapshot lookup characterization](../SP1Clean/Semantics/Host/HintQueueSnapshot.lean)

The native assembly installs one fixed row per outgoing padded word and a single terminal
row. The terminal consumes the complete private queue state, starts the word walk at its
actual head, and requires the last cursor to reach zero. Every word takes its ordinal,
flags, byte length and contents from the public target. The constructor follows the actual store after replay, including surviving allocations.
The generated word and seal tables satisfy the local constraints and close the complete
signed walk ledger, including padded zero multiplicities. The seal consumes the private
head, allocation frontier and clock exactly once. The next shard starts from its own
canonical numbering of that target. The boundary payload covers all padded words,
giving a physical reader height of at most `2^26` under the fixed-provider preset.
At padded height `h`, these two tables contribute `2h + 2` walk occurrences, `h` node
occurrences, `h` word occurrences and two state occurrences. The generated Rust fixture
uses both production source tables to prove and verify an outgoing suffix after a pop.
The backend rejects a changed tail on its aligned padding word and a changed terminal
allocation frontier.
[Physical reader](../SP1Clean/Native/Operations/HintQueueSnapshot.lean) · [Constructive ledger](../SP1Clean/Proofs/Completeness/HintSnapshotLedger.lean) · [Capacity](../SP1Clean/Export/HintSnapshotCapacity.lean) · [Backend fixture](../rust/sp1-comparison/tests/hint_source_export.rs)

Raw acceptance of the native observer determines a unique persistent hint store. The
incoming snapshot fixes the original nodes. The physical allocation walk gives one fresh
pointer per active node in order, and the word walk recovers its exact byte length and
contents, including empty buffers and aligned terminal padding. This covers popped nodes
and words with no later readers. Following the sealed head in this store returns exactly
the public outgoing hint buffers. [Native store uniqueness](../SP1Clean/Export/WriteAllocationStoreUnique.lean)

At the fixed-provider preset, the grouped guest words, fixed endpoint blocks and four
allocation tables share a single funded word array. Their three private allocation
channels and the external block channel balance and satisfy Clean’s field-count check.
The table heights bound the full block ledger by 939,524,096 occurrences, including
inactive rows and repeated lookups. [Preset bound](../SP1Clean/Export/WriteBlockPreset.lean) · [Physical installation](../SP1Clean/Export/WriteFundedInstallation.lean)

For an accepted native witness, the chronological WRITE rows recover the bytes appended
to stdout, stderr and public output during this shard from the same realized Memory replay.
A direct hint binds its bytes to
the new node in the persistent store, and a hook binds its request to the supplied reply.
Acceptance of the 118-table native shard yields a trace of complete Sail and host transitions
between the supplied endpoints. On that trace, the full release statement holds exactly when
its measured resource usage fits the public limits. The stock verifier exposes the public-values digest.
[Realized WRITE transcript](../SP1Clean/Export/WriteRealizedTranscript.lean) · [Native shard soundness](../SP1Clean/Export/NativeShardSoundness.lean) · [Stock public statement](../SP1Clean/FormalModel/Contracts/StockPublicOutput.lean)
