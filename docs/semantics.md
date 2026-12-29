# Semantics and scope

The 130-table native Clean AIR realizes **bounded local execution segments** with complete
Sail, host and clock endpoints and all eight constrained calls. Fix the image, commitments,
source and target snapshots, and resource limits within the installed shard preset. For
every claimed header and event tape, Lean proves

```text
(∃ witness, witness.publicInput = header ∧ checkExecution context witness events = true)
  ↔ header = context.header ∧ ReleaseStatementExecution limits SP1Prime commitments image source target events
```

The compiler constructs the witness from the public context and event tape. Conversely,
raw acceptance at any header and physical heights implies the release execution without
assuming the construction preset. The release domain includes immutable declaration agreement,
resource ceilings at execution cuts, and the enabled jump-link bound. Each member of a chain
can choose its own heights. Given one admitted tape and a list of successive cut lengths,
`compilePartition?` replays each prefix to obtain the intermediate Sail, host and clock
snapshot. It compiles the resulting shards with the same commitments and limits. The
accepted chain realizes the original PolyFun trace, including cuts at the initial and final
states and empty shards. [Partition compiler and theorem](../SP1Clean/Export/BoundaryPayloadPartition.lean)
[Formal ensemble](../SP1Clean/Export/NativeShardRealization.lean) · [Release statement](../SP1Clean/FormalModel/ShardRelease.lean) · [Chain proof](../SP1Clean/Export/BoundaryPayloadChainCompleteness.lean)

### Released multi-shard commitments

SP1 Core reads two digest banks and two flags from each 187-field shard record. Both
banks and flags start at zero. The verifier compares each incoming value with the
previous outgoing value and requires both terminal flags to be one. Once a bank's
flag is set, its local AIR transition preserves the digest through all later shards.
`checkProofValues` decodes the configured base or `mprotect` layout, checks these links,
and matches each execution selector and actual COMMIT or COMMIT_DEFERRED operand to
the corresponding native tape and immutable bank. A flag may rise without a syscall.
[Released digest loop](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/prover/src/verify.rs#L415) · [Wire layout](../SP1Clean/FormalModel/Contracts/CoreProofValues.lean) · [Opening checker](../SP1Clean/FormalModel/Contracts/StockCommitmentChain.lean)

For every partition of a nonempty admitted tape, the native compiler constructs shards
whose commitment records pass this checker at the named-record level. The construction
publishes both authenticated banks in the first executing shard. The checker also admits
independent publication schedules on externally supplied records. Leading and trailing
empty shards carry their incoming banks. A chain consisting entirely of empty shards cannot
raise either flag. [Partition and commitment theorem](../SP1Clean/Export/ShardCommitmentChain.lean)

The same records can open the native PC, clock and cumulative exit code at every cut.
On a bounded boot-to-HALT run, the coordinate checker starts at the image entry and clock
one. Exactly one executing shard carries the first marker. A trailing empty shard carries
the final HALT PC and guest exit code. Lean proves that the default exit policy accepts
exactly code zero and that experimental mode permits the actual nonzero code. On submitted
187-field records, `checkCoreOpenings` checks both native endpoints, the Core execution gates
and the commitment chain on one decoding. The caller supplies native local statements and
event tapes. The public field layout is selected by the verifier.
[Native openings and partition theorem](../SP1Clean/Export/ShardExecutionChain.lean) ·
[Coordinate checker](../SP1Clean/FormalModel/Contracts/StockExecutionChain.lean)

`checkSubmittedCore` accepts the actual native witness arrays and reuses their checked event
tapes to open the four ordered global memory and page streams. Each record carries the last
address or page index forward and publishes its exact active row counts. Empty records,
packed records and records after HALT use the same check. One nonce is shared throughout,
and every record must open the supplied verifier configuration. Every word touched by
the CPU, explicitly loaded in the image, or occupied by hint data must have exactly one
finalizer. This includes untouched, zero-filled ELF words. Initializers cover touched
registers and required words outside the loaded image. At overlapping hint destinations
the production prover uses the last occupied chunk. An aligned hint's padding write
can change a word without adding its address to the inventory. Finalizers carry the
last posted value and released clock, or the loaded word and clock zero if untouched.
Every final value is also checked against the outgoing Sail snapshot.
[Released global controller](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/prover/src/worker/controller/global.rs) · [Inventory theorems](../SP1Clean/FormalModel/Contracts/StockMemoryInventory.lean)

`checkBootCore` additionally opens the source against the loaded image and the caller's
hint and reply queues. Acceptance yields a PolyFun trace on the submitted event tapes
ending in HALT with the claimed exit operand. For every bounded admitted boot execution,
the compiler supplies passing native witnesses at arbitrary cuts. The supervisor memory compiler derives the initializers and finalizers from those cuts, including
register refreshes between execution shards. It can pack both tables into the terminal CPU
record or construct deferred records with SP1's `ExecutionRecord::split`. Each deferred
batch takes up to twice the memory split option, filling initializer slots first. Lean proves that
every nonempty admitted tape within the preset compiles, its native witnesses check, and
concatenating each lane recovers the complete ordered inventory. From ELF boot, each
finalizer opens the outgoing Sail word at its register or aligned RAM address. The proof
follows CPU accesses and padded HINT_READ writes in retirement order, carries values across
the 32-register refresh at each execution cut, and reads untouched words from the boot image.
[Final memory theorem](../SP1Clean/Export/ShardMemoryValues.lean) · [Supervisor memory allocation](../SP1Clean/Export/ShardMemoryAllocation.lean) · [Submitted witness and boot theorems](../SP1Clean/Export/ShardGlobalMemory.lean)

The distributed prover's global worker uses a second placement. It walks the ordered
addresses and emits both buffers as soon as either reaches the memory threshold.
Matching this placement remains open. [Record splitter](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/executor/src/record.rs#L441) · [Distributed global worker](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/prover/src/worker/controller/global.rs#L170-L187)
[Global cursor and count theorems](../SP1Clean/FormalModel/Contracts/StockMemoryLedger.lean)

`compileElfCore?` runs the ELF with a private hint suffix. Given CPU cuts, memory placement and a
nonce, it constructs the final snapshot, the native shards, their global rows and all 187 public
fields per record. It publishes both banks on the first shard containing a declaration or HALT.
The base layout has 160 named fields and the protected layout has 176. Encoding zeroes the
remaining slots. Lean proves that decoding recovers every named value and that the generated
records open each shard's Global contribution in order. The four named `empty` fields must
be zero. The verifier ignores the suffix beyond the named fields. The timestamp checker enforces the
two equality gadgets and the active shard's final inverse. Lean proves that records produced
from an accepted native chain satisfy these timestamp equations. Equal timestamp halves permit any
value of their difference inverse in submitted records.

For an admitted boot run within the preset, Lean constructs the native and memory witnesses at
every requested cut. Constructing the records and opening their individual contributions
does not imply that the Global sum closes. The remaining obligations include valid physical batches,
representable Global contributions whose sum closes at the key's curve offset, and agreement
with the SDK's output and status policy.
[ELF record constructor and theorems](../SP1Clean/Export/ShardCoreRecords.lean) · [Wire round trips](../SP1Clean/FormalModel/Contracts/CoreProofValues.lean) · [Released timestamp AIR](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/executor/src/record.rs#L1046-L1088)

`checkKeyedBootCore` takes SP1's machine verifying key. It checks the entry PC and
untrusted-program configuration, starts the curve sum at the key's initial digest, and
adds each decoded shard's published point. The check rejects exceptional additions,
requires fewer than 2²⁴ records, and compares the final point to SP1's digest offset.
For on-curve inputs, the proof identifies this computation with addition in Mathlib's
elliptic-curve group over the degree-seven KoalaBear extension. The packed, split and
ELF fixtures take their coordinates from the released Global chip after trace generation.
[Keyed boot theorem](../SP1Clean/Export/KeyedBootCore.lean) · [Group interpretation](../SP1Clean/FormalModel/Contracts/StockGlobalSum.lean) · [Released verifier](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/prover/src/verify.rs)

`checkProgramBootCore` recomputes the key's initial digest from the loaded words of the
same image used at boot, including allocated zero words. When the key enables untrusted
programs, setup also includes the supplied page permissions. For each message it uses
ArkLib's Poseidon2 rounds and selects the first of the 256 offsets with a curve point
of the released sign. Lean proves that the square-root search finds every admissible
root and that the resulting sum is independent of map order. Acceptance gives a
boot-to-HALT trace and a successful shard scan starting at this computed point.
[Loaded word map](../SP1Clean/Semantics/Execution/LoadedWords.lean) · [Setup theorems](../SP1Clean/FormalModel/Contracts/StockProgramSetup.lean) · [Released program setup](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/executor/src/program.rs)

The ELF entry point accepts the file bytes. It reads little-endian RISC-V ELF32 and ELF64
executables, preserves allocated zero words and builds the instruction ROM from contiguous
trusted executable segments. File-backed partial chunks are zero-padded. Executable BSS
allocates memory without adding instructions. Consecutive loads may share a page, with
the later flags taking precedence. The loader reads the SP1 untrusted-program note and
the supervisor boot checker requires it to be absent. It checks the native address domain
and decodes every instruction in the resulting ROM.
[ELF loader and byte provenance](../SP1Clean/Semantics/Execution/Elf.lean) · [Released loader](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/executor/src/disassembler/elf.rs)

For an ELF statement within the compiler preset, some native witness checks exactly when
private hints realize the requested bounded execution, HALT status, output bytes and
commitment declarations. On the same claim, the [public ArkLib table relation](machine-tables.md#which-implication-to-inspect)
uses polynomial constraints and exact weighted channel balance. Its witnesses are
field vectors. A single-matrix reduction requires an additional arithmetic encoding.

`checkElfBootCore` checks a stock record chain with the initial key digest and boot
source recomputed from that file. At each cut between execution shards the tracer refreshes
all 32 register timestamps, including registers that the guest has never touched.
Deferred records after HALT do not create such a cut. `checkElfPublicCore` also checks
the actual bytes written by the guest against the SDK digest and exit status on the last
record in that chain. It takes the machine key, submitted native witnesses and records.
[Public-output theorem](../SP1Clean/Export/ElfPublicOutput.lean)

[`checkElfBootCore_authenticatedLedger`](../SP1Clean/Export/ElfBootCore.lean)
recovers the ordered records from the submitted arrays. For either layout and exit
policy, [three scans](../SP1Clean/FormalModel/Contracts/StockLedger.lean) establish
the initial and terminal conditions and a unique first execution marker. The key’s
three PC limbs and configuration satisfy their range and selector checks. Every
record matches the configuration and the selected layout. No claim about the
preprocessed commitment follows. Each adjacent pair agrees on the PC,
timestamp, exit value, two digest banks, two commitment flags, four global cursors
and proof nonce. Repeated records retain their positions. The bounds on physical
keys rule out a nonzero terminal address encoding as zero. This is a consequence of
the Core record checker. The [ledger predicate](../SP1Clean/FormalModel/Contracts/PublicValues.lean)
alone says nothing about proof verification, deferred proofs or global-sum closure.

For each supervisor shard, the authenticated retirement tape fixes the local pairs at
addresses accessed by the CPU or the 32-register refresh at an execution cut. Each
pair retains the pull with the smallest clock and the post with the largest clock,
taking the first occurrence on ties. HINT_READ resets the carried clock to zero
without emitting a local pair. Each local pair contributes two Global interactions. Each global initializer or
finalizer contributes one. The eight supported host codes have a zero syscall-send byte.
Lean checks the resulting count as a natural number and the digest as an offset curve
point plus all receive points minus all send points. The field constructor reproduces
the count and digest of each record that opens to these interactions.
[Contribution and publication theorems](../SP1Clean/FormalModel/Contracts/StockGlobalInteraction.lean) · [Native shard projection](../SP1Clean/Export/ShardGlobalInteractions.lean)

For a successfully derived ELF key and records built by the ELF constructor,
`StockGlobalSum.check` succeeds exactly when the lifted
receive sum equals the sum of loaded-image and sent messages, the chain has fewer than
2²⁴ records, and the ordered curve additions are defined. Pairing the original messages
with multiplicity suffices for the sum equality.
[Chain reduction](../SP1Clean/FormalModel/Contracts/StockProgramSetup.lean) · [ELF specialization](../SP1Clean/Export/ShardCoreRecords.lean)

For every admitted ELF run that produces Core records, program setup and the
physical initializer rows open each required address exactly once. The ELF bytes used
in setup agree with the execution's boot memory at every address, including executable
padding and BSS. Addresses with the same opening and closing word and timestamp
cancel from the comparison. The remaining messages come from the actual shard-local
endpoints and changed boundary records. The
[retirement proof](../SP1Clean/Export/ShardMemoryHandoffs.lean) relates both
workers’ event streams, clock histories and address coverage, including empty shards. A register refresh at the end of one active shard coincides with the
Global worker’s refresh before the next one.

[First-use initialization](../SP1Clean/Export/ShardMemoryInitialization.lean)
suffices to track each word through compression and pair these messages. If a CPU
access comes first, the credited value must be the boot word. If a hint comes first,
its entire post must equal the credited event. No later hint may reset the address.
The stronger
[freshness test](../SP1Clean/Export/ShardMemoryFreshness.lean) rejects every
HINT_READ destination that was loaded, initialized or touched before the call,
including the padded part of a hint. It derives the initial values and timestamp
handoffs for arbitrary cuts and memory placements. Without HINT_READ, this test
holds automatically. In either case the Global sum check on constructed records
still requires the record bound and a defined ordered curve scan.

The native domain admits a counterexample even with a single shard.
[`BootElf.loaded-hint`](../SP1CleanTest/Alignment/Core/BootElf.lean) directs HINT_READ
to the loaded word at `0x78030000`. Setup supplies 42 at timestamp zero. The hint
changes it to 1, also at timestamp zero, without a local memory edge. The first CPU
load requests that 1. Native execution and Core construction succeed, but the
messages fail to pair and the ordered curve sum misses its required offset.
Writing 42 back to the same word instead passes the first-use check even though
the address is already loaded. This distinction keeps the freshness test out of
the native execution contract.
The [released guest allocator](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/zkvm/entrypoint/src/lib.rs#L99-L132)
uses fresh storage for hints. This example limits the implication from arbitrary
native runs to Core records. It makes no claim about accepting a cryptographic proof.
[ELF memory agreement](../SP1Clean/Semantics/Execution/ElfMemory.lean) · [Global memory endpoints](../SP1Clean/Export/ShardMemoryOrigins.lean)

The supervisor key constructor reads the entry PC, loaded memory and optional trap symbol
from the ELF. With `mprotect`, a supervisor ELF declaring `__SUCCINCT_TRAP_CONTEXT`
produces a key with an active handler, while the released public-values AIR requires
that handler to be disabled in supervisor mode. The record checker enforces the disabled-handler condition. The base layout has no handler fields.
[Released trap constraints](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/executor/src/record.rs#L1541)

Stock setup commits to Byte, Program and Range, in that order. Program rounds
to the next 32-row block and repeats the first instruction for padding. The constructor packs
the columns at height 2²¹ and applies CompPoly’s proven KoalaBear transform on the 2²³-point
domain. ArkLib’s Poseidon2 rounds hash bit-reversed rows and compress their Merkle tree.
For the full tree, Lean’s compiler uses a [specialized permutation](../SP1Clean/Math/StockPoseidon2.lean).
The `[csimp]` theorem `Compiled.permute_eq_run` proves equality on every input, including
the scalar correction in each partial round. The logical definition still uses ArkLib’s rounds.
VCVio’s authentication-path theorem recovers the same root, including on multi-column inputs.
The final two compressions bind the encoded dimensions and the jagged table shapes.
`checkElfMachineCore_sound` relates that key to the same boot-to-HALT execution, public output
and per-shard contributions. User-mode page transitions, precompile traffic and cryptographic
authentication of the submitted shard records remain open.
[Supervisor key](../SP1Clean/Export/ElfMachineKey.lean) · [Preprocessing](../SP1Clean/FormalModel/Contracts/StockPreprocessing.lean) · [BaseFold and Merkle opening](../SP1Clean/Math/StockBasefold.lean)

[ELF boot theorems](../SP1Clean/Export/ElfBoot.lean) · [ArkLib matrix relation](../backends/arklib/BootR1CS.lean)

## Boot-to-halt execution with private hints

A public claim fixes the complete program image, public hint prefix, external hook replies,
resource limits, expected exit code, public-values bytes and both commitment banks. A private
hint suffix completes the initial queue. The runner boots at the image entry, fetches each
instruction and obtains syscall labels from the host. Fuel counts actual events and includes
HALT. The final observations compare the exact bytes written to descriptor 13, both final
banks, and whether each kind of commitment declaration occurred. This language models the
native host observations. The SDK's byte-to-digest hash check has its own contract.
[Boot claim](../SP1Clean/FormalModel/BootClaim.lean) · [Bounded runner](../SP1Clean/Semantics/Execution/RunToHalt.lean) · [SDK output contract](../SP1Clean/FormalModel/Contracts/StockPublicOutput.lean)

Within the installed shard preset, the public claim has an execution exactly when some native
witness passes the row checker. Every accepted raw witness implies the claimed execution even
outside the constructor's preset. The honest compiler takes the claim and private hints alone.
The labeled witness contains the event tape, full final snapshot and physical rows. The assembly still
uses hints, final memory and final registers in fixed providers, and the unpadded physical heights vary by execution. The branching guest checks both
State ledgers at the same 256-slot capacity. The regression changes a signed weight and the
BEQ selector in a physical instruction row. Both arithmetic checks detect the corresponding forgery.
The raw boot theorem quantifies over ordinary arrays of field elements. It reconstructs
the matching native witness from their widths, fixed columns, component lookups and signed
channels. The verifier reads commitment declaration presence from the active ECALL rows in those arrays. For a single
active BEQ, the exported circuit exposes the two State endpoints and keeps the instruction
row private. Two distinct nonzero hints open the same public transition.
[Compiler and exactness theorem](../SP1Clean/Export/BootExecution.lean) · [Branching guest](../SP1CleanTest/Alignment/Core/BootExecution.lean)

### What the public ELF claim fixes

The [capacity proof](../SP1Clean/Export/BootSlotCapacity.lean) assigns a bound to each of
the 130 physical positions. `compiled_slots_fit` covers the full installed preset.
It uses the generator for each family, including the separate padding of the WRITE
streams and the complete source and target providers. The [geometry proof](../SP1Clean/Export/BootGeometry.lean)
fixes every row width and offset at a given event limit and capacity vector.
`SlotWitness.cells` therefore has a length computed before reading hints or an endpoint.

Private prefix flags select the occupied rows. Each occupied site counts toward
the field bound, even at zero weight. Vacant slots contribute nothing. The per-table
maxima need never occur together, so summing them would overcharge a valid run.
Some bounds reach 2³⁰ rows. The release policy proves coverage but is too large
to materialize for a small guest.

The [public ArkLib relation](../backends/arklib/BootTables/Public.lean) uses that policy in
`Public.elf_executes_iff`. For each suffix, a bounded execution exists exactly when
there is a satisfying assignment extracting that suffix. A malformed file has no
assignment. On smaller layouts, `Public.check_iff` applies under the same preset and
the [public safety conditions](../SP1Clean/Export/BootEditWitness.lean).
These bound queue and stream space, the three chargeable capacities at positions
87, 108 and 110, and the index width of each physical table. They suffice for
the verifier checks. Completeness at a smaller budget still requires room for
the actual trace. The [projection](../SP1Clean/Export/BootSlotProjection.lean)
keeps every original row and height. It discards the header and prefix masks only
after their checks have been accounted for.

The [branching ELF regression](../SP1CleanTest/Alignment/Core/BootElf.lean) resolves
one supervisor file and compiles `[[0]]` and `[[1]]` at one smaller public layout.
Both executions publish byte 42. They take 17 and 18 events, use 8 and 16 ADDI rows
and change zero and one RAM word respectively. A 17-event limit or an eight-slot
ADDI budget admits only the shorter path. The test reopens both packed assignments
and checks the eight symbolic final-memory pulls against the physical producers.
Both branches share 4,896 physical row slots and eight edit slots. They occupy
two and five edit slots respectively, including the changed registers. Dropping
an occupied pull breaks balance. Duplicate edits, writes to x0, a malformed hint
marker and mutations to the final PC or clock fail on either branch. The checker
also rejects a changed value in an occupied register or RAM row with zero demand.

The [memory edit checks](../SP1Clean/Export/BootChangeCheck.lean) authenticate
a sparse patch with a sorted copy and weighted source reads.
[Edit gates](../backends/arklib/BootTables/EditGates.lean) and
[RAM gates](../backends/arklib/BootTables/RamGates.lean) use the same interval
openings. The [joint polynomial](../backends/arklib/CleanArkLib/SlotDemand.lean)
reads disjoint ranges for edits and table cells. The proof preserves the exact
signed message totals and the natural count separately.

The packed relation reads the header from its physical cells. `Slots.statement_of_satisfies`
recovers the LogUp statement at the occupied heights. Shard soundness then forces
the entire claimed header in `physical_header_iff`. This argument needs no assumption
that the compiler produced the cells. The proof compares the public
clock equations against the clock limbs used to reconstruct the private target.

At the [register bank](../backends/arklib/BootTables/Registers.lean), the packed
verifier replaces the fixed equations at position 96. It reads 32 words from
the same edits, with the public boot registers as fallback. Each register
index and eligibility tag follows from the physical row number. Every count
stays on that row for the original channel ledger. A zero count removes the
word from the balance sum, so the guest test also mutates a word on an
occupied row with count zero. The register check rejects it.

The [declaration check](../backends/arklib/BootTables/Declarations.lean) uses two
products over the public ECALL slots. Each vacancy and padding row contributes one.
An occupied real row contributes its low syscall limb minus the requested code.
The installed full-code guard bounds that limb and restricts the entire register
to the supported calls. A product vanishes exactly when that call occurs. This
also handles repeated declarations without reducing a count modulo the field.

At [position 97](../backends/arklib/BootTables/Ram.lean) a second check on those
same edits authenticates the final RAM bank. [Each interval](../SP1Clean/Export/BootRamEdges.lean)
adds its byte at its lower address and subtracts it at its exclusive upper address.
A prefix sum of these endpoint weights recovers the byte at each address.
[Eight byte differences per edit](../SP1Clean/Export/BootRamTarget.lean) therefore
suffice to compare the original image with the proposed bank. Exact signed balance
alone would allow extra splits of a constant run. The [shape proof](../SP1Clean/Export/BootRamPartition.lean)
requires a complete ordered partition with unequal neighboring values and exact
padding. [Physical wiring](../SP1Clean/Export/BootRamCells.lean) then checks all
eleven cells of each occupied row, preserving its count for the original ledger.
The auxiliary endpoint balance is separate from the native occurrence bound.

The [host opening](../SP1Clean/Export/BootAdvice.lean) has a public size even
when the private suffix includes unread hints. Each of the two queues has
`min (liveHints + liveHintBytes) boundaryBytes` positions in the release layout.
A [start marker](../ToClean/Gadgets/ByteChunks.lean)
distinguishes an empty string from a string containing a zero byte. Each of
stdout and stderr fits in `min outputBytes boundaryBytes` positions.
`compiled_advice_fits` derives
these bounds from the actual incoming and outgoing execution resources.
The small two-branch layout uses two positions per queue and one per stream.

[`Gates.exists_iff`](../backends/arklib/CleanArkLib/Gates.lean) handles local
Clean assertions without lookups or interactions. It evaluates all arithmetic
constraints over the input cells followed by exactly the declared number of
auxiliary fields. Soundness allows an arbitrary suffix. For completeness,
Clean’s own witness generator supplies one. [`controls_iff`](../backends/arklib/BootTables/Controls.lean)
applies this result to the advice and each zero-register check.

The initial queue has two different orders. A guest consumes the first hint
first. Physical node one represents the **last** hint. For lengths `[2, 3]`,
the [marker positions](../ToClean/Gadgets/ChunkCuts.lean) are `[0, 3, 7]`,
including the final boundary. [Position 86](../SP1Clean/Export/BootHintCells.lean)
orders its length rows as `[3, 2]`. A reverse scan checks two nonwrapping
address additions per row. Exact signed balance at each marker binds all the
lengths to the incoming queue, even when a hint is empty or never read.
[Position 123](../SP1Clean/Export/BootHintSuffix.lean) reuses these same rows
to accumulate the unpadded byte totals `[0, 3, 5]` from the empty root in
increasing pointer order. Its physical capacity can differ from that at 86.

[Position 87](../SP1Clean/Export/BootWordCells.lean) reads the very same
tape. A [shared scan](../ToClean/Air/ChunkRows.lean) starts a word
at each marker and after every eighth byte. That last rule supplies a final
padding word even for an aligned hint. The next eight bytes are gated by the
intervening data bits, so a word never borrows bytes from the following hint.
A reverse count of markers supplies the pointer. The seven-field channel
carries pointer, word index, four value limbs and the final flag.
[Two range checks and strict order](../backends/arklib/BootTables/HintWords.lean)
rule out field aliases and permutations. [Executable cases](../SP1CleanTest/Alignment/Core/BootHintWords.lean)
demonstrate why balance alone misses both faults. In the release preset at
most `2^26` word slots are needed. The public count check includes all tape
and destination slots, even the unused ones.

[Position 108](../backends/arklib/BootTables/Snapshot.lean) uses that scan
in tape order for the outgoing queue. A backward count of bytes stops at
each marker. Adding eight times the local word index gives the unpadded
length of its buffer. The [ranked channel](../SP1Clean/Export/BootSnapshotBank.lean)
checks both end flags, the index, that length and all four value limbs.
The two cursor ordinals come from the physical row number. [The cell proof](../SP1Clean/Export/BootSnapshotCells.lean)
fixes the zero shape on power-of-two padding and leaves the original links
and multiplicity on each occupied row for the native constraints and ledger.

[WRITE metadata at 105](../SP1Clean/Export/BootStreamCells.lean) starts with
three length records for stdout, stderr and public output. The consumed
prefix of the public reply list determines the remaining entries, including
lengths of empty returned buffers. A final overflow test rules out a table
too short for the complete prefix. [WRITE blocks at 110](../SP1Clean/Export/BootBlockRows.lean)
use three ranges for stdout, stderr, and the public output followed by hook
buffers. Each range checks its first omitted block. [One channel](../ToClean/Air/PackedRows.lean)
indexes active blocks by the sum of preceding gates and compares them with
the occupied prefix of the destination. This preserves order across gaps
and charges every candidate, including disabled rows. With capacity `m` the
extra channel has at most `4m` sites, strictly below the characteristic.

[`Packed.providers_iff`](../backends/arklib/BootTables/Packed.lean) allows
the verifier to check public representability before reading a witness and
then use the queue and WRITE substitutions throughout the release preset.
Oversized custom layouts can still use the original providers. The claim
covers all submitted assignments, including malformed edits and masks.

### Terminal values at public capacities

[`Packed.terminals_iff`](../backends/arklib/BootTables/Packed.lean) proves
that adding the [terminal checks](../backends/arklib/BootTables/Terminals.lean)
preserves acceptance for **each assignment** in the release preset. It needs
no premise that the compiler made the assignment. The stronger
`withTerminals_iff` identifies the exact values of the three terminals.

| Physical position | Inputs to the check | What the check fixes |
|---|---|---|
| [109](../SP1Clean/Export/BootQueueSeal.lean) | Public hint prefix, both byte tapes, allocation allowance | Incoming and outgoing queue heads, padded word count and historical allocation ceiling |
| [112](../SP1Clean/Export/BootWriteCursor.lean) | Four clock limbs, two output masks, public output and reply cursor | The final WRITE clock and all four stream counters |
| [129](../SP1Clean/Export/BootPayload.lean) | Public RAM, the RAM provider’s old and new bytes, queue and output masks, public hook records | The complete byte charges at both boundaries |

The [host calculation](../SP1Clean/Export/BootHostCharges.lean) counts seven
extra bytes for every queue marker. Its slot has already paid for one byte
of the eight-byte length. Consuming a hook reply retains the request and
removes the returned hints from the reply charge. The prefix mask selects
that cost from the public list. Bounds on marker counts and stream lengths
keep every intermediate field sum below the characteristic.

For [RAM](../SP1Clean/Export/BootRamCharge.lean), one word can add eight
live bytes. A field sum over all edited bytes could wrap. Instead each
byte position has a separate column whose sum fits the field. A zero test
counts the nonzero bytes, gated by the RAM tag. Register and unused slots
contribute zero. [Three-limb additions](../SP1Clean/Export/BootTotals.lean)
check that final support plus debits equals initial support plus credits.
[Distinct edits](../SP1Clean/Export/BootRamSupport.lean) give exactly this
identity for the patched memory. The [tests](../SP1CleanTest/Alignment/Core/BootTerminals.lean)
include a forged sum differing from the true one by a field modulus.

The [queue](../SP1Clean/Export/BootQueueTerminal.lean),
[WRITE](../SP1Clean/Export/BootWriteTerminal.lean) and
[payload](../SP1Clean/Export/BootPayloadTerminal.lean) proofs recover the
native equations and channel sites by specializing the terminal expressions.
[Boot retirement](../SP1Clean/Export/BootRetirement.lean) separately forces
the clock to advance on an accepting submission and reduces the static Sail
checks to bounds and a condition on the saved PC.

### How the public installation is checked

[The row template](../backends/arklib/BootTables/RowInstallation.lean) uses the
public image with an empty private suffix as its reference. This reference need
never halt. Of the 130 rows in the registry, 117 have identical components.
Two readers and eight providers retain all arithmetic occurrences even when
their typed channel contracts change. The three remaining rows use the terminal
inputs above. Every fixed column outside the eight replacements is preserved,
including those of the terminals.

[`Parameters.install?`](../backends/arklib/BootTables/Parameters.lean)
exposes the row and verifier templates, channel registry, memory pulls and
shared parameter expressions at a public policy and ELF file. The expressions
read the same advice, header, queue counters and payload totals. The verifier
evaluates these coefficients before substituting the local row variables.
This keeps the parameters outside the zero extension of each physical row.
The [guard checks](../SP1Clean/Export/BootGuards.lean) force the correct clock,
header, saved PC and resource bounds. Each false commitment flag requires an
inverse of the corresponding ECALL product. A true flag forces a zero product.

[Installation.Aligned.holds_iff](../backends/arklib/CleanArkLib/Installation.lean)
preserves the local equations, ordered occurrences, occupied counts and exact
signed balances. [Public.holds_iff](../backends/arklib/BootTables/Public.lean) then
identifies the relation with its [decoded specification](../backends/arklib/BootTables/Packed.lean)
on each submission, including submissions the compiler could never produce.
The setup uses no submitted endpoint or native trace. It is a table relation
with internal field witnesses, local assertion contracts and separate natural
occurrence checks. A single matrix or a commitment protocol covering those
checks would require further work.

### Endpoint openings

The [Sail frame proof](../SP1Clean/FormalModel/BootFrame.lean) restores the unmodified
registers, cycle count and simulator output from the public boot state. The raw
[opening](../SP1Clean/FormalModel/BootTarget.lean) carries x1 through x31, PC,
nextPC, the retirement counter and a Boolean retirement flag. The packed assignment
uses [one edit list](../SP1Clean/FormalModel/BootEditFrame.lean) for the integer
registers and RAM. Only nextPC, the retirement counter and its flag remain as
separate register data. The [header proof](../SP1Clean/Export/BootHeader.lean)
derives the final PC from HALT and reads the clock from the physical header.
A bounded cursor in the public reply list determines both the hook requests and
the unconsumed replies. The remaining hint queue can include host-generated data. [One quadratic constraint per slot](../SP1Clean/Export/BootChangeZero.lean)
prevents a write to x0 while permitting RAM address zero. The compiler uses the
original interpreter snapshot to create the edits and discards that snapshot
before submission. The reconstructed endpoint agrees with the complete realized
state, including its host and clock.

### Separate native FIFO opening

The native `HintOpening` carries a single FIFO, its intermediate byte totals and three
fixed-capacity vectors of signed publications. They replace physical slots 86
(nodes), 87 (words) and 123 (suffix occupancies). At slot 96 the decoder restores
the register payloads from the endpoint and takes 32 signed counts. For slot 97
it accepts [interval publications](../SP1Clean/Export/BootRamLedger.lean) with
payloads, eligibility tags and weights. The other 125 native arrays retain their
registry order. The packed ArkLib relation above still uses all 130 arrays.

One Clean assertion checks the public FIFO prefix as well as every funded
payload on the three channels. Adjacent occupancy bits locate each public buffer from
the private queue head. Its byte mask distinguishes an empty buffer from a zero byte.
The scan binds its final total to the exact number of occupied bytes. The remaining
48-bit allowance decreases by one for every occupied node, including empty buffers.
Repeated reads and cancelling weights are accepted.
Reconstruction deposits those weights at their eligible native rows and restores each
original table height. The boot language is unchanged at the release limits. The
boot opening omits the retirement tape. It reads declaration presence from active ECALL
rows at table 58. An execution with those physical rows exists exactly when the checker
for the full labeled witness accepts some tape on the same rows. Clock determinacy fixes
the labels between those endpoints. The raw and padded submissions reconstruct final RAM
from the public boot image and distinct changed words. They recover the exit status, public
output and commitment banks from the claim. The two guest branches have 81 final byte-history
entries each and require zero and one changed RAM word respectively. The reconstructed
endpoint still determines the native providers used to check the other physical rows.
[Boot opening and language equivalence](../SP1Clean/Export/BootHintOpening.lean) · [Resource bounds and installed slot](../SP1Clean/Export/BootHintSource.lean)

## State and execution

[Core execution](../SP1Clean/Semantics/Execution/Execution.lean) relates complete Sail state, concrete
host state and clock. [ExecutionPath](../SP1Clean/Semantics/Execution/ExecutionPath.lean) composes those
steps; finite [snapshots](../SP1Clean/Semantics/Execution/ExecutionSnapshot.lean) describe their boundaries.
Memory snapshots are projections, not an alternative execution model. Complete comparison
includes register-map presence, sparse RAM, simulator runtime, nextPC/retirement bookkeeping,
host queues, outputs, commitment banks, requests/replies and optional exit.

Ordinary steps execute the official Sail interpreter. Host calls use one evolving concrete
host/clock at a committed ECALL word. Committed code is the one fetch source of both arms; ROM
preservation proves that the executed word is also in Sail memory.
ENTER, HALT, COMMIT, COMMIT_DEFERRED, HINT_LEN, HINT_READ, WRITE and VERIFY belong to the
semantic domain.

Semantic events, elapsed ticks and physical AIR rows are different quantities. Ordinary
instructions cost eight ticks and host scheduling uses the explicit 264-tick window.
Refreshes and padding are implementation rows, not extra semantic instructions. An empty
identity preserves incoming observations, including optional nextPC and the increment flag.
A stopped source permits only an identity.

## Platform policy

The supported native profile is RV64 integer/multiply-divide execution on SP1's configured
platform. Unsupported instructions, compressed ISA/alignment mode, floating point, other
privilege profiles, user/mprotect AIR and cryptographic precompiles are not silently covered.

- Source validation supplies initialized architectural state and the generated SP1 platform
  configuration. The Sail model disables unsupported devices through generation-time settings;
  MPRV, pointer masking, relevant extension state and PMP/platform hypotheses remain explicit.
- Compressed alignment mode is excluded by `misa.C = 0`, not just by refusing compressed words.
- Committed code is readable from official Sail memory at each executed PC. A final PC need not
  be fetchable unless another step executes.
- Ordinary writes cannot touch protected code bytes, including same-value writes. Permission
  uses the decoded SB/SH/SW/SD byte span, not the enclosing eight-byte memory cell.
- Sail can normally retire misaligned accesses on this platform. Any narrower native AIR
  alignment restriction must appear in the semantic profile or be proved by its adapter;
  retirement alone is insufficient.
- Register x0, aliases, partial-cell writes and absent sparse keys retain their semantic meaning.
  Presence of a zero-valued register can matter at a complete boundary.

These are model choices and explicit compatibility boundaries. They must not be confused with
temporary missing proofs or with exact equality to upstream SP1's AIR.

## Resources and host effects

The concrete domain uses data-only `ResourceLimits` and `nativeProfile` computed from the existing
execution path. Limits describe semantic work, intermediate occupancy, encoding ranges and
boundary sizes. AIR soundness must derive them, and completeness must prove the full physical
construction fits them. Independent per-table or per-channel `p - 1` ceilings do not establish
a bound on their combined expansion. A conservative estimate may justify numeric parameters;
it must not become a per-execution readiness condition in the public equivalence.

The native eight-handler verifier measures an independent event ceiling by summing the
multiplicities in the fixed Program ROM at slot 6. Every active ordinary, HALT and ECALL row
consumes a fetch. On an accepting trace the complete Program ledger has fewer occurrences
than the field characteristic, so its weighted sum recovers a natural count. The appended scalar table checks the advertised natural
ceiling, including zero and ceilings above the field. Its row increases the height vector by
one final entry of height one. [Physical fetch count](../SP1Clean/Soundness/LocalCoreProgramCount.lean) · [Counter compiler](../SP1Clean/Export/ProgramCounterCompilation.lean)

Host effects include padding writes, peak queue/output/request resources, ordered byte streams
and fresh allocation history. Popping a hint does not authorize reusing its node.
WRITE must distinguish exact 64-bit descriptor branches from low32 branches and authenticate
x12, buffer reads, output, hints and hook replies. In both SP1 v6.9.0 and v6.10.0, VERIFY
ignores its pointers and preserves memory and host state. The return-register write, PC advance
and clock advance still occur. The earlier native verification-request model diverged from
v6.9.0 already. See the v6.9.0 [minimal dispatcher](https://github.com/succinctlabs/sp1/blob/v6.9.0/crates/core/executor/src/minimal/ecall.rs#L186)
and [replay dispatcher](https://github.com/succinctlabs/sp1/blob/v6.9.0/crates/core/executor/src/vm/syscall.rs#L404-L410).

The proof statement includes one immutable public-output digest, one deferred-proof digest and
their rolling flags. Every actual COMMIT or COMMIT_DEFERRED declaration must match its selected
word and a set flag. Public-output words are u32s. A deferred operand must be below the field
modulus. This matches the released syscall AIR. The minimal executor ignores the deferred
declaration, while constrained replay records the low 32 bits and sets the deferred flag.
A successful replay can therefore contain a declaration that fails the AIR's range check.
See the pinned [replay handler](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/executor/src/vm/syscall/deferred.rs)
and [AIR check](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/core/machine/src/syscall/instructions/air.rs#L215-L222).

The operational host still records mutable banks: conflicting writes can execute, but cannot
satisfy one proof statement. Repeating an identical declaration is allowed. Partial and empty
segments need not cover every slot, and a set flag does not prove that any call occurred.
Consequently an incomplete mutable bank is not automatically equal to the full immutable digest.
Adjacent segments use the same statement; cutting a segment preserves declaration agreement.

## What is currently proved

| Surface | Result and limit |
|---|---|
| 25 instruction chips | Native soundness/completeness and Sail bridges; exported rows have separate released-Rust comparison tests |
| Execution model | Complete steps/paths, finite boundaries, split/join, semantic boot/HALT, independent ROM/frame/fetch preservation and PolyFun connections |
| 130-table native shard | Raw acceptance implies the release execution. Within the installed preset, every exact release tape constructs a witness with all 70 channels balanced and within field capacity. [Equivalence](../SP1Clean/Export/NativeShardRealization.lean) |
| 118-table observation construction | For a release execution within the fixed-provider preset, the compiler builds one witness at the canonical public header. All 118 tables satisfy their row constraints. The complete Byte ledger balances and the commitment-declaration ledger pays the actual declaration sites. Raw acceptance additionally requires field-count bounds and balance on every registered channel. [Native shard compiler](../SP1Clean/Export/NativeShardCompilation.lean) |
| 100-table installed host assembly | Raw acceptance derives a valid source, the public clock, PC and execution flag, and a PolyFun trace covering all 25 ordinary families and the seven installed syscalls. Both digests, both flags and each actual declaration agree with the verifier-owned commitment statement. [Trace theorem](../SP1Clean/Soundness/Shard/Trace.lean) |
| 100-table outgoing host and clock | The seven-handler verifier decodes the ordered target hint suffix in the immutable incoming queue and checks the preserved host fields. The recovered trace reaches the supplied host and clock within the elapsed-tick budget. Every prefix respects the incoming limits on hint count, hint bytes, requests and output bytes. A single fixed terminal row binds the public queue head and allocation frontier to a private 48-bit timestamp. The witness generator recovers that timestamp from the physical HINT_LEN and HINT_READ responses, with zero for an untouched queue. [Installed assembly](../SP1Clean/Export/InstalledAssembly.lean) |
| Complete Memory boundary | Installed target values and untouched-location coverage imply the finite comparison, and the accepted execution ends with exactly the supplied integer registers and RAM; the complete Memory ensemble retains its separate public verifier |
| Sail boundary | For arbitrary accepted seven-handler segments, the actual CPU order and physical receipt/terminal ledgers determine the last ordinary successor and the retirement count. The resulting nextPC, counter, increment flag, interrupt refresh and written event index identify the literal complete target. Adjacent accepted segments compose across extensionally equal boundaries. [Seven-handler soundness theorem](../SP1Clean/Export/InstalledAssembly.lean) |
| Constructive observation history | Routing supplies a chronological raw receipt for each ordinary instruction. The history constructs its counter update and ordered links, including raw clock carries. Guarded consumer rows retain zero-weight padding. A nine-instruction witness occupies sixteen observation rows and one terminal. [History construction](../SP1Clean/Proofs/Completeness/OrdinaryObservationHistory.lean) |
| Constructive observation endpoint | Every admissible mixed tape yields the demand-padded consumer, one selected terminal row and two empty terminal tables. Their signed ledgers balance against the actual routed receipts and the verifier’s source and target. The construction covers empty tapes, host suffixes, all 25 ordinary families and 64-bit retirement wraparound. [Four-table witness](../SP1Clean/Proofs/Completeness/ExecutionObservationEndpoint.lean) |
| Concrete examples | Accepted ADD and compiler-derived BEQ assemblies; LoadByte fixed-table replacement with occurrence-preserving transport |
| Composed execution | In the 130-table assembly, every partition of a single admitted release tape within the preset compiles to accepted shards. Each cut inherits its source validity and its two resource bounds from the original execution. Raw-accepted shards with agreeing realized boundaries yield one trace with one commitment statement. A chain from boot to a stopped host identifies the exit operand on its final HALT. [Constructive chain](../SP1Clean/Export/BoundaryPayloadChainCompleteness.lean) · [Raw chain soundness](../SP1Clean/Export/BoundaryPayloadChain.lean) |
| Released SP1 agreement | Direct Rust comparisons of exported native components; public-addressing and complete active-host assembly gaps remain explicit |

The observation constructor is noncomputable in Lean. It replays the semantic path and uses the
typed instruction-event compiler to construct the witness. Clean’s executable ensemble scheduler
has a separate witness-generation contract. The four observation components retain their
constraints, guarantees and exact channel ledgers when Clean installs the canonical data of a
larger inventory. For a demand-padded consumer of height h, its receipt ledger has h occurrences
and the complete observation-state ledger has 2h + 4, including both public endpoints and the
selected terminal. This fits the standard native limits. [Canonical data](../SP1Clean/Proofs/Completeness/ObservationData.lean) and [physical capacity](../SP1Clean/Proofs/Completeness/ObservationCapacity.lean).

The broader `AdmissibleExecution` admits `jal x1,0` and `jalr x1,x0,0` from a checked
one-word boot image at the last instruction slot, `2^48 − 4`. Each writes `2^48` to x1. The
pinned JAL and JALR AIRs constrain an enabled link to three 16-bit limbs, so these same
complete source, target and tape triples fall outside `ReleaseAdmissibleExecution`. Raw acceptance of the installed
seven-handler assembly proves this link bound at every ordinary cut. The physical instruction
family, Program row and configured Sail decode identify the jump and destination register at
the replayed source PC.
Writing x0 disables the addition, and an enabled write from `2^48 − 8` still fits. Host calls
and empty paths have no link writes. The existing branch check uses the selected destination.
[Replay condition](../SP1Clean/Semantics/Execution/ReleaseLinks.lean) · [Physical row proofs](../SP1Clean/Proofs/Chips/JumpLinkBound.lean) · [Boot regressions](../SP1CleanTest/Alignment/Core/JumpLinkBoundary.lean)

The Rust fixtures compare exported components and supervisor assemblies with the pinned SP1
release. The 118-table construction theorem is checked in Lean. An end-to-end comparison
of its exported layout and generated witnesses remains open. [Released inputs](../scripts/provenance.json)

The 118-table observation and declaration verifier recovers the complete supplied endpoints
and the public commitment and elapsed-time facts. Its statement is invariant under changing
the event ceiling alone. The 119-table verifier also bounds the length of that same recovered
tape. A checked one-HINT_READ execution distinguishes ceilings one and zero. The append-only
output streams and hook journal respect their endpoint ceilings at every CPU cut. [Eight-handler execution](../SP1Clean/Export/NativeShardSoundness.lean) · [Counted soundness](../SP1Clean/Export/NativeEventSoundness.lean) · [HINT_READ regression](../SP1CleanTest/Alignment/Core/EventBudget.lean)

The 119-table verifier recovers cumulative WRITE read bytes from the actual x12 lengths.
Its physical assembly is identical at any read ceiling. A one-byte stdout WRITE has a release
execution at a ceiling of one and no release execution at zero. Its placement ledger bounds
the total below four field characteristics, so three 16-bit limbs suffice. The shared
cumulative-resource protocol proves that a balanced terminal accounts for the natural sum
at arbitrary public limits. A native extension attaches charges to the dispatcher at slot 106
and installs a shared addition table and a verifier-fixed terminal table. On the
event-counted base, acceptance recovers one complete execution satisfying both its
public event and read-byte ceilings. A funded witness for the 119-table base and an
admissible run at the same endpoints construct both new tables at heights equal to
the original dispatcher height and one.
The spatial compiler constructs a 123-table witness from the release execution at the
fixed-provider preset. Every row satisfies its constraints at the final committed data.
The physical dispatcher charges the execution's exact WRITE read-byte total. Its charge
and state ledgers balance and fit the field, including the padded dispatcher rows and
the terminal. The same witness funds the seven read protocols and the public event count. The six Byte
providers and seventeen Range providers are regenerated from the verifier and all 100
nonprovider tables on this witness. The complete Byte ledger balances at each message and has at most
1,500,951,746 occurrences, below the field characteristic of 2,130,706,433.
The count includes disabled occurrences in the verifier, clients and provider bank.
The Program ledger on the same funded witness has at most 541,065,217 occurrences.
Every active ordinary or ECALL pull agrees with the complete instruction payload in
the verifier-fixed ROM. Repeated PCs retain their multiplicities. The physical count
includes instruction padding and the optional checkpoint HALT pull of weight zero.
The sixteen public and deferred COMMIT lanes fund the immutable declaration ledger.
The public Exit ledger includes the header pull and every padded ECALL and checkpoint site.
The WRITE effect-header and aligned-word ledgers use exactly two occurrences per
padded call and padded word-read row, respectively. The same witness preserves
the ordered ledgers for eighteen further protocols, including the HINT and allocation
tables and the two independently padded mutable commitment banks. Allocating WRITEs
publish a queue ticket that its allocation header consumes with the same clock, route,
and arguments. Empty hook replies still open a ticket. The independently padded dispatch
and allocation tables have at most 131,072 ticket occurrences together. The fixed public
commitment and resource assertions are funded by the canonical header of this execution.
The stream assertion checks the ordered endpoint deltas on this witness. Its complete ledger
contains the two verifier occurrences. The local source assertion keeps all sixteen verifier
occurrences, and the Sail boundary assertion keeps all fourteen. Each ledger balances and
fits precisely when the public input satisfies its boundary contract.
[Boundary checks](../SP1Clean/Export/SpatialExecutionBoundaryChecks.lean)

The combined host verifier uses four signed occurrences to check that the incoming hint
count fits 48 bits and that an already-stopped source retains its exit status. The outgoing
Memory verifier has zero occurrences on its private assertion channel. Each changed
location emits a demand on the final-memory change channel. The ordered RAM and register
finalizers supply the matching messages on the same constructed witness.
[Closed boundary ledgers](../SP1Clean/Export/SpatialClosedBoundaryChecks.lean) · [Final-memory ledgers](../SP1Clean/Export/SpatialFinalMemoryLedgers.lean)

On the HostCall channel the ECALL table supplies the fields consumed by all eight
handler routes. Its exact occurrence count includes disabled ECALL rows, the padded
handler tables and the rebuilt WRITE packet at slot 100. Each of the eight supported
host codes sets the separate generic Syscall routing byte to zero. That ledger still
contains one occurrence per scheduled ECALL row, including padding.
On PublicValues, COMMIT reads its flag and four digest bytes. COMMIT_DEFERRED reads
its flag and one field element. The sixteen generated bank lanes publish those
exact payloads. The native tick ceiling bounds the complete ledger at 1,525,200
occurrences, including all seven sites per padded ECALL row and all five primary
or two deferred sites per padded bank row. On CPU State, the 25 ordinary tables, ECALL and clock normalization connect each
retirement to the next and telescope to the public endpoints. The full padded State
ledger has at most 12,582,916 occurrences. On writable-interval membership, the fixed image table serves
one request per physical permission guard row. Their combined padded count is at most
570,425,344. Each ordered Memory walk has four endpoint sites and two sites per padded
register or RAM row. The four fixed snapshot banks serve one request per register row
and eight per RAM row at both endpoints. The host RAM channel pairs both occurrences of
each padded HINT_READ transfer. The public WRITE terminal and its fixed row contribute
one occurrence each, including on an empty shard. The ordinary receipt and observation
state, the WRITE cursor and byte positions, the final register and RAM values, and
the final-change check balance on the same witness. Each grouped guest-word slice
pays its own dispatch interval. The mutable hint-state ledger also balances across HINT_READ, HINT_LEN and allocating
WRITEs. The original Memory ledger has at most 1,958,740,038 physical occurrences.
Together these proofs cover all 62 distinct registered channels.
[Registered channels](../SP1Clean/Export/SpatialChannelCount.lean) · [WRITE byte positions](../SP1Clean/Export/SpatialWritePositionFunding.lean)
[HostCall ledger](../SP1Clean/Export/SpatialHostCallFunding.lean) · [Syscall routing](../SP1Clean/Export/SpatialSyscallFunding.lean) · [PublicValues ledger](../SP1Clean/Export/SpatialPublicValuesFunding.lean) · [Constructed witness](../SP1Clean/Export/SpatialReadCompleteness.lean)

Every active quiet opening on an accepting spatial witness agrees with the verifier-fixed
source memory at every aligned address it covers. Its gap pull places each such address
strictly between its two advertised ranks. Both ranks match those of an active ordered
Memory boundary row on the same witness. The accepted CPU, HINT_READ and refresh rows
determine source-authenticated per-location histories. The ordered frontier excludes
all touched words inside the gap, so every nonzero publication from a quiet opening
answers its reads from one shared history at the requested clock.
[Quiet reads on the accepted witness](../SP1Clean/Export/SpatialGapExclusion.lean)

An accepting spatial witness projects back to the original 118 endpoint tables. Erasing the
last gap-count cell on each incoming register, RAM and terminal row preserves the original
constraints, public header and field occurrence bounds. The WRITE version ledger balances
when the projected endpoint is combined with the opening at slot 118. Every other original
channel retains its full signed ledger in order.
Every active WRITE buffer read is authenticated against the same memory history as
the CPU, for both touched and untouched words. The ordered host calls reconstruct the
complete target snapshot, including stdout, public values, hook effects and the hint
queue. The supplied public input agrees with the canonical execution header and both
immutable commitment banks. The event and read-byte counters bound this same tape.
[Authenticated reads](../SP1Clean/Export/SpatialReadAuthentication.lean) · [Spatial execution soundness](../SP1Clean/Export/SpatialExecutionFacts.lean)

The two-resource verifier also meters the guest writes made by HINT_READ. The
physical header counts words and the public bound charges eight bytes per word,
including the padding of the final partial word. Acceptance recovers one complete
execution satisfying all three public bounds for events, reads and writes.
Conversely, a release execution in the fixed-provider preset constructs a witness on
this same verifier. Its 121 event-counted tables retain the funded Byte providers.
One addition table serves both charge types, and one terminal table checks both limits.
All 123 tables satisfy their constraints and the compiler’s registered channels balance
and fit, including the complete charge and running-total ledgers.
[Two-resource soundness](../SP1Clean/Export/SpatialHostResourceSoundness.lean) · [Two-resource construction](../SP1Clean/Export/SpatialHostResourceCompleteness.lean) · [Padded write cutoffs](../SP1CleanTest/Alignment/Core/HintWriteBudget.lean)

The allocation-bounded verifier checks the outgoing queue's historical allocation frontier
against the incoming hint count plus the public allowance. Hint reads can pop a node
while its allocation still counts. The compiler satisfies this comparator on the same
funded witness. Both directions use the original seal at slot 109 and all 123 physical roles.
The read-budget, joint read/write-budget and allocation-bound verifiers each fund the
same registered channels on their own constructed witness.
[Allocation soundness](../SP1Clean/Export/SpatialAllocationSoundness.lean) · [Allocation witness](../SP1Clean/Export/SpatialAllocationCompleteness.lean)

The hint-occupancy verifier has 125 tables. Its two additional channels authenticate
the live-node count and total hint bytes of every reachable queue head. Each freshly
allocated node extends its parent's counts. The recovered CPU and host path satisfies
both ceilings at every semantic cut, including calls that return multiple buffers.
Conversely, every release execution within the preset produces a witness satisfying all 125
tables and 64 channels. For a path recovered from raw acceptance, the full release contract
reduces to its peak complete-boundary byte bound. [Raw-verifier theorem](../SP1Clean/Export/HintOccupancyCapstone.lean) · [Constructive raw acceptance](../SP1Clean/Export/NativeShardCompleteness.lean)

The complete boundary counts live RAM bytes, variable host data and Sail output.
Each retirement has an exact change computed from its original pulled and posted
RAM words and the successful host operation. HINT_READ charges all padded RAM words
together at the call boundary. A hook moves its request and returned buffers and
consumes one eight-byte list prefix. In the 130-table AIR, thirteen original RAM and
host publishers supply these changes. Five tables measure the unsigned amounts, group
them by retirement clock, check the signed update and bind the initial and final sizes.
The checked size at each cut equals the payload of the complete reached state. The argument
also covers cuts with no receipts and empty segments.
[Retirement accounting](../SP1Clean/Proofs/Completeness/BatchBoundaryPayload.lean) · [Physical cut identity](../SP1Clean/Export/BoundaryPayloadCuts.lean) · [Complete-boundary soundness](../SP1Clean/Export/BoundaryPayloadSoundness.lean)

The executable sparse traversal retains the whole guest and host state, queue store
and access frontier. It constructs all 31 original Memory publishers, including
the 25 ordinary instruction tables, ECALL, the two HINT_READ word roles, register
refresh and the ordered register and RAM finalizers. Lean identifies the emitted
arrays with the semantic compiler. A mixed regression decodes the padded write
and the final values of a touched and an untouched word.
[Finite compiler](../SP1Clean/Export/SparseMemoryBlock.lean) · [Regression](../SP1CleanTest/Alignment/Core/SparseMemoryBlock.lean)

[Read-budget regression](../SP1CleanTest/Alignment/Core/ReadBudget.lean) · [Physical width](../SP1Clean/Export/NativeReadCapacity.lean) · [Shared accounting](../SP1Clean/Proofs/Operations/CumulativeLedgers.lean) · [Event and read soundness](../SP1Clean/Export/NativeCumulativeSoundness.lean) · [Read-counter construction](../SP1Clean/Export/NativeCumulativeCompilation.lean) · [Common spatial verifier](../SP1Clean/Export/SpatialCumulativeResources.lean) · [Spatial witness construction](../SP1Clean/Export/SpatialReadCompleteness.lean) · [Projection to the original endpoint](../SP1Clean/Export/SpatialReadProjection.lean)

For a release execution in the fixed-provider preset, the mixed compiler constructs all
119 constrained tables at the canonical header. Its full Byte and event-counter ledgers
balance. The immutable declaration ledger also has a checked physical count and field fit. Copying
the original ROM rows through the observer and declaration builders proves that their field
weight equals the routed event count reduced modulo the characteristic. [Canonical mixed compiler](../SP1Clean/Export/NativeMixedEventCounter.lean)

The spatial compiler funds all registered channels on one witness, including on a
single-call WRITE that reads 128 MiB plus eight bytes
from almost-empty RAM. At the original compiler's generated heights, every public
header fails the occurrence check. The spatial compiler serves its 16,777,217 word
reads with one opening. All three RAM boundary tables have height zero on this run.
For any run in the fixed-provider preset, their combined Byte cost is at most
444,596,224 sites. The 25 ordinary instruction tables and the ECALL table together
use at most 528,482,304 Byte sites. The 23 lookup providers use at most 459,007.
On the generated 123-table witness the three RAM tables, WRITE cursor and octet
decoder together use at most 444,596,224 Byte sites. The cursor computes its next
word index from the authenticated address quotient with four local carry-test cells.
The octet decoder splits four authenticated limbs into bytes using local bit witnesses.
Both circuits consume zero Byte sites per aligned word. On the same witness the HINT_READ
handler and its continuing and final transfer tables use at most 51,904,512 sites.
Together these eight tables use at most 496,500,736 sites. The 25 ordinary tables and ECALL
at their installed positions have the same signed fetch ledgers as the instruction compiler.
The untouched-memory opening checks its four interval bounds and its successor rank locally.
It consumes zero shared Byte sites at any height. The combined 35-table Byte cost on this
witness is at most 1,024,983,040 sites. Regenerating the Byte providers preserves this
reservation. The remaining original clients use at most 71,938,999 sites. This includes
both register boundaries, the order terminals, HALT, clock refresh and ordinary observations.
The sixteen commitment lanes share the clock cost of genuine commitment calls and each
lane pays for its own padding. The last 25 tables and the public verifier together use
at most 403,570,700 sites. Adding the 459,007-site provider window bounds the full ledger.
[Checked example](../SP1CleanTest/Alignment/Core/SparseWriteCapacity.lean) · [Opening receipts](../SP1Clean/Proofs/Completeness/WriteQuietReceiptBalance.lean) · [RAM reservation](../SP1Clean/Export/OrderedRamCapacity.lean) · [Instruction reservation](../SP1Clean/Export/MixedInstructionCapacity.lean) · [Lookup providers](../SP1Clean/Proofs/Completeness/ByteProviderDemand.lean) · [Joint physical reservation](../SP1Clean/Export/SpatialReadCompilation.lean) · [Installed CPU ledgers](../SP1Clean/Export/SpatialInstructionCapacity.lean) · [Physical reader provenance](../SP1Clean/Export/SpatialByteReaders.lean) · [Provider funding](../SP1Clean/Export/SpatialByteFunding.lean) · [Whole-channel capacity](../SP1Clean/Export/SpatialWholeByteCapacity.lean)

## Separate long-term claims

The native proof establishes AIR-to-execution meaning. Rust differential comparison establishes
tested agreement for a declared profile; formal code-generation correctness is another theorem.

A future SP1 verifier program has three layers: executable Core verifier agreement, cryptographic
knowledge soundness yielding an AIR witness with an error bound, and AIR-to-Sail refinement.
Core, Compressed, Plonk and Groth16 are distinct targets. An unconditional deterministic
`verifyCore = true → execution` theorem is not the intended cryptographic claim.

## Supervisor Keccak

The extended sparse replay profile accepts the full `0x00010109` encoding in x5 and
zero in x11. It permutes the 25 little-endian words at x10 in place, preserves the host
state and retires in 264 clocks. The 200-byte buffer must be writable, eight-byte aligned,
at or above 65536, and end strictly below the 48-bit address limit.

For a checked image and starting state, sparse replay succeeds at a given full endpoint
exactly when the encoded supervisor machine has a PolyFun trace with those labels and that
endpoint. The trace may mix ordinary instructions, inline calls and Keccak calls.
[Mixed replay theorem](../SP1Clean/Proofs/Completeness/KeccakTape.lean)

The native supervisor controller reads all 25 words at the call clock and writes each at
the next clock. Round rows exchange a state keyed by both clock limbs, the pointer and
the round index. LogUp balance on a single call forces the Keccak-f result. The canonical
witness has 24 live rounds and eight padding rows in a 32-row physical table. It pays both
endpoint messages of the controller built from guest memory.
[Raw table equivalence](../SP1Clean/Native/Chips/Keccak/PhysicalRounds.lean) · [Controller witness](../SP1Clean/Native/Chips/Keccak/ControllerWitness.lean)

The chronological compiler emits the CPU row, controller and 24 rounds for each Keccak
call. Each lane read uses the preceding timestamp for that word. Its write becomes the
predecessor seen by subsequent calls and ordinary loads. Compilation succeeds at a given full
endpoint exactly when the supervisor machine has that execution. It emits one instruction row
per event. For bounded tapes from the initial access frontier, every Keccak occurrence satisfies the
CPU and controller prover contracts and has permission to write every byte. Its 24 rounds
balance the two controller messages, and an accepted 32-row physical permutation table
exists at those same endpoints. The compiler derives all predecessor timestamps from
the preceding events. The original eight-call
interpreter and the supervisor interpreter agree on every tape without a Keccak label.
[Chronological compiler](../SP1Clean/Proofs/Completeness/KeccakRows.lean) · [Per-occurrence contracts](../SP1Clean/Proofs/Completeness/KeccakCertified.lean) · [Replay agreement](../SP1Clean/Semantics/Execution/KeccakReplay.lean)

The protected controller appends exactly 200 gated requests to the stock interactions. Its
requests correspond byte for byte to the guest buffer, including interior ROM bytes.
[Physical write permissions](../SP1Clean/Native/Chips/Keccak/Permission.lean)

The installed 130-table execution theorem covers the eight inline calls.
Extending that theorem requires installing the supervisor code guard and both precompile
tables, authenticating the 25 read/write pairs against the same RAM history as ordinary loads,
and funding their permission and memory interactions at the installed table heights. The
ECALL replacement must preserve the three register readbacks used by the WRITE observer.
