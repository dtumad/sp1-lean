# Export and integration

Lean owns native circuits, their Specs and their correctness proofs. The target integration is:

```text
Lean semantics → proved Clean circuits/witnesses → Clean Rust export → Rust/SP1 comparison
```

Use Clean's existing AIR extraction IR, lowering, Rust emitter and Witgen IR. Keep only thin
SP1 field/trait/event/layout/channel adapters. Do not grow another emitter, wire format,
interpreter or scheduler.

## Current facilities

- Circuit witnesses use Clean IR and its built-in serializer. Large expressions share operands
  through Clean's `Witgen.M` authoring API.
- ToClean's finite checker authenticates fixed lookup inventories and
  connects executable checks to raw Clean assertions and channel balance, including the public
  verifier and occurrence capacity.
- The whole-ensemble fixture uses Clean's built-in Rust exporter and backend. Verifier-fixed
  columns replace its legacy lookup; fresh Rust witnesses are compared with Lean reference rows,
  and backend proofs exercise public binding, row constraints and rejected mutations.
- The production installed assembly supplies the verifier, physical tables and channel registry to
  Clean's exporter and scheduler. For every public header and height vector, `proverStatement_iff`
  proves that adding private witness-generation inputs preserves raw acceptance in both directions.
  The proof transports the same physical rows and canonical data. Finite fixtures supply their
  private inputs separately. [Production assembly](../SP1Clean/Export/InstalledAssembly.lean)
- The final physical table receives the outgoing hint cursor at a private timestamp. Its fixed
  ticket, checked count and two range-checked 24-bit limbs transfer the authenticated head and
  allocation frontier exactly once. Raw acceptance projects to the underlying host assembly at
  that timestamp, retaining the public heights of the first 99 tables. Conversely, the terminal
  builder extends any accepted witness at the hidden timestamp. It adds one fixed row and exactly
  two physical entries on the hint queue channel. The other channel counts stay equal.
  [Constructive equivalence](../SP1Clean/Export/InstalledHintCompleteness.lean)
- Fixtures for the complete installed 100-table assembly cover
  arithmetic/branch/RAM programs and local cuts, empty and stopped segments, repeated HINT_LEN
  around overlapping empty/aligned/byte-tail HINT_READ calls, constrained ENTER replay, HALT,
  repeated commitments and partial/full declarations followed by HALT. Comparisons retain every row, empty position,
  verifier occurrence and physical count. Fresh proofs test endpoints, missing terminals,
  duplicate Exit, fixed-provider authentication, changed counts and padding. These are finite cases, not a total compiler.
- Three fixtures lower the complete 130-table signed-payload verifier through Clean's Rust backend.
  A 27-retirement boot program exercises all eight host calls. An independently written
  Rust program runs on the pinned supervisor executor. The comparison checks each syscall
  row, receipt, result, both commitment banks and the final register, output and hint
  memory observations. VERIFY covers the constrained call interface. Recursive proof
  verification and digest computation remain outside this test.
  The other two fixtures use a 13-event mixed tape and the identity on the same nonempty
  incoming memory and host state. Rust evaluates the emitted constraints and fixed columns
  on Lean's compiled rows and compares every physical interaction with Lean. The pinned
  Plonky3 test backend proves and verifies all three traces. Altering the terminal rank
  breaks the mixed and identity proofs. The mixed fixture supplies a hook reply for a two-byte request on
  descriptor 15. A regression checks that the pinned SP1 default ecrecover hook rejects this
  request at its 65-byte length check. The general data-only tape compiler runs in Lean. The raw ensemble
  supplies zero private input fields and zero named hint descriptors to the Rust scheduler.
  [Complete verifier comparison](../rust/sp1-comparison/tests/assembly_payload_export.rs)
- Protected instruction rows publish their actual raw successor. The installed ordinary
  observation consumer orders those receipts and carries the retirement counter. Its padding
  row has zero weight on the Byte, receipt and observation channels. One verifier-selected
  terminal checks the final counter and nextPC, including carry across 16-bit PC limbs.
  A local segment with an unchanged clock must preserve its complete state. The released
  execution flag uses the incoming and outgoing timestamps. [Native boundary](../SP1Clean/FormalModel/Contracts/SailBoundary.lean)
- A verifier-owned statement fixes all sixteen commitment words and both flags. The public header
  binds 32 canonical bytes, eight deferred field elements and two flags to that same statement.
  Every active declaration consumes its fixed payload; conflicting repeats cannot choose a new
  provider value. Mutable bank histories remain operational records. Partial declarations need
  not cover all slots, and flags do not prove a call occurred. Stopped segments also bind the
  statement's public fields. Commitment padding uses Boolean activity while retaining zero
  physical occurrences; an active HALT supplies Exit exactly once.
- The complete native opcode alphabet, including unsupported instructions, is compared with every
  constructor and discriminant of the released Rust enum. Lean's derived constructor names and
  native discriminants export as metadata; no Rust source parser or generated Lean enum is needed.
- All 25 supported instruction families export through the same built-in path. Rust compares
  generated witnesses, local constraint satisfaction and complete
  interaction multisets with SP1 v6.10.0's supervisor AIR, including padding and column mutations.
  Multi-opcode components use explicit selectors without hints. Comparisons retain repeated and
  zero-multiplicity messages, including the multiplication gadget's caller-supplied result word.
  Both Cargo configurations, with and without `mprotect`, run these tests; user-mode and
  mprotect semantics remain outside their scope. Exact cases and counts live in the
  [coverage table](../rust/sp1-comparison/README.md).
- ADD, ADDI, ADDW, SUB and SUBW have an exact algebraic comparison over arbitrary supervisor rows with untrusted
  programs disabled: upstream symbolic degree
  bounds justify a complete interpolation grid, and affine interaction occurrences match
  individually before permutation. Both AIRs must independently enforce the zero-register
  equation used in normalization. This is a trusted Rust check, not a kernel-checked theorem.
- All six native byte providers export without legacy lookups. AND/OR/XOR share a bundled
  bit-decomposition gadget in `ToClean`; the other providers use the same upstream bit primitives.
  Rust compares all byte pairs and four field multiplicities against SP1's actual preprocessed
  table and AIR, retaining every message occurrence. Native polynomial membership and SP1's
  authenticated preprocessing have different row layouts.
- All 17 installed Range providers compare with every released preprocessed row and AIR at four
  multiplicities, retaining duplicate zero-width rows. Both bump components compare with SP1's
  live trace generators, local constraints and complete ledgers, including timestamp/PC carries,
  padding and mutations of every column. Bump rows are supplied as inputs; this does not establish
  native execution-to-row generation or whole-ensemble balance.
- The syscall instruction, full-code guard and installed host-call wrapper export through Clean.
  Rust compares released supervisor rows, shared buses and public-value bindings, including all
  eight native codes and every commit slot. The native host handoff preserves every released ECALL column and Memory
  occurrence and adds a receipt for the incoming clock, raw code, x10, x11 and result. The
  released executor observes WRITE’s x12 without a timestamp update.
  The public adapter uses
  named SP1 fields; `mprotect`'s additional supervisor trap cell must be zero before projection.
  Public queries retain all eight field coefficients from the selector bitmap. Inactive-row
  comparisons cover empty, unit, multi-hot, non-Boolean and cancelling weights, together with
  public-cell and cached-result mutations. These finite tests do not prove arbitrary-row or
  whole-shard public equivalence.
- HALT, constrained-replay ENTER, all sixteen commitment handlers and both bank terminals export
  with Lean row/ledger references. Rust executes real programs through SP1's executor and shard
  builder, then checks native effects, complete receipts and released Byte-table membership.
  Local receipts describe mutable bank updates; the enclosing fixed declaration provider binds
  them to the immutable statement. Repeated differing writes remain valid operational steps but
  fail both statement agreement and SP1's shard-public AIR condition. Handler-effect agreement
  alone does not establish whole-shard AIR equivalence.
- Empty/nonempty HINT_LEN and HINT_READ handlers compare queue updates and word endpoints with
  released execution, including repeated observations, empty hints, mandatory final padding and
  limb carries. Complete 16/24-byte HINT_READ assemblies close physical Memory, hint and cursor
  ledgers and compare final register/RAM values with released execution. Three active ordered
  boundary, target-check or nonfinal word rows pad to four. Both word variants use Boolean
  activity; semantic projections select active rows while physical ledgers retain every occurrence
  and their count bounds. Rust tests accept arbitrary disabled cells and reject non-Boolean
  activity, missing real checks/transfers and activated padding. Repeated queue observations and overlapping reads also compare intermediate transfers with
  released execution, so the final RAM state cannot mask a bad earlier write.
  These fixtures cover the selected handler assemblies. The separate
  [native Lean proof](../SP1Clean/Export/NativeShardRealization.lean) constructs a
  witness for all eight handlers, including WRITE, within the fixed provider preset.
- Source and target register authentication export their production sparse Memory provider and
  final-receipt consumer with separate fixed membership channels. Rust independently reconstructs
  register values and complete ledgers, including receipt clocks, and tests public binding and
  row/count mutations. Unused-provider cases retain all 32 fixed rows and zero-count occurrences.
  Arbitrary local snapshots are distinct from SP1's boot-only initialization. Generation alone
  does not establish acceptance: malformed address limbs can balance while violating assertions.
- Source and target RAM use the same fixed membership provider for normalized byte intervals.
  Byte/word reads and source/target row programs export through Clean. Independent Rust checks
  cover sparse gaps, first-entry precedence, address bounds, generated rows and complete ledgers.
  Closed interval-provider ensembles test fixed endpoints/bytes, counts, padding and public binding.
  The Rust fixtures do not establish general ordered RAM and host witness generation
  or equivalence to SP1 global memory.
- Native write permissions authenticate writable intervals through a separate verifier-fixed
  provider. Requests carry only an address; the circuit selects interval witnesses internally
  using the same Clean IR selector as memory reads. Boolean row activity disables assertions
  and channel multiplicities for padding while preserving witness programs and physical occurrences.
  The closed three-request export pads to four rows through Clean's
  ordinary demand scheduler without private inputs. Rust checks literal ROM-byte exclusion,
  full rows/ledgers, public binding, interval/count mutations and invalid activity. Disabled
  rows admit arbitrary child cells; disabling a real request or activating padding fails balance.
  Permission tests alone do not establish complete host execution. This is not SP1 runtime `mprotect`.
- Immutable hint nodes and words publish directly on their existing semantic channels from
  verifier-fixed payloads and eligibility tags. Rust reconstructs node/tail identities, lengths
  and little-endian words from literal byte buffers, including empty and aligned padding. Closed
  fixtures compare generation outcomes and all rows/ledgers, and test public/count/height binding.
  Native resource limits preserve the full word inventory; oversized inputs fail closed without
  truncation. This source-queue contract is separate from complete host execution.
- Static membership retains original row order and uses a fixed eligibility tag to select the
  first copy of a repeated payload. Duplicate and padding rows must have zero counts. Empty inventories
  have one inactive row; other heights round up to a power of two. Capacity proofs must account
  for this expansion. Clean's scheduler, lowering and emitter handle the resulting tables.
- The [independent backend fixtures](../tools/backend-gadgets/README.md) compile IsZero,
  IsZeroWord, WordRangeCheck, channel balance, the channel scan and fixed-table membership through Clean's Circom/WASM/R1CS
  backend. Their positive,
  alternate-valid and rejecting cases test a separate backend boundary.

Reproduce current export checks after the full build:

```sh
python3 scripts/check_ensemble_export.py
scripts/check_backend_gadgets.sh
```

The [native checker](../ToClean/Air/BalanceIndex.lean) folds the ledger into a hash map
by registered channel name and complete field-array message. A kernel-checked identity
relates each bucket to the original field sum. Every occurrence increments its physical
count, including zero weights and exact cancellation. The strict field bound is unchanged.

The [ArkLib table relation](../backends/arklib/CleanArkLib/Table.lean) evaluates Clean's
multivariate polynomials on the original rows. Fixed cells and finite lookups use those
same cells. For every channel the signed numerator must vanish as a formal polynomial.
The soundness and completeness theorem preserves the exact header, heights and raw arrays.
The [boot client](../backends/arklib/BootTables/Public.lean) binds both declaration flags to ECALL
cells. The public policy fixes the layout and provider checks. The field
expressions for the three terminal rows and verifier share the same inputs.
[The boot proof](semantics.md#terminal-values-at-public-capacities) relates
them to the decoded endpoint.

For a single channel of fixed arity and capacity, the reference R1CS assertion checks all
pairs of complete messages. The executable adapter gathers every physical and verifier occurrence
for a registered channel, rejects overflow and pads to the public slot count. Lean proves the
assertion accepts this encoding exactly for Clean's `LogUpBalanced` predicate within that capacity. The field occurrence bound remains a separate condition on the
physical ledger. The standalone fixture exercises this assertion through WASM and R1CS.
[Channel balance circuit](../ToClean/Air/LogUpCircuit.lean)

A finite table with a proof that its rows realize the raw lookup predicate can be installed
as constants in an arithmetic assertion. Only the query is an input. Lean proves equivalence
for every prover-data environment, including empty tables and repeated rows. The pair fixture
checks that matching individual coordinates in different rows fails. Each lookup query can be rebound to the component's physical cells alongside its polynomial assertions.
[Finite lookup circuit](../ToClean/Air/FiniteMembership.lean)

For an installed ensemble and declared table heights, the verifier wires each message and
signed weight directly to its source cells. The public header comes first, followed by each
table in registry order and each row in physical order. Lean proves equality with the
complete native ledger, including duplicates and zero-weight occurrences. Every preallocated
fixed cell supplies a linear equation computed from Clean's own generation program at that
row index. The fixed ROM regression changes a PC limb and a multiplicity separately.
[Channel wiring](../ToClean/Air/EnsembleWiring.lean) · [Fixed cells](../ToClean/Air/FixedCellConstraints.lean)

For arbitrary submitted arrays, the row, finite-lookup, fixed-column and channel assertions
together with the shape and occurrence bounds are equivalent to reconstructing those exact
arrays with Clean's assembler and passing its native checker. This characterizes the family of
arithmetic assertions for a fixed installation.
[Raw-array equivalence](../ToClean/Air/PhysicalAssignment.lean)

A lookup-free ensemble can compile to one `FormalAssertion` at verifier-chosen table
capacities. Each block has private prefix flags and physical row cells. Every occupied row
uses its original constraints and channel expressions. Vacant slots contribute zero to every
balance. Fixed providers enforce their precise height and their original fixed expressions
at each occupied index. Setup checks the public UInt64 and field occurrence bounds.
For arbitrary assignments, the assertion holds exactly when the occupied prefix of every
table and the leading header rebuild a witness that passes the native checker. Clean's
witness generator exercises the combined assertion on the production program ROM with
repeated fetches, unused slots, and independent fixed-cell and multiplicity mutations.
The explicit equality-based channel check compares pairs of potential occurrences, so the
choice of capacity affects compilation cost.
[Single assertion and equivalence](../ToClean/Air/SlotCircuit.lean) · [ROM regression](../SP1CleanTest/Core/ProgramExport.lean)

The committed-opening verifier fixes the ensemble, capacities and public header before
the prover sends a commitment to the header cells, occupancy flags and physical rows.
It then draws fresh, uniform field coefficients. Each round runs one Clean assertion
over all registered channels. Channels read prefixes of the same coefficient vector
and the same physical cells. The only channel-specific auxiliary cells are two running
field values per prefix. The circuit fixes them by recurrence, including when a
denominator vanishes. The verifier checks the opened header, local rows and fixed
columns once. Perfectly correct commitments accept every native valid assignment
with probability one.

For a fixed invalid assignment, acceptance over `t` independent rounds is bounded
by `ε = (d / |F|)^t`, where `d` is the maximum of (slots minus one) over installed
channels. A broken row or header fails deterministically. Otherwise one unbalanced
channel already has a nonzero polynomial of degree at most `d`. No independence
between channels is needed. For the branching guest's 25,004-slot maximum in
KoalaBear, eight rounds give `ε < 2⁻¹³¹`.

The prover may choose its opening after seeing all challenges. Replaying its
continuation twice at the same commitment gives Lean's bound
`p² ≤ b + p ε`, hence `p ≤ ε + √b`. Here `p` is the probability of accepting an
invalid opened assignment and `b` is the binding advantage of the explicit replay
adversary. For VCVio's salted hash commitment, two distinct valid openings give a
keyed hash collision. The experiment reveals the physical rows. The boot relation uses exact balance. The committed protocol
has yet to account for all of its auxiliary ledgers and gate witnesses.
[Clean registry](../ToClean/Air/SlotChannelScan.lean) · [Native acceptance and protocol](../backends/arklib/CleanArkLib/CommittedSlots.lean) · [Binding reduction](../backends/arklib/CleanArkLib/CommittedCheck.lean)

The branching guest commits 619,898 physical fields and uses 35 coefficients per
round on both paths. With private hint 0, its 70 channels have 48,416 slots and the
reference all-pairs circuit would compare 669,771,412 message pairs. The single
25,004-slot SP1Byte channel contributes 625,200,016 of those pairs. This projection
does not measure native work or the size of the exact table relation. Compiling the standalone scans
gives 968,504 R1CS constraints in one round, including 325,055 for SP1Byte. With
hint 1, the same public claim and capacities give 48,419 slots and 968,549 scan
constraints. The difference is confined to `SP1FinalMemoryChange`. The installation
contributes two verifier occurrences on the zero path and five on the nonzero path.
A verifier fixed solely by the public boot claim must authenticate these final
memory changes without selecting its channel wiring from the outgoing snapshot.

A funded row in the target RAM provider at slot 97 must name a maximal constant-byte
interval. Starting from the public image, a private word edit can introduce boundaries at
its eight bytes and at the following byte. Testing the public image's original boundaries
and these nine candidates per word suffices to check both endpoints, the byte value and
the absence of an interior change. Lean proves that this finite check accepts exactly the
eligible native payloads, including zero-filled gaps. The signed publication check permits
arbitrary payloads at zero weight. The native whole-boot decoder constructs its target
provider from the reconstructed snapshot.

A fixed Clean assertion classifies any candidate from zero through the exclusive upper endpoint.
It reads both bytes from the same sparse opening over the public source, checks their
four-limb addresses are consecutive, and returns the native change bit. At zero and the
exclusive endpoint the circuit returns zero. An enclosing assertion reads the value and both boundaries directly from the nine-field
provider payload. It checks that the interval is nonempty using the last included byte and
its exact successor, including carries into the exclusive endpoint. For any passing
assignment, the complete assertion checks every original public boundary and nine consecutive
addresses per private word slot. It binds each address to the source or the physical slot,
so an opening cannot hide an interior change by moving a probe. Lean proves that a physical
row has a satisfying certificate exactly when it belongs to the original target RAM table
for any honest sparse opening that fits the chosen capacity. A second Clean assertion
checks the physical eligibility tag and payload against the authenticated row at the original
signed weight. Its executable compiler finds a certificate exactly for the publications
permitted by the native target. At zero weight it pairs any message with the first genuine interval.
[Byte query](../SP1Clean/Export/PrivateRamByte.lean) · [Adjacent-byte assertion](../SP1Clean/Export/PrivateRamEdge.lean) · [Endpoint classification](../SP1Clean/Export/PrivateRamCut.lean) · [Native row boundary theorem](../SP1Clean/Export/PrivateRamEndpoints.lean) · [Complete interval assertion and equivalence](../SP1Clean/Export/PrivateRamInterval.lean) · [Signed publication assertion](../SP1Clean/Export/PrivateRamPort.lean) · [Sparse interval check](../SP1Clean/Semantics/Memory/PatchIntervals.lean) · [Physical publication equivalence](../SP1Clean/Export/PrivateFinalMemory.lean)

The complete slot-97 assertion uses three public capacities. They bound changed words,
distinct funded intervals and physical provider slots. It classifies each possible byte
change once. Repeated copies of an interval use the same certificate, even if their signed
counts cancel. Every nonzero occurrence must identify an eligible native interval. At a
canonical opening the exact minimum number of interval certificates is the number of
distinct payloads with nonzero masked counts. One certificate per physical slot always
suffices.

The boot compiler reads the occupancy flags, nine interval fields, eligibility tag and
count at the installed offset in the full 130-table assignment. Lean proves that these
are exactly the cells used by the native provider. In the reverse direction an accepted
arithmetic block constructs a checked native provider for the decoded RAM snapshot at its
original height, preserving the signed balance of every tagged message. The circuit for
this block depends only on the public image and capacities. The [full boot relation](../backends/arklib/BootTables/Public.lean)
checks RAM and the other providers in the same field assignment.
[Shared interval checker](../SP1Clean/Export/PrivateRamBatch.lean) · [Exact capacity theorem](../SP1Clean/Export/PrivateRamPublications.lean) · [Physical boot binding and reconstruction](../SP1Clean/Export/BootRamPublications.lean) · [Sparse native RAM decoder](../SP1Clean/Export/BootRamLedger.lean) · [Generic tagged provider interface](../ToClean/Air/MembershipPorts.lean)

The sparse final-memory encoder reserves separate capacities for changed words and
physical producer rows. A private slot names a register or aligned RAM word and its
final value. Lean proves that applying the canonical opening to the public boot memory
recovers every outgoing register and supported RAM byte. At eight change slots and
64 producer slots, the same Clean balance assertion checks both branch ledgers.
The encoder checks address bounds, duplicate keys and changes from the source in Lean.
A second assertion reads each active register or RAM finalizer's tagged address and
four word limbs from the original physical cells. Every finalizer must agree with
the opening, and every occupied opening slot must have a matching finalizer. Lean
proves that an accepted assignment passes the native final-memory check, including
preservation of every other supported address. Every bounded native inventory that
passes that check has an honest opening when its changes fit. The first five table
blocks, including these two finalizers, have the same physical layout for all private
hints and targets. Each finalizer in this standalone circuit scans the sparse
public source ROM as well as the change slots.
[Sparse reconstruction](../SP1Clean/Semantics/Memory/MemoryPatch.lean) · [Fixed ledger](../SP1Clean/Circuits/Channels/FinalMemoryOpening.lean) · [Boundary proof](../SP1Clean/Circuits/Channels/FinalMemoryBoundary.lean) · [Physical wiring](../SP1Clean/Export/PrivateFinalMemory.lean)

The counts cover the standalone equations over input ledgers. Source-chip wiring,
the commitment protocol and other verifier constraints incur separate costs. Run
`lake env lean --run scripts/profileChannelScans.lean 0` and repeat with `1` to
reproduce both installations.
[Per-channel challenge bound](../backends/arklib/CleanArkLib/ChannelBalance.lean)

Rust comparisons use released SP1 code directly. The former reverse extractor, custom JSON
wire format, interpreter and committed dumps are retired. Native semantic proofs and reusable
mathematics remain; historical exact-AIR evidence is available in Git history.

## ArkLib R1CS

The standalone [Lean package](../backends/arklib/lakefile.toml) imports Clean's sparse `Backends.Circom.Constraint` and
ArkLib's `R1CS.relation`. Its adapter reserves column zero for one and takes the public
prefix and private suffix sizes explicitly. Lean proves that ArkLib acceptance is equivalent
to the original rank-one equations with every index in range. For every successful arithmetic
lowering, a checked assignment satisfies the original Clean operations in the environment given by
the compiler's signal map.
The proof uses Clean's default O0 lowering, including product absorption and
deduplication of equations. It handles nested subcircuits. For a Clean
`FormalAssertion` it recovers the semantic specification under its declared
assumptions.

For the converse, start with the constant one and source cells satisfying the
Clean constraints. Every mapped variable must agree with its source value.
The finite extension processes the compiler's raw equations in allocation
order. Each new wire has coefficient one and is solved from earlier signals.
The proof preserves the base array, recovers the exact signal count and bounds
every index in the exported rows. At any cut inside the base, ArkLib's sparse
check accepts this extension with the original public values. Generating an
array can also succeed on a failing input. Only the constraint check establishes
acceptance. Serialization, WASM execution and the O1 and O2 optimization passes
are outside this finite-assignment theorem.
[Arithmetic lowering proofs](../backends/arklib/CleanArkLib/Flatten.lean) · [Product witness](../ToClean/Backends/Circom/ProductWitness.lean) · [Signal layout](../ToClean/Backends/Circom/ProductLayout.lean)

The JSON and WASM interoperability test checks complete assignments in ArkLib.
[The driver](../backends/arklib/check_fixture.py) loads the constraint system once per fixture.
Each check uses its own public vector and complete witness. The driver requires one indexed
decision per pair, including a changed public vector paired with the original accepted witness.
[The single-pair command](../backends/arklib/CheckR1CS.lean) still exits with status 1 on rejection.

The KoalaBear branch fixture compiles an active BEQ from the boot guest. Its 270 constraints
use 303 signals. The ten public inputs encode the interpreter's source and target clocks
and PCs. The 45 physical BEQ inputs are private. Hints 1 and 2 give different private rows
under the same public fall-through transition, while hint 0 takes the branch. All three
produce byte-identical R1CS and WASM. ArkLib rejects altered selectors, source clocks and
target PCs, including an unchanged taken row paired with the actual fall-through endpoint.

The join fixture compiles an active BEQ and an optional ADDI before executing the guest.
It exposes the source clock and PC plus the join PC, eight fields in total. The join clock,
ADDI occupancy and both physical rows are private. One 597-constraint circuit admits the
one- and two-instruction paths at identical public inputs. Inserting or dropping the ADDI,
changing the join clock or PC, and changing the supplied public inputs all fail. The
fixture checks these instruction equations and their State channel. The [130-table relation](../backends/arklib/BootTables/Public.lean)
uses a separate public installation and checks all native channels.
[Join generator](../scripts/exportBootFixtures.lean) · [ArkLib cases](../export/boot-join-r1cs/cases.json)

The HINT_READ fixture exposes the three limbs of the final RAM destination. The private
assignment contains the bounded FIFO, the syscall header and the physical final-word row.
Both rows must be active. They agree on the final cursor and word, and the source lookups
read the original node and word ports from those rows. One 1,682-constraint circuit with
two node slots and eight bytes per buffer covers different writes to the same address, a public prefix with
an unread suffix, an empty buffer and the final zero word after eight bytes. Swapping an
empty buffer with a single zero byte preserves the padded RAM word and fails the node
length check.

The three incoming hint providers share one arithmetic assertion. One set of private fields
determines each active node, its padded words, and the inclusive byte totals from the empty
root. All three batches check complete messages at their signed multiplicities. Raw tables
can be reconstructed at their original heights and balances even when a submission splits a
weight across repeated publications. Every fitting set of native tables has an honest opening
in the same layout. The prefix supplied by the public claim is wired into this assertion.
Its bytes and exact lengths must appear in FIFO order at the private head. Oversized public
inputs produce an inconsistent equation. A final address comparison charges one unit per
occupied node plus one per byte against the 48-bit source inventory limit. Its byte total
comes from the same scan as the suffix publications. The native decoder reconstructs the
three provider tables directly from a passing circuit assignment. The boot opening carries the outgoing
register count column and the funded RAM messages with their signed counts. The native decoder
checks each funded interval against the sparse endpoint, then reconstructs the original RAM
provider at its installed height. Splitting a signed count across genuine messages preserves
acceptance. Cancelling two false funded messages fails. The other inputs are the 125 remaining
physical tables, final Sail registers, runtime counters and private host streams.
It encodes outgoing RAM as distinct changed eight-byte words over the public boot image.
The public claim supplies the exit status, public output and both commitment banks. Lean
proves that the opening restores the complete realized endpoint. The compiler generates
rows against this reconstructed endpoint so the sparse byte history used by its providers
agrees with the decoder's. The residual native table installation uses this private endpoint. The public commitment flags are read from
the active ECALL codes in those rows. Boot acceptance no longer requires a separate list of
retirement events. The labeled interface still checks exact user-specified tapes.
[Boot endpoint](../SP1Clean/FormalModel/BootTarget.lean) · [Transfer assertion](../SP1Clean/Export/PrivateHintRead.lean) · [HINT_READ cases](../export/boot-hint-r1cs/cases.json) · [Shared provider assertion](../SP1Clean/Export/PrivateHintProviders.lean) · [Complete boot checker](../SP1Clean/Export/BootHintOpening.lean)

The public boot-provider assertion checks the three incoming hint channels, the outgoing RAM
intervals and all 32 outgoing register rows in one assignment. Each register reads the same
private changed words as RAM, with the public initial register value as its fallback. The four
16-bit limbs are checked even at zero weight. Row position fixes the register index and
eligibility, so only the word and signed count are private. The native checker installs these
certified rows directly at index 96. For a given native opening, the arithmetic certificate and
the remaining native row checks pass exactly when the original boot check passes and the
three RAM allocations fit. The remaining check installs the realized providers at their
native indices, preserving the full channel-balance obligation. For instance, changing
the weight on a genuine RAM interval can satisfy the provider assertion and still fail
the whole-boot check.

For the release profile, let `B` be the public boundary-byte limit minus 125, with subtraction
truncated at zero. The public RAM word capacity is 32 plus the number of live bytes in the
initial image plus `B`. A target with at most `B` live bytes has at most `2B + 1` maximal
intervals. Rounding that number up to a power of two covers the native physical height
and every funded occurrence. Lean proves every admitted boot execution compiles at these
capacities and every accepted submission gives a bounded Sail execution. Guest-specific
allocations can use the exact number of changed words, signed ports and distinct funded
payloads. The release checker allocates 32 outgoing register reads and uses the public event and host-write
limits to bound outgoing RAM reads. Both balances use the same arithmetic assignment as the
five providers. The remaining native checks use the privately opened endpoint and hint queue.
[Register provider and native row agreement](../SP1Clean/Export/PrivateRegisterProvider.lean) · [Composed provider checker and compiler](../SP1Clean/Export/BootProviders.lean) · [Provider capacities](../SP1Clean/Export/BootProviderCapacity.lean) · [Release-language equivalence](../SP1Clean/Export/BootTableRelease.lean)

The JSON exporter assigns the standard public and private input counts while preserving
Clean's signal numbering. Lean proves that moving the public/private cut on a complete
assignment preserves ArkLib's matrix relation. The checker reads the prefix length from the
verifier's circuit header and compares its contents with an independent public vector.
[Public and private field layout](../ToClean/Backends/Circom/ProductLayout.lean) · [Adapter](../backends/arklib/CleanArkLib.lean) · [Interoperability test](../backends/arklib/check_fixture.py)

ArkLib's Spartan polynomial IOP consumes those same coefficient lists. Its honest
prover succeeds with probability one on a checked assignment. If **every** private
completion of the verifier's public input fails the sparse equations, the probability of
success of an arbitrary prover is bounded by Spartan's error. For the BEQ fixture, 270
rows and the 10-public/292-private signal split give padded row and column logarithms
9 and 10. The bound is 57 / 2,130,706,433. This is an interactive oracle-model result.
Spartan's attachment sends the padded witness table. A zero-knowledge compiler and
cryptographic oracle commitments remain open for this backend.
[Protocol and probability theorems](../backends/arklib/CleanArkLib/Spartan.lean)

A circuit client can now import `CleanArkLib.AssertionSpartan` and pass a bundled
Clean `FormalAssertion` directly to `AssertionR1CS.compile`. The verifier prepares its matrix
before receiving any input values or witness. Clean checks the field size,
limb width and signal layout at setup, rejects native witness closures and
resolves assertion variables against the prepared signal map. Lookup and
interaction operations fail arithmetic lowering. The ArkLib public cut chooses
a prefix of the typed input independently of the plan's serialization metadata.
Generating the finite witness reruns `processOps` to recover allocation order
before equation deduplication.

At any public input prefix on which the assertion's assumptions hold, Lean proves
that Spartan's input language is exactly the set of prefix values admitting a typed
completion that satisfies the source specification. For each satisfying input, Clean's
own witness generator supplies an honest prover with acceptance probability one.
For a prefix with no satisfying completion, every prover faces Spartan's error bound.
The compiler and protocol share the same matrices, field coordinates and public cut.
When a client also checks a residual relation on the typed input, `AssertionR1CS.language_with_iff`
recovers the input from the actual public and private coordinates of the accepting ArkLib
assignment. In the root package's `BootR1CS` target, `BootTableRelease.r1cs_language_iff`
specializes this result to the boot claim and its public capacities. A bounded boot execution
exists exactly when one ArkLib witness satisfies the compiled equations and opens the
remaining native checks on its decoded private input. The matrix reads the register
word and all eight RAM interval pulls directly from the two physical reader blocks.
The native opening binds those blocks and the provider fields to the submitted tables.
[Boot-to-ArkLib theorem](../backends/arklib/BootR1CS.lean)
For a compiled physical ensemble at fixed public capacities, the Spartan statement exposes
only the header. Its private completions are exactly the native accepted slot assignments
with that header. This uses the exact channel checker and its lookup-free setup conditions.
[Typed setup and witness](../backends/arklib/CleanArkLib/Assertion.lean) · [Direct Spartan theorems](../backends/arklib/CleanArkLib/AssertionSpartan.lean) · [Physical ensemble language](../backends/arklib/CleanArkLib/SlotSpartan.lean)

### Reproducing the boot fixtures

The [compiled generator](../scripts/exportBootFixtures.lean) writes BEQ, the optional
ADDI at the join and HINT_READ into three sibling directories. For each circuit it
checks that the public input names form a prefix. Clean prepares a single layout with
the remaining inputs marked private. Both the constraint compiler and the WASM
witness generator use this layout.

After [preparing Sail and the native dependencies](contributing.md#full-validation),
compare every generated file with the checked-in fixtures from the repository root.

~~~sh
(
set -e
python3 scripts/run_bounded.py build bootFixtures
fixtures=$(mktemp -d)
python3 scripts/run_bounded.py --expect "Exported branch, join and HINT_READ fixtures" run .lake/build/bin/bootFixtures "$fixtures"
for name in boot-branch-r1cs boot-join-r1cs boot-hint-r1cs; do
  diff -qr "export/$name" "$fixtures/$name"
done
)
~~~

With the pinned Node checker installed, check the standalone adapter from the repository root.

```sh
(cd backends/arklib && lake exe cache get)
(cd backends/arklib && python3 ../../scripts/run_bounded.py build CleanArkLib CleanArkLibTest)
(cd backends/arklib && python3 check_fixture.py)
```

The final-memory fixture reserves eight change slots, eight native register rows and
two native RAM rows for both paths. It packs the physical tables with the whole-boot
slot encoder, placing the first finalizer at offset zero. Clean exports 16,648
constraints over 1,806 private inputs. The pinned WASM compiler passes every input
as a function parameter, exceeding Node's limit of 1,000. The fixture supplies
Clean's Lean-generated witnesses and its flattener's product signals to the same
ArkLib R1CS checker. Generate and check it from the repository root.
[Final-memory fixture generator](../scripts/exportBootFinalMemory.lean)

```sh
lake env lean --run scripts/exportBootFinalMemory.lean .lake/boot-final-memory
python3 backends/arklib/check_fixture.py --fixture .lake/boot-final-memory --lean-witnesses
```

The adjacent-byte fixture runs both branches against one 3,235-constraint matrix with
112 private inputs. It checks both sentinels, the first and last in-window pairs, changes at the hint
destination and public output, carries between address limbs, and forged addresses,
bytes, change flags and openings. The checker compares Clean's Lean and WASM witness vectors before ArkLib checks each assignment.
[Adjacent-byte fixture generator](../scripts/exportRamEdges.lean)

```sh
lake env lean --run scripts/exportRamEdges.lean .lake/ram-edges
python3 backends/arklib/check_fixture.py --fixture .lake/ram-edges
python3 backends/arklib/check_fixture.py --fixture .lake/ram-edges/endpoints
python3 backends/arklib/check_fixture.py --fixture .lake/ram-edges/intervals
python3 backends/arklib/check_fixture.py --fixture .lake/ram-edges/ports
python3 backends/arklib/check_fixture.py --fixture .lake/ram-edges/batch
```

The endpoint fixture uses 8,276 constraints and 154 private inputs. It includes genuine
maximal intervals, malformed bounds and a deliberate whole-window row with a genuine change
inside. That row passes the endpoint assertion on both guest paths and fails native interval
membership. The complete interval fixture has 15,912 constraints and 447 private inputs
for one public nonzero byte and one private word slot. It compares an empty opening with an edit to the last byte of a word, tests the
following word boundary and rejects merged intervals and relocated public or private probes.
The 15,963-constraint signed fixture checks positive and negative weights, arbitrary inactive messages,
incorrect eligibility tags and substitution of a different genuine interval. The compact batch fixture
checks shared certificates, cancelling weights, a second distinct interval exceeding capacity,
invalid publications with zero net balance, and non-prefix occupancy.

The full boot-guest RAM fixture uses the original image and eight private word slots on
both hint paths. Its 64 public boundaries and 72 word candidates give one matrix with
470,215 constraints and 4,653 private inputs. Each branch checks a funded interval at the
hint destination, an unfunded whole-address-space message, and the same false interval
with a nonzero weight. The checker uses Clean's complete Lean witness here because this
input width exceeds Node's WASM function-parameter limit.

```sh
lake env lean --tstack=400000 --run scripts/exportRamEdges.lean --guest-ports .lake/guest-ram-ports
python3 backends/arklib/check_fixture.py --fixture .lake/guest-ram-ports --lean-witnesses
```

For the complete provider, both boot paths compile to a single matrix with 505,506
constraints and 6,400 private inputs. The allocation allows eight changed words, two
distinct funded intervals and 129 physical slots. Each execution installs 128 rows.
The boot opening sends one tagged interval and weight on the zero-hint path and two
on the nonzero path. The recovered native table has all 128 rows in each case. The eight
assignments check the native table on each path, a forged funded interval, and a
forged message before and after activating the spare slot.

```sh
lake env lean --tstack=400000 --run scripts/exportRamEdges.lean --guest-table .lake/guest-ram-table
python3 backends/arklib/check_fixture.py --fixture .lake/guest-ram-table --lean-witnesses
```

The joint boot fixture reserves two sparse RAM ports and two distinct interval certificates
alongside the three hint channels and the 32 register rows. One matrix has 516,470
constraints and 5,184 private inputs. Both branches use the same public image and setup. The fixture exercises a forged
RAM interval, an altered FIFO total, and wrong values in both funded and unused registers.
Changing only a genuine register or interval count satisfies these provider checks. The
compiled whole-boot tests check that the residual ledger rejects the unbalanced counts.

```sh
lake env lean --tstack=400000 --run scripts/exportRamEdges.lean --guest-providers .lake/guest-boot-providers
python3 backends/arklib/check_fixture.py --fixture .lake/guest-boot-providers --lean-witnesses
```

The register-balance assertion connects the 32 published words and counts at table 96 to
the physical register reads at table 94. Each active reader pulls the index, four limbs
and eligibility tag. For every 130-table witness, Lean proves that these two tables account
for the entire outgoing register ledger. The same result identifies the RAM reader and
bank at tables 95 and 97. On the compiled boot witness, the padded register reader has at
most 32 rows. The padded RAM reader fits the native demand height of the public event
limit plus the host-write byte limit divided by eight.
[Typed channel balance](../ToClean/Air/PortBalance.lean) · [Physical channel participants](../SP1Clean/Export/BootSnapshotLedger.lean) · [Compiler capacity proof](../SP1Clean/Export/BootSnapshotCapacity.lean)

Each physical row at table 95 pulls eight tagged RAM intervals, one per byte in the
word. All eight pulls use the row's activity flag. A Clean assertion packs those
pulls with the funded publications from table 97. Lean proves its verdict agrees with
the complete outgoing RAM channel on any submitted witness whose rows and publications
fit the chosen capacities. The sparse opening can split a signed count across several
publications, even when the restored table collects them into one row.
[RAM reader and channel equivalence](../SP1Clean/Export/BootRamBalance.lean)

The outgoing balance assertion checks both ledgers together. It packs the
eight RAM pulls from each original reader row alongside the register pulls. The residual
verifier checks every local constraint, every channel occurrence bound and the other
68 native balances. Lean proves this split recognizes the full bounded Sail/PolyFun boot
language. At a guest-specific allocation, the same equivalence requires both readers to fit.
[Joint assertion and boot equivalence](../SP1Clean/Export/BootSnapshotRelease.lean)

The release assertion also checks the original local equations on every occupied register
and RAM reader row. Each reader uses the private endpoint during witness generation. Lean
proves that its physical width and arithmetic equations are independent of that endpoint,
so the verifier can fix both blocks using the public image. The remaining native checker
enforces 123 local table predicates, 68 channel balances and all 70 occurrence bounds.
At the other five provider slots, structural assembly installs the cells materialized by the
authenticated hint and RAM providers and the 32 serialized register rows. Their local
constraints follow from these constructions. All five tables still contribute to height
checks and the complete channel ledgers.
The channel weight is the product of the slot's occupancy and the row's activity.
An occupied padding row retains its original channel fields. A vacant slot contributes
zero even if it contains a copy of a complete active row.
[Provider certificates](../SP1Clean/Export/BootProviderRows.lean) · [Reader equations](../SP1Clean/Export/BootReaderRows.lean) · [Channel wiring](../SP1Clean/Export/BootReaderWiring.lean) · [Reader equivalence](../SP1Clean/Export/BootReaderRelease.lean)

One Clean registry checks 56 physical tables. Positions 7 through 54 contain the
25 ordinary instruction families, six Byte providers and seventeen Range providers.
Positions 55–58, 64–65 and 82–83 add register-memory refresh, CPU-state refresh,
HALT padding, ECALL dispatch, the HALT receiver, the shared ENTER/VERIFY receiver and
both HINT_LEN receivers. Each block opens the submitted cells at its installed width.

The compiler derives the public heights from its row generators. An event can require
three register refreshes and one state refresh. The two HALT tables each need at most
one row. ECALL and ordinary instruction buckets fit the rounded event limit. ENTER/VERIFY
and HINT_LEN buckets also satisfy their independent native height bound of 65,536.
Byte and Range providers fit their operand domains. At these capacities, bounded
Sail/PolyFun boot execution is equivalent to a satisfying ArkLib witness whose decoded
fields open the remaining 67 local predicates, 68 channel balances and all 70 occurrence
bounds on the same native submission. For each of the 68 native balances the verifier counts
the physical messages it already collected for that balance. The outgoing register channel
has 32 publications plus one pull per register reader row, at most 64 occurrences at the
release allocation. The outgoing RAM channel has one publication for each row of the restored
interval bank and eight pulls per RAM reader row. Both counts include disabled rows and
zero-weight publications. [Physical count proofs](../SP1Clean/Export/BootSnapshotCounts.lean)

The executable verifier takes that submission and one vector of private ArkLib signals.
It checks the matrix, packs the native opening at the public capacities, and compares
every packed field with the value decoded from those signals. It then runs the native
checks on the restored physical rows. Lean proves that this verifier accepts some
submission and witness exactly when the bounded boot claim has an execution.
The adapter's `AssertionR1CS.checkWith` also works for other Clean assertions. A client
supplies a Boolean check on the decoded typed input and may use its proved specification.
[Combined boot assertion](../SP1Clean/Export/BootTableRelease.lean) · [ArkLib language theorem](../backends/arklib/BootR1CS.lean) · [Physical registry](../SP1Clean/Export/BootTableRows.lean) · [Instruction capacities](../SP1Clean/Export/BootInstructionCapacity.lean) · [Byte and Range capacities](../SP1Clean/Export/BootByteCapacity.lean) · [Refresh and control capacities](../SP1Clean/Export/BootControlRows.lean) · [Generic Clean registry theorem](../ToClean/Air/TableRegistry.lean)

The register fixture uses eight physical register-reader rows on each guest path. With 32 reader slots and the
fixture's hint and RAM capacities, the joint matrix has 637,430 constraints and 5,536
private inputs. It rejects an extra pull, a missing pull, an incorrect word and a changed
count on a genuine provider row. Reordering pulls or changing a disabled slot's word
preserves balance.

```sh
lake env lean --tstack=400000 --run scripts/exportRamEdges.lean --guest-register-balance .lake/guest-register-balance
python3 backends/arklib/check_fixture.py --fixture .lake/guest-register-balance --lean-witnesses
```

The combined snapshot fixture uses the same 32 register slots and three RAM reader slots.
The resulting R1CS has 671,256 constraints and 5,800 private inputs. Both guest paths
exercise a wrong RAM count, offsetting errors on different channels, a
missing byte pull, a changed eligibility tag and reordered pulls.

```sh
lake env lean --tstack=400000 --run scripts/exportRamEdges.lean --guest-snapshot-balance .lake/guest-snapshot-balance
python3 backends/arklib/check_fixture.py --fixture .lake/guest-snapshot-balance --lean-witnesses
```

The physical reader fixture has 684,578 constraints and 7,824 private inputs at the same
capacities. Both guest paths keep the provider fields fixed and change a register address,
a pulled register word, a RAM word and a register occupancy bit. Deactivating an occupied
RAM reader leaves its eight pulls unpaid. The matrix rejects each change. Copying active
register and RAM rows into vacant slots preserves acceptance.

```sh
lake env lean --tstack=400000 --run scripts/exportRamEdges.lean --guest-reader-rows .lake/guest-reader-rows
python3 backends/arklib/check_fixture.py --fixture .lake/guest-reader-rows --lean-witnesses
```

The ordinary instruction fixture uses both guest paths in the same public allocation. It
checks mutations to the BEQ selector and ADDI activity field. Reordering valid ADDI rows
preserves their local equations. The complete boot verifier also checks channel balances.

```sh
lake env lean --tstack=400000 --run scripts/exportRamEdges.lean --guest-instruction-rows .lake/guest-instruction-rows
python3 backends/arklib/check_fixture.py --fixture .lake/guest-instruction-rows --lean-witnesses
```

The combined release fixture uses one matrix of 698,447 constraints and 12,635
private inputs on both guest paths. Each path exercises an honest submission, forged
BEQ and ADDI selectors, an unpaid register read, a permutation of valid ADDI rows,
a byte of 256, a 13-bit operand of 8192 and a changed Byte multiplicity. The
permutation changes the packed input and preserves its row equations. A change to
the multiplicity alone also satisfies the matrix. The compiled boot test checks that
the retained native Byte balance rejects it. Oversized branch or range tables fail
when packing the submission. The executable checker also tests a different native opening
for an honest witness. Generated refresh rows crossing the 24-bit clock window satisfy
their local equations. Inserting those rows into the short guest fails its native ledgers.

The control-only fixture uses 2,853 constraints and 776 private inputs. On each guest
path it exercises the genuine ECALL and HALT rows, both generated refreshes, a false
timestamp comparison, a missing clock carry, active HALT padding, a changed HALT result
and forged activity flags for ECALL, ENTER/VERIFY and both HINT_LEN receivers.

```sh
lake env lean --tstack=400000 --run scripts/exportRamEdges.lean --guest-table-release .lake/guest-table-release
python3 backends/arklib/check_fixture.py --fixture .lake/guest-table-release --lean-witnesses
lake env lean --tstack=400000 --run scripts/exportRamEdges.lean --check-guest-openings
lake env lean --tstack=400000 --run scripts/exportRamEdges.lean --guest-control-rows .lake/guest-control-rows
python3 backends/arklib/check_fixture.py --fixture .lake/guest-control-rows --lean-witnesses
```

The provider fixture uses 2,152 private inputs and 6,051 constraints on both guest paths.
It exercises a byte of 256, a 13-bit operand of 8192 and a nonzero operand in a newly
occupied zero-bit row with multiplicity zero. Changing a multiplicity alone preserves
the local equations. The full verifier also checks the corresponding Byte channel balance.

```sh
lake env lean --tstack=400000 --run scripts/exportRamEdges.lean --guest-byte-rows .lake/guest-byte-rows
python3 backends/arklib/check_fixture.py --fixture .lake/guest-byte-rows --lean-witnesses
```

The three-provider fixture reserves three buffers, eight bytes per buffer and four publication
slots on each channel. It includes the physical publications of both complete branching guests.
Cases exercise empty and occupied buffers, repeated pointers, cancelling weights, altered
suffix totals, and words from the other branch at the same public allocation. A second setup
fixes two public buffers and checks exact input, unread suffixes, wrong order, altered values
and an extra zero byte. An oversized public buffer is checked in a third setup. A two-unit
budget exercises the exact combined boundary using one byte in one node or two empty nodes.
The same fixed allocation rejects a third empty node and ignores bytes in vacant slots.
For every case the checker compares the entire Lean assignment with the independently
executed WASM assignment before checking the equations in ArkLib.

```sh
lake env lean --run scripts/exportHintProviders.lean .lake/boot-providers-r1cs
python3 backends/arklib/check_fixture.py --fixture .lake/boot-providers-r1cs
python3 backends/arklib/check_fixture.py --fixture .lake/boot-providers-r1cs/public-prefix
python3 backends/arklib/check_fixture.py --fixture .lake/boot-providers-r1cs/oversized-prefix
python3 backends/arklib/check_fixture.py --fixture .lake/boot-providers-r1cs/two-unit-budget
```

## Rust migration

[#28](https://github.com/dtumad/sp1-lean/issues/28) owns the export boundary and executable
construction; [#29](https://github.com/dtumad/sp1-lean/issues/29) owns Rust comparison and
verified replacements. The final mixed compiler depends on #12, but current-ensemble export
and comparison can proceed first.

The compatible Clean pin supplies the built-in extraction IR, Rust emitter, fixed columns and
runtime prover inputs developed in upstream [#445](https://github.com/Verified-zkEVM/clean/pull/445)
and [#446](https://github.com/Verified-zkEVM/clean/pull/446). Cargo's backend revision is checked
against the Lean emitter pin. Generated Rust and reference rows live in the ignored build tree,
not in the library source. Additive gaps belong in ToClean; canonical upstream representation
changes may justify a minimal temporary dependency patch.

The fixed-membership fixtures establish native backend boundaries. Component comparisons keep
external buses open and check that an isolated active component cannot claim balanced execution.
The installed 99-component host assembly is lookup-free. Its finite cases cover the boundaries
listed above. Arbitrary mixed execution, all-eight-call installation, general data agreement and total
construction remain open. The retired
instruction-only pipeline did not supply that missing whole-assembly coverage.

The native eight-call syscall profile uses degree-three arithmetic assertions and six shared
products. Its full-register contract remains independent of channel balance. Clean exports the
production guard and its witness program; Rust checks the selected codes against SP1’s pinned
enum, rejects upper-limb aliases and unselected calls, and checks generated rows and tampered
products. This profile is deliberately stricter than the executor’s truncating syscall dispatch.

The Clean pin uses upstream typed generation metadata and demand guards. SP1 retains its
specialized Byte providers: opcode and width select the handler. A demand input containing a
multiplicity cell aggregates identical messages; without that cell, each request creates a
physical row. Execution and ordered-boundary rows use the latter representation. Private input
hints are checked against the complete requested message; they are not trusted semantic data.
The sparse index also distinguishes a supplied all-zero record from an absent record. In
particular, an omitted legacy HALT input must not create a padding Exit occurrence before the
real host HALT runs.

Upstream checked `rowOf` routes select preallocated rows and verify the complete message before
changing its count. Upstream also supplies public-input and table-height statements, and empty
dynamic tables. These capabilities replace the former Clean fork patches. Active dynamic tables
still require valid padding to power-of-two heights, and preallocated tables retain their fixed
inventory. Physical zero-count occurrences remain part of the ledger even though they create no
pending demand. Scheduler completeness and agreement with final canonical data remain separate
proof obligations.

Production retains the specialized Byte/Range providers. The archived
[provider review](https://github.com/dtumad/sp1-lean/pull/153) compares generation, proving,
verification, trace size and memory across small instruction cases and large workloads.
The unified alternative cost more on large distinct demand; fully preprocessed tables added
substantial proving and verification costs. Source and measurements remain in the linked checkpoints. Routine validation
covers the installed providers. Revisit this choice when upstream demand indexing or reusable
preprocessing changes those costs.

Assembly fixtures share the output of Clean's printer for each distinct component and
generation mode. The comparison crate's `assembly-export` library compiles a module when
two or more fixtures use it. A module used by a single fixture compiles with that test,
even when several physical slots refer to it. Each slot retains its own positional alias.
The export runner checks both declaration scopes and every alias against the ordered
catalog. Two independent generations must agree on the catalog, components, wrappers
and native reference data before Rust compilation.

Backend proofs use upstream `EnsembleKey`, scoped to a generated ensemble, proof configuration and
minimum trace height. With the comparison configuration's constant FRI final polynomial that minimum
is one; empty demand tables still have height zero. Keys can serve different public inputs and dynamic
trace heights. A key is discarded after a caught prover panic, because its PCS data may have moved
out before unwinding. Key reuse does not allow different fixed programs to share a key.

The existing test adapter constructs component rows with Clean's
runtime, then independently checks their external interactions. It is not a production scheduler
or evidence of full-ensemble balance. Rust tests establish neither cryptographic security nor a
formal lowering theorem.

The installed Program provider has sixteen verifier-fixed instruction fields and one prover-owned
count. It retains the complete decoded ROM, including unused entries, and pads with copies of the
first instruction. Empty inventories have an inert zero-count row. Physical table invariants and
Program balance authenticate counted fetches. Rust tests compare contiguous preprocessing and AIR
with SP1; separate tests cover the native model's sparse, unordered addresses. The additive
`ToClean.Air.MessageIndex` helper expresses first-match routing in Clean's existing witness IR;
its scheduler rechecks the complete payload. A scalable sparse index remains an upstream optimization.

The reviewed upgrade target is [SP1 v6.10.0](https://github.com/succinctlabs/sp1/releases/tag/v6.10.0).
The native resource profile (`FormalModel.Shard.nativeProfile` over numeric `ResourceLimits`) and
the full-word syscall-code decoding (`SyscallKind.decode?`) are independent of extraction. Cargo and the reviewed coverage record must agree with the release
revision in provenance.json. This is the only supported SP1 pin; old generated evidence is
historical rather than a second dependency.
Review loader byte preservation, host output behavior, instruction execution, verifier behavior
and table layouts separately; an unchanged instruction AIR does not imply unchanged system semantics.

The native loader derives `ProgramImage` from ELF bytes. The Rust comparisons use the
same files and check the entry PC, instruction encodings, initialized words, page flags
and SP1 heap note. Guest public-output bytes are separate from the executor's bounded
stdout/stderr display snapshots. `HINT_READ` always writes a final padded word, including for zero or word-aligned lengths;
ordinary memory-initialization events do not add an empty word. The released executor regressions
in `rust/sp1-comparison/tests/release_semantics.rs` check these byte boundaries and instruction
execution behavior, including `REMW(INT32_MIN, -1) = 0` after a nonzero remainder. Default Linux
x86 checks use the JIT and the mprotect build uses portable execution. Agreement with
the Rust parser and executor is tested on the shared fixtures.

Default SP1 verification accepts only exit zero. `Semantics.ReleasePolicy.acceptsExit` states this
separate release-facing policy; exported reference cases compare it with `StatusCode::ANY`.
Nonzero-HALT execution and native AIR tests remain valid operational checks. Experimental
acceptance is not enabled implicitly. VERIFY ignores its pointers in both minimal execution and
constrained replay, so the native host has no verification-buffer or proof-request machinery.

The migration must cover:

1. ADD, memory and DivRem pilots; fixed lookups, prover data/hints, the public verifier and sharing.
2. All supported instruction families and the complete installed native physical inventory.
3. Valid and malformed native/SP1 witnesses, tables, interactions, public values, padding and
   count bounds, with deterministic generation and locked Cargo checks in CI.
4. Explicit failures for unsupported layouts, native-only witness programs and legacy lookup forms.
5. Native-owned carrier types and semantic proofs, with independent Rust comparison adapters.

Clean's witness scheduler is not a proof of totality, final-data agreement or completeness.
Retain constructor correctness and distinguish computable code from noncomputable semantic replay.
A function being data-only does not by itself establish that it can be exported.

## Coverage and mprotect

The [coverage record](../rust/sp1-comparison/inventory/coverage.json) accounts for both released
configurations and the complete installed native inventory: tables/widths, export support,
comparison evidence, semantic proofs and deliberate differences. The audit checks actual Lean
components; Cargo separately checks the Rust snapshots against source. Native ROM/host strengthening
requires a restricted comparison domain, recorded with each group's limits.

Rust's mode-associated columns include zero-width supervisor fields and populated user/mprotect
fields. Both configurations have independently checked inventories, but compiling the same
supervisor tests under both features does not establish user/mprotect execution coverage.

Represent statically optional columns as a configuration-indexed fixed-width/zero-width carrier.
ProvableType requires an exact vector isomorphism: ordinary runtime Option is not automatically
such a carrier. Runtime optional values need an explicit tag/payload validity contract or an
appropriate CircuitType. Solving representation does not prove mprotect semantics.

Rust comparison, formally verified lowering and cryptographic soundness remain distinct
assurance claims. Retiring the old pipeline does not close the outstanding native assembly or
capstone obligations.
