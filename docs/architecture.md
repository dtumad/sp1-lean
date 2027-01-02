# Architecture

The library separates execution meaning from circuit implementations, machine assembly and
backend integration. Specifications should be readable without unfolding witness generation,
and a chip should be understandable with its local correctness proofs.

## Choosing a Lean import

Use the smallest module that exports the declarations you need. The modules below
re-export their public interfaces. The [import check](../scripts/check_lean_default.py)
also follows imports used only by proofs and metaprograms.

| Import | Starting points |
|---|---|
| [`SP1Clean.Semantics`](../SP1Clean/Semantics.lean) | `SP1Clean.Semantics.ExecutionPath` and `SP1Clean.FormalModel.ElfBootClaim.Executes` |
| [`SP1Clean.Circuits`](../SP1Clean/Circuits.lean) | Instruction components and event encoders, such as `SP1Clean.AddChip.component` and `SP1Clean.AddChip.compiler` |
| [`SP1Clean.Machine`](../SP1Clean/Machine.lean) | `SP1Clean.Soundness.Shard.CompilerTarget` and the installed table builder `SP1Clean.TraceGen.InstalledInstructionTables.table` |
| [`SP1Clean.Export`](../SP1Clean/Export.lean) | `SP1Clean.Export.ElfBoot.compile?`, the [native realization](../SP1Clean/Export/NativeShardRealization.lean) and `SP1Clean.Export.lowerNativeAir` |
| [`BootTables.Public`](../backends/arklib/BootTables/Public.lean) | `Public.elf_executes_iff` for the release layout, with exact channel balance |
| [`BootTables`](../backends/arklib/BootTables.lean) | `Practical.Setup.same_tapes` for the two disclosure games and `executes_of_above` for execution |

The last two rows use the namespace `SP1Clean.Export.BootTables`. The
[example](../scripts/examples/BootRelease.lean) checks how the two results compose.
`SP1Clean.Circuits` is included in the default Lean build. The other imports
use the [generated RISC-V model](contributing.md#full-validation). For the standalone
counter and memory examples, use the [ArkLib package](machine-tables.md).

The native circuit reads [`SP1StateBoundary`](../SP1Clean/FormalModel/Contracts/StateBoundary.lean)
through the alias `SP1PublicIO`. The interval endpoints and commitment banks fit in
that type. The Semantics, Circuits and Machine entry points stay independent of the
[full Core record](../SP1Clean/FormalModel/Contracts/PublicValues.lean). Import
[`StockLedger`](../SP1Clean/FormalModel/Contracts/StockLedger.lean) to turn successful
execution, commitment and memory scans into a statement about the decoded records.

## Current ownership

| Area | Current source | Responsibility |
|---|---|---|
| Semantics | `SP1Clean/Semantics/`, `SP1Clean/Math/` | Pure contracts, arithmetic, official Sail adapters (`Sail/`), decoding (`ISA/`), complete execution and snapshots (`Execution/`, `Memory/`), host effects (`Host/`), resources and transition views |
| Contracts | `SP1Clean/Semantics/Specs/Chips/`, `SP1Clean/FormalModel/` | Instruction specifications, reader and operation contracts, relation and capstone targets |
| Circuits | `SP1Clean/Circuits/`, `SP1Clean/Native/`, `SP1Clean/Proofs/Chips/`, `SP1Clean/Proofs/Operations/` | Channel declarations (`Circuits/Channels/`), native columns/readers/gadgets/chips, witnesses and local soundness/completeness |
| Machine | `SP1Clean/Machine/`, `SP1Clean/Soundness/`, `SP1Clean/Proofs/Completeness/`, `SP1Clean/Alignment/` | Trace-level ledger (`Machine/Ledger/`), table identities, registration, assembly, grounding, Sail bridges and physical compiler |
| Export and comparison | `SP1Clean/Export/`, `SP1CleanTest/`, `rust/sp1-comparison/` | Production installed assembly and its public statement, Clean export fixtures, and independent released-SP1 comparisons |
| Upstream additions | `ToClean/`, `SP1ToMathlib/` | Reusable missing APIs in upstream namespaces, independent of SP1 |
| Tests | `SP1CleanTest/` | Executable examples, non-vacuity, adversarial witnesses and native computation |

## Following one instruction

The [ADD contract](../SP1Clean/Semantics/Specs/Chips/Add.lean) defines input
and output columns, verifier assumptions and the meaning of a row. Each of the
25 ordinary instruction families has a module here. Several reuse row types
from `Circuits/Types`. For Branch, JAL and JALR, construction also needs
facts about the concrete jump calculations. Those prover requirements live with
the witness code.

The [register input contracts](../SP1Clean/FormalModel/Contracts/RegisterInputs.lean)
and [event proofs](../SP1Clean/FormalModel/TraceGen/RegisterInputs.lean) cover ten
families. An ordinary ALU witness bounds all three prior clocks on a real row.
A shift only needs the prior clock of operand C for a register read. The proof
`WitnessAccess.shift` derives the shift requirements from the ordinary ALU
builder's guarantees, preserving the larger set of admissible shift inputs.

Each ordinary instruction family defines its flat `component` beside its circuit in
`Formal`. Its `Complete` module supplies the active and padding encoders through
[`TraceGen.InstructionCompiler`](../SP1Clean/FormalModel/TraceGen/InstructionCompiler.lean).
`InstructionCompiler.inputs_valid` proves the row premise of
[`Clean.Air.Flat.Table.build_valid`](../ToClean/Air/TableBuild.lean).

The [ADD bridge](../SP1Clean/Alignment/Chips/AddChip/Bridge.lean) only uses
the row contract and semantic definitions to identify the corresponding Sail step.
The [machine registry](../SP1Clean/Soundness/SupportedMachine.lean) pairs this
interpretation with the verified circuit.
Each [`ChipKind`](../SP1Clean/Soundness/ChipRow.lean) supplies a proof that a real row
satisfying its specification advances Sail under the chip's read and decode premises.
[Grounding](../SP1Clean/Alignment/Chips/AddChip/Grounding.lean) discharges those premises
from the authenticated machine. The [family contracts](../SP1Clean/Machine/Grounding/Contracts.lean)
lift local routing and clock facts to the witness. Keep instruction-specific claims about
registers, immediates and memory effects in the bridge.

The program counter, cumulative resources, shared host accumulator, hint peaks and
boundary payload use [the same installation interface](../ToClean/Air/StageProjection.lean).
Each names its new channels, changes publishers in place and appends tables silent on
the earlier channels. Projection restores the original public input, ordered ledgers
and exact prefix heights. The original tables must be lookup-free to recover their
constraints under the restored prover data. The shared accumulator composes both
publisher changes before reconstructing that data. Extending a witness and projecting
it back recovers the entire canonical witness.

The production backend entry point is `Export.lowerNativeAir`.

The current import rules are encoded in [layering.txt](../scripts/layering.txt);
[the layering guide](layering.md) describes their mechanical enforcement.
The core index is [SP1Clean/Core.lean](../SP1Clean/Core.lean); the full index is
[SP1Clean.lean](../SP1Clean.lean). Tests never feed production imports.

Execution memory retains newest-write history. The fixed RAM and ROM mask providers partition the
bounded address space into maximal constant-byte runs. A run can start only at the first byte, a
live byte, or the byte following one. Computing candidate boundaries from finite support covers
zero-filled gaps even in the 48-bit address space. Lean proves that any sound constant-interval
table covering every address needs at least this many rows. Clean pads the resulting inventory
to a power of two. Byte and word reads take only an address; their selected intervals and comparison
columns are internal witnesses generated through Clean's built-in IR. Word reads authenticate all
eight bytes and require the complete footprint to fit in native memory. Final RAM validation
takes the complete memory record directly, retaining its clock and value in the receipt ledger.

## Implementation boundaries

The entry points group code by purpose across the existing directories. Contracts stay
below implementations. Feature directories keep witness generation and local proofs
with each circuit. Machine grounding connects those proofs to the execution semantics.

The package sets `requiresModuleSystem` for every library and executable. Use
`public import` for a type or operation on the public interface, ordinary `import`
for implementation dependencies and `@[expose]` where callers need a definition to
reduce. Prefer a projection or an equation when a caller needs one fact about a
large computation. Tests use `meta import` for code that runs during elaboration.
The [assurance probes](assurance.md) inspect the full compiled environment, including
private dependencies.

The field and word zero tests, word equality and comparison gadgets illustrate this
split. `Semantics/Specs/` owns the inputs, semantic relations and result interpretations.
`Circuits/Gadgets/` owns the witnesses, circuits, structural assertion relations
and bundled proofs.

The unsigned comparison contract describes the selected limb and whole-word order. It also
preserves inactive-row certificates with a nonzero selector: the selected limb and all lower
limbs must agree. Equivalence with the AIR equations is proved inside the gadget; consumers
do not need those equations to interpret the result.

Signed comparison selects unsigned order with zero sign columns, or active signed order with
the operands' high bits recorded. The latter compares sign-biased words through the unsigned
contract. Its public result gives whole-word order and detects equality in either mode, so branch
decisions need no separate mode condition for equality. Padding retains the unsigned contract's
complete certificate domain.

Bitwise arithmetic, bus messages, byte predicates and channel declarations sit below
the gadgets. They are independent of Sail. Operation contracts depend only on word
arithmetic and native column types. Chip contracts compose the independent reader
and operation contracts. Import feature specifications directly.

The [DivRem chip](../SP1Clean/Semantics/Specs/Chips/DivRem.lean) combines its register
reader with the arithmetic relation in `Semantics/Specs/DivRem`, the pure RV64 functions in
`Semantics/ISA/RV64` and its native row in `Circuits/Types/DivRem`. Comparison and product-cluster
contracts live under `Circuits/Gadgets/DivRem`: they describe implementation evidence, including
the intermediate raw assertions, and are not dependencies of the public semantic contract.
The multiplication gadget takes the caller's result word and owns its selector-gated placement
checks. Mul and DivRem consume that bundled contract directly; no separate placement equations
are needed at the chip boundary. Disabled interactions retain the supplied result limbs.
Mul supplies its five opcode selectors as inputs and derives activity from their sum; it needs
no external selector hints or separate activity cell.
Its row types and basic evaluation lemmas live in `Circuits/Types/Mul`; the reader/ISA contract
lives in `Semantics/Specs/Chips/Mul`.
The multiplication gadget lives under `Circuits/Gadgets/Mul`, with arithmetic certificates, witness
construction and constraints below its bundled proofs. Its operand/result interpretation and the
safe byte-decomposition contract live under `Semantics/Specs`. The complete product certificate
and its semantic readout live in the arithmetic layer, so DivRem's product contract does not import
multiplication constraints, witness construction or bundled proofs. The certificate retains intermediate
witness and padding obligations; the semantic readout describes the selected product slice.

Bitwise byte and word gadgets share native columns in `Circuits/Types/Bitwise` and pure contracts
in `Semantics/Specs/BitwiseBytes` and `Semantics/Specs/Bitwise`. The word contract retains the complete
byte certificate and derives operand/result ranges and whole-word semantics. Its bundled gadget
requires a valid opcode and binary activity; byte lookups establish operand bounds on active rows.
Honest witness construction retains its bounded-input requirements. Byte decomposition is a pure
projection, with no separate empty assertion gadget. The whole-chip input and output types live
in `Circuits/Types/BitwiseChip`, with their public contract in `Semantics/Specs/Chips/Bitwise`.
Three explicit opcode selectors determine activity; Clean witnesses only the sixteen byte cells.
Ordinary table construction needs no per-row flag hints. The 51-cell physical row matches SP1's
supervisor layout after permuting inputs and witnesses. Rust tests compare those actual released rows
with native witnesses generated by Clean.

Lt likewise owns its row types in `Circuits/Types/LtChip` and its reader/ISA contract in
`Semantics/Specs/Chips/Lt`. Two explicit SLT/SLTU selectors determine activity; Clean witnesses
only the ten comparison cells. The resulting 44-cell row uses SP1's supervisor column layout.
Soundness still requires bounded operand words, and honest construction retains reader, clock
and timestamp obligations. Its table builder uses ordinary inputs with no selector hints.

ShiftLeft and ShiftRight own their row types in `Circuits/Types` and RV64 contracts in
`Semantics/Specs/Chips`. Their two/four explicit selectors determine activity; Clean generates
31/33 witnesses, giving SP1's 65/69-cell supervisor layouts. Zero inputs generate the required
nonzero padding powers. Ordinary table builders need no hints; bounded operands and reader/clock
obligations remain.

Branch owns its row types in `Circuits/Types/BranchChip` and its reader/RV64 contract in
`Semantics/Specs/Chips/Branch`. Six explicit selectors determine activity. Clean generates ten
comparison cells, the branch decision and three next-PC limbs, giving SP1's 45-cell supervisor
layout. Honest construction retains operand, reader, clock and target bounds; it derives the
decision's binary and semantic properties. All 25 instruction chips now use empty prover hints.
Providers may still require external witness data under their own contracts.

The instruction-event registry lives with semantic trace contracts, below physical assembly.
The [shard bookkeeping contract](../SP1Clean/FormalModel/ShardDynamic.lean) describes nextPC, retirement, interrupts and event-index observations for a finite execution. Soundness reads this contract from physical tables. The [semantic execution proof](../SP1Clean/FormalModel/ShardRetirement.lean) derives it from the Sail and host steps, and the observation constructor uses it to populate the outgoing terminal.
The complete snapshots and the immutable commitment statement determine the public header.
A running-to-stopped segment publishes the actual HALT argument. Identity segments publish zero
and preserve the incoming optional exit status in the complete host state. The execution proves
the public source, resource, Sail and commitment assertions for this header. Conversely, every
accepted 100-table witness determines exactly this header at arbitrary table heights. Its Exit
balance connects a nonzero public code to a physical syscall and the Sail step that parked the PC.
The checked
Sail frame covers the simulator counter, output and every register outside the native write footprint.

The mixed compiler threads each operand's previous Memory timestamp through one chronological
retirement pass. ECALL updates x5, x10 and x11. HINT_READ also posts every padded destination cell,
including the terminal word for empty and word-aligned hints. The same queue node and prior
frontier supply each word row and its actual pre- and post-write Sail values. The transfer and
RAM-write tables have independent padding and a closed signed transfer ledger.

The spatial compiler takes the public shard context and a finite event tape. For every
release-encodable execution in the fixed-provider preset, it returns the 123-table witness
accepted on that exact tape and its canonical header. The proof covers every physical
component and every registered channel at the returned witness's heights. The 125-table
compiler also authenticates both live HINT peaks and passes the tape checker with all 64
registered channels in bounds and balanced. Its soundness theorem identifies
the outstanding condition on the peak byte size of the complete execution boundary.
[Executable spatial compiler](../SP1Clean/Export/SparseSpatialCells.lean) ·
[Native completeness](../SP1Clean/Export/NativeShardCompleteness.lean) ·
[HINT peak soundness](../SP1Clean/Export/HintOccupancyCapstone.lean)

Complete API migrations replace old objects and all in-repository consumers. There is no external
compatibility requirement. Prefer one transition/trace, one interpretation/Realizes boundary,
one complete finite state with projections, and one typed physical inventory. Retain distinctions
that express different meanings: finite versus realized state, event versus physical row, semantic
limit versus witness capacity, and raw ledger versus a derived accounting view.

## Proof boundaries

A semantic `Spec` describes the intended relation; it does not repeat assertions. A bundled
Clean circuit is the compositional proof boundary. Parents invoke child `circuit` interfaces
rather than inline the implementation or reconstruct its soundness proof.

Channels carry actual field tuples and multiplicities. Global execution truth is derived from
raw constraints, complete balance, authenticated boundaries and ranked chronology; it is not
smuggled into a channel payload. Keep occurrence lists through transformations: equal keys do
not identify occurrences, and disabled interactions still affect characteristic bounds.

[TableExtension](../ToClean/Air/TableExtension.lean) tracks a contiguous block of physical
tables through a larger registry. The local assembly places Core after the three initial-memory
tables. Four protected stores preserve the old rows and add permission requests. The host
assembly widens the syscall row and projects its old columns. Each step proves which channels
retain the ordered list of occurrences. Composition adds the offsets and intersects those
channel sets. Prefix projection derives the original witness data from the retained cells.
The assembly proofs still have to account for any new providers, changed channels and
verifier interactions before they can transfer balance.

Direction and multiplicity are separate in Clean. Signed ledgers apply the direction to the field
count. A dedicated multiplicity input is a provider choice: demand generation can emit one row per
request, or reuse a row and accumulate its count when a counter is declared. Instruction activity
and ordered State/Memory transitions remain Boolean; aggregating their rows would discard the
per-step state and chronology. Fixed membership and Byte providers can share counted rows.
[DemandMultiplicity](../SP1CleanTest/Core/DemandMultiplicity.lean) exercises both upstream modes.

Clean's abstract balance relation supplies channel guarantees and Boolean occurrence matching.
The concrete LogUp statement additionally carries signed field-sum balance and authenticated table
heights, with the occurrence bound required to derive abstract balance. These are separate proof
obligations. No conversion may infer field-sum balance from abstract balance alone.

Source and target register/RAM authentication use separate fixed membership channels. Clean's
fixed-column programs own register rows and normalized sparse-memory intervals, including zero
gaps, eligibility and padding; only counts are prover-owned. Source RAM reads authenticate eight
bytes before emitting one Memory occurrence. Target reads retain the complete final receipt.
Global balance and fixed prefixes establish membership without caller-supplied provider validity.
Projected ledgers retain every fixed row, including unused intervals and zero-count padding.

The host grounding proofs use the typed receiver and source-resource inventory followed by an
arbitrary registered component block. Its static operations must discharge Byte requirements
and preserve the channels used to authenticate host, Memory and permission records. The four
target validators installed in the native assembly meet this contract. The grounding projection
derives its six hidden channels from the registered final-memory receipts and the outer
commitment, instruction-receipt and observation protocols. All verifier assertions carry a
single field element and remain visible by their arity. The observed assembly projects its
original rows through the 25 producer replacements. The verifier retains both observation
endpoints, and the source and target determine their payloads. The target comparison
(`HostFinalMemory.checkFinal_of_channels`) and commitment-statement authentication
(`CommitmentEnsemble.declared_member`) use their balance, which complete acceptance supplies.
Ordered source/final rows and target checks carry a separate Boolean activity column. Raw
constraints establish its binarity; balance matches only active records while keeping the full
weighted physical ledger and occurrence bound. Target-change selection remains separate from
row activity, so an unchanged live target still consumes its final receipt.

The six-call and seven-call host inventories share slot 65 for no-effect receipts. The production seven-call profile accepts ENTER with zero x5 and VERIFY with x5 equal to its full syscall code. Slot 65 has 19 columns. Its activity bit guards the full HostCall, code and return constraints, so three calls use four physical rows with three active pulls. Slot 64 needs at most one HALT row because a stopped state admits only an empty continuation. The released supervisor instruction table separately pads the entire syscall stream. Raw acceptance authenticates VERIFY in the same chronology as the other six calls. [Physical inventory](../SP1Clean/Export/InstalledFixedInventory.lean)

Each Clean table stores its evaluation data and a proof that its physical row count fits the
upstream `UInt64` index space. Ensemble construction makes every table's stored data agree with
the canonical data derived from the complete inventory. Generation inputs remain separate.
The semantic State and Memory inventories sit below physical assembly; the compiler derives
their row bounds from the existing shard limit. Generic constructors must account for capacity,
including fixed-table padding; they may not silently truncate, deduplicate or drop rows to fit.
Replacing stored data preserves decoded physical rows and literal interaction lists, but does
not establish agreement of data-dependent semantic predicates.

A projected witness derives canonical data from its retained physical rows. Prove row-layout,
lookup and channel-guarantee transport at the actual two data environments; dropping tables or
truncating rows does not preserve the complete data function. Public-verifier guarantees are
separate from physical-table constraints. Install public assertion checks after assembling the
complete inventory so their fresh channels account for every extension's traffic.

Semantic grounding takes its program and initial clock from the statement. Raw ensemble validity
binds the public input to that statement; the external Program-provider contract binds active rows
to its program. Canonical table data supplies the physical evaluation environment and does not
implicitly authenticate ROM, entry-point or clock metadata. The legacy program encoder remains
for generation inputs and fixtures until those consumers use semantic objects directly.

SP1 grounding needs an exhaustive ordered execution path. Clean verifier guarantees alone do
not supply it, so adopting VmTables is justified only when it removes the existing obligation.
Generalize authentication, ordering or resource arguments when a real consumer demonstrates
the abstraction.

Native readers and operations own their shared column types under `Circuits/Types`. The import gate
keeps pure contracts and native columns below circuit implementations.
Commitment semantics live in `Semantics/Execution/CommitmentStatement`. SP1 agreement is checked
independently in Rust.

## Upstream and generated boundaries

To* means “To Upstream”: additions belong in the namespace they would have upstream and state
the missing capability in their module documentation. SP1ToMathlib imports Mathlib; ToClean imports Clean and may use SP1ToMathlib and PolyFun. None imports SP1Clean.

Prefer additions over dependency forks. A fork is reserved for a required modification of a
canonical declaration that cannot be expressed at an extension layer. Its patch and exit remain
explicit. Built-in Clean export is the integration owner; thin SP1 adapters should not become
another emitter, expression IR, interpreter or scheduler.

Generated Sail output is owned by its pinned generator/runtime pair. Generated Rust AIR and
witness programs use the same Clean pin as their runtime backend. See [provenance](../scripts/provenance.json),
[export](export.md) and [assurance](assurance.md) for the distinct trust boundaries.
