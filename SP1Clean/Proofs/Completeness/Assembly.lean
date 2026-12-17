module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.Proofs.Completeness.Providers
public import SP1Clean.Soundness.EnsembleChannels
import SP1Clean.Soundness.EnsembleLookups
public import SP1Clean.FormalModel.TraceGen.Bump
public import SP1Clean.Proofs.Chips.SyscallInstrsChip.Witgen
public import SP1Clean.Circuits
public import ToClean.Air.EnsembleBuild
public import SP1Clean.Proofs.Chips.HaltChip.Witgen

/-! # Assembling a shard's physical AIR witness

The semantic trace selects events for 25 instruction tables and occurrences for 30 provider
and boundary tables. Their completeness theorems build the 55 physical tables in the ensemble's
registry order. Clean derives committed prover data from those tables; `generationData` and
`hint` are inputs to row generation, not an independently supplied commitment.

The inventory's constraints depend only on row cells and fixed lookups, so they hold at the
canonical committed data even when it differs from the generation input. Channel guarantees,
program bindings and agreement with a Sail execution remain separate obligations.

Instruction traces are unpadded; power-of-two padding of active tables remains a separate
obligation. Provider multiplicities remain explicit, preserving repeated keys, zero-count entries
and boolean memory selectors. The trace record lives beside the completeness proofs because its
provider occurrence types depend on chip input types.
-/

public section

/-! ## Completeness-side realizations of the neutral table identities

The Model-layer identity modules intentionally know nothing about trace-generation records.  This
higher layer supplies the dependent payload and validity families used by the generated witness.
-/

namespace SP1Clean.ProviderTableId

open SP1Clean.TraceGen

/-- Semantic occurrence type routed to one provider, boundary, or bump table. Reducible so a
`List id.Occurrence` is the concrete entry list at implicit transparency, where the closure
proofs' rewrites identify the two. -/
@[expose, reducible] def Occurrence : ProviderTableId → Type
  | .byte _ => ByteEntry
  | .range _ => RangeEntry
  | .program => RomEntry
  | .memoryInit => MemRecordEntry
  | .memoryFinalize => MemRecordEntry
  | .memoryBump => MemoryBumpEvent
  | .stateBump => StateBumpEvent
  -- The deterministic compiler emits no real halt rows yet; `Empty` makes that type-level (the
  -- 2.4b tranche replaces it with the semantic halt event). The halt table itself is never empty:
  -- `HaltChip.haltTraceInputs [] = [paddingInputs]`, whose `⟨0⟩` Exit push balances the verifier.
  | .halt => Empty
  -- The compiler emits no syscall rows yet either, but for a different reason than `halt`: the
  -- syscall table is genuinely *empty* rather than one padding row, because its Exit push is
  -- positively gated and needs no anti-gated companion to balance the verifier.
  | .syscallInstrs => Empty

/-- Side condition required by one provider table's trace builder. -/
@[expose] def Valid : (id : ProviderTableId) → id.Occurrence → Prop
  | .byte _, e => e.WellFormed
  | .range width, e => e.WellFormed width.val
  | .program, e => e.WellFormed
  | .memoryInit, e => e.WellFormedInit
  | .memoryFinalize, _ => True
  | .memoryBump, e => e.WellFormed
  | .stateBump, e => e.WellFormed
  | .halt, e => e.elim
  | .syscallInstrs, e => e.elim

end SP1Clean.ProviderTableId

namespace SP1Clean.Soundness

open Circuit
open Air.Flat (Component Table EnsembleWitness)
open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

/-- The instruction registry fixes the circuit and its event type together.
Each chip proves the active and padding contracts against its own circuit. -/
@[expose, reducible] def instructionCompiler : (id : InstructionChipId) →
    InstructionCompiler id.Valid (supportedChipFor (p := p) id).table.circuit.ProverAssumptions
  | .add => AddChip.compiler
  | .addi => AddiChip.compiler
  | .addw => AddwChip.compiler
  | .sub => SubChip.compiler
  | .subw => SubwChip.compiler
  | .bitwise => BitwiseChip.compiler
  | .lt => LtChip.compiler
  | .shiftLeft => ShiftLeftChip.compiler
  | .shiftRight => ShiftRightChip.compiler
  | .jal => JalChip.compiler
  | .jalr => JalrChip.compiler
  | .branch => BranchChip.compiler
  | .uType => UTypeChip.compiler
  | .loadByte => LoadByteChip.compiler
  | .loadHalf => LoadHalfChip.compiler
  | .loadWord => LoadWordChip.compiler
  | .loadDouble => LoadDoubleChip.compiler
  | .loadX0 => LoadX0Chip.compiler
  | .storeByte => StoreByteChip.compiler
  | .storeHalf => StoreHalfChip.compiler
  | .storeWord => StoreWordChip.compiler
  | .storeDouble => StoreDoubleChip.compiler
  | .mul => MulChip.compiler
  | .divRem => DivRemChip.compiler
  | .aluX0 => AluX0Chip.compiler

/-! ## The generated trace -/

/-- Semantic events and provider occurrences routed by the ensemble's two registries.
`generationData` and `hint` feed the table builders. `boundary` is the public verifier input;
committed data is derived from the resulting physical tables by `SupportedCoreTraceWitness.data`.
Whether these events form a Sail execution is stated separately by the completeness relation. -/
structure SupportedCoreTraceWitness (p : ℕ) [Fact p.Prime] [Fact (2 ^ 25 < p)] where
  instructionEvents : (id : InstructionChipId) → List id.Event
  providerOccurrences : (id : ProviderTableId) → List id.Occurrence
  /-- Physical instruction rows are representable by Clean's row index. -/
  instructionCapacity : ∀ id, (instructionEvents id).length ≤ UInt64.size
  /-- Physical provider occurrences are representable by Clean's row index. -/
  providerCapacity : ∀ id, (providerOccurrences id).length ≤ UInt64.size
  /-- Prover data supplied to the circuit witness builders. -/
  generationData : ProverData (ZMod p)
  hint : ProverHint (ZMod p)
  boundary : SP1PublicIO (ZMod p)

namespace SupportedCoreTraceWitness

variable (trace : SupportedCoreTraceWitness p)

/--
**A generated trace is well-formed** when every event or occurrence it emits satisfies the side
condition selected by the same registry identity — the exact premise of that table's
input compiler.

Nothing here is a range fact about a *witnessed* cell: those are the circuits' own business, and
witness generation supplies them. What a generator owes is that the semantic content it routed to
a table belongs there — an `AND` event to the bitwise chip, an aligned address to the word-load
chip, a byte-sized operand pair to a byte provider.
-/
structure WellFormed : Prop where
  instruction : ∀ id e, e ∈ trace.instructionEvents id → id.Valid e
  provider : ∀ id e, e ∈ trace.providerOccurrences id → id.Valid e
  boundary : trace.boundary.LimbBounds

/-! ## The 55 tables -/

/-- The shard's public boundary row, stored exactly as the verifier reads it. -/
@[expose] def publicValues : SP1PublicIO (ZMod p) := trace.boundary

/-- Semantic input rows indexed by the same registry that owns each physical circuit. -/
@[expose] def instructionInputsFor (id : InstructionChipId) : List ((supportedChipFor (p := p) id).table.Input (ZMod p)) :=
  (instructionCompiler (p := p) id).activeInputs (trace.instructionEvents id)

/-- An instruction bucket contributes exactly one physical input per semantic event. -/
theorem instructionInputsFor_length (id : InstructionChipId) :
    (trace.instructionInputsFor id).length = (trace.instructionEvents id).length :=
  (instructionCompiler (p := p) id).activeInputs_length _

/-- Input representability follows from the exact semantic occurrence bound. -/
theorem instructionInputsFor_capacity (id : InstructionChipId) :
    (trace.instructionInputsFor id).length ≤ UInt64.size := by
  rw [instructionInputsFor_length]
  exact trace.instructionCapacity id

/-- Pure arithmetic builders ignore the shared hint; the remaining builders use it. -/
@[expose] def instructionHintFor : InstructionChipId → ProverHint (ZMod p)
  | .bitwise | .lt | .shiftLeft | .shiftRight | .branch | .mul | .divRem => ProverHint.empty _
  | _ => trace.hint

/-- Initialize each instruction builder with its own actual input rows. -/
@[expose] def instructionDataFor (id : InstructionChipId) : ProverData (ZMod p) :=
  (supportedChipFor id).table.inputData (trace.instructionInputsFor id) trace.generationData

theorem instructionDataFor_consistent (id : InstructionChipId) :
    (trace.instructionDataFor id).tables (supportedChipFor (p := p) id).table.circuit.name
      (size (supportedChipFor (p := p) id).table.Input) = (trace.instructionInputsFor id |>.map toElements).toArray :=
  Component.inputData_consistent _ _ _

/-- Build each instruction table through the circuit-bearing registry and its indexed inputs. -/
@[expose] def instructionTableFor (id : InstructionChipId) : Table (ZMod p) :=
  Table.build (supportedChipFor id).table (trace.instructionInputsFor id)
    (trace.instructionDataFor id) (trace.instructionHintFor id) (trace.instructionInputsFor_capacity id)
    (by cases id <;> trivial) (trace.instructionDataFor_consistent id)

/-- The twenty-five built instruction tables, in the one physical order fixed by the neutral
instruction registry. -/
@[expose] def instructionTables : List (Table (ZMod p)) :=
  InstructionChipId.all.map trace.instructionTableFor

/-- Pointwise positional agreement between the completeness builder and the circuit-bearing
supported-machine registry. -/
@[simp] theorem instructionTableFor_component (id : InstructionChipId) :
    (trace.instructionTableFor id).component = (supportedChipFor (p := p) id).table := rfl

/-- All instruction tables are generated by the same builder from their own event buckets. -/
theorem instructionTableFor_valid (wf : trace.WellFormed) (id : InstructionChipId) :
    (trace.instructionTableFor id).Constraints ∧ (trace.instructionTableFor id).Guarantees :=
  Table.build_valid _ _ _ _ _ _ _
    ((instructionCompiler (p := p) id).activeInputs_valid (wf.instruction id) _ _)

/-- Constraint completeness at generation data, before the inventory derives shared data. -/
theorem instructionTableFor_constraints (wf : trace.WellFormed) (id : InstructionChipId) :
    (trace.instructionTableFor id).Constraints :=
  (trace.instructionTableFor_valid wf id).1

/-- The completeness registry projects to the soundness registry component for component. -/
theorem instructionTables_map_component :
    trace.instructionTables.map (·.component) = sp1Tables := by
  simp only [instructionTables, sp1Tables, supportedChips, List.map_map]
  exact List.map_congr_left fun id _ => trace.instructionTableFor_component id

/-- Constraint completeness lifted pointwise through the instruction registry. -/
theorem instructionTables_constraints (wf : trace.WellFormed) :
    ∀ table ∈ trace.instructionTables, table.Constraints := by
  intro table tableMem
  rw [instructionTables] at tableMem
  obtain ⟨id, _, rfl⟩ := List.mem_map.mp tableMem
  exact trace.instructionTableFor_constraints wf id

/-- Provider inputs use the same identities as the soundness component registry. -/
@[expose] def providerInputsFor : (id : ProviderTableId) →
    List ((Soundness.providerTableFor (p := p) id).Input (ZMod p))
  | .byte .u8Range => ByteChip.PairInputs.traceInputs (trace.providerOccurrences (.byte .u8Range))
  | .byte .msb => ByteChip.MSB.traceInputs (trace.providerOccurrences (.byte .msb))
  | .byte .andByte => ByteChip.PairInputs.traceInputs (trace.providerOccurrences (.byte .andByte))
  | .byte .orByte => ByteChip.PairInputs.traceInputs (trace.providerOccurrences (.byte .orByte))
  | .byte .xorByte => ByteChip.PairInputs.traceInputs (trace.providerOccurrences (.byte .xorByte))
  | .byte .ltu => ByteChip.PairInputs.traceInputs (trace.providerOccurrences (.byte .ltu))
  | .range width => RangeChip.traceInputs (trace.providerOccurrences (.range width))
  | .program => ProgramProviderChip.traceInputs (trace.providerOccurrences .program)
  | .memoryInit => MemoryProviderChip.traceInputs (trace.providerOccurrences .memoryInit)
  | .memoryFinalize => MemoryFinalizeChip.traceInputs (trace.providerOccurrences .memoryFinalize)
  | .memoryBump => memoryBumpTraceInputs (trace.providerOccurrences .memoryBump)
  | .stateBump => stateBumpTraceInputs (trace.providerOccurrences .stateBump)
  | .halt => HaltChip.haltTraceInputs (trace.providerOccurrences .halt)
  | .syscallInstrs => SyscallInstrsChip.syscallInstrsTraceInputs (trace.providerOccurrences .syscallInstrs)

/-- Provider height includes the ordinary compiler's one Halt padding row and empty syscall table. -/
@[expose] def providerHeight (id : ProviderTableId) : ℕ :=
  match id with
  | .halt => 1
  | .syscallInstrs => 0
  | _ => (trace.providerOccurrences id).length

/-- Input generation preserves occurrence counts, with the two explicit system-table shapes. -/
theorem providerInputsFor_length (id : ProviderTableId) :
    (trace.providerInputsFor id).length = trace.providerHeight id := by
  cases id with
  | byte provider => cases provider <;> exact List.length_map ..
  | range width => exact List.length_map ..
  | program => exact List.length_map ..
  | memoryInit => exact List.length_map ..
  | memoryFinalize => exact List.length_map ..
  | memoryBump => exact List.length_map ..
  | stateBump => exact List.length_map ..
  | halt =>
      change (HaltChip.haltTraceInputs (p := p) (trace.providerOccurrences .halt)).length = 1
      cases trace.providerOccurrences .halt with
      | nil => rfl
      | cons event _ => exact event.elim
  | syscallInstrs => rfl

/-- Occurrence capacity includes the fixed Halt padding row and empty syscall input. -/
theorem providerInputsFor_capacity (id : ProviderTableId) :
    (trace.providerInputsFor id).length ≤ UInt64.size := by
  rw [providerInputsFor_length]
  cases id <;> first
    | exact trace.providerCapacity _
    | exact Nat.zero_le _
    | exact Nat.le_of_lt (by decide : 1 < UInt64.size)

/-- Initialize each provider builder with its exact occurrence inputs, including padding. -/
@[expose] def providerDataFor (id : ProviderTableId) : ProverData (ZMod p) :=
  (Soundness.providerTableFor id).inputData (trace.providerInputsFor id) trace.generationData

theorem providerDataFor_consistent (id : ProviderTableId) :
    (trace.providerDataFor id).tables (Soundness.providerTableFor (p := p) id).circuit.name
      (size (Soundness.providerTableFor (p := p) id).Input) = (trace.providerInputsFor id |>.map toElements).toArray :=
  Component.inputData_consistent _ _ _

/-- Build a provider or boundary table through its registered circuit and semantic inputs. -/
@[expose] def providerTableFor (id : ProviderTableId) : Table (ZMod p) :=
  Table.build (Soundness.providerTableFor id) (trace.providerInputsFor id)
    (trace.providerDataFor id) trace.hint (trace.providerInputsFor_capacity id)
    (by cases id with
      | byte provider => cases provider <;> trivial
      | range _ | program | memoryInit | memoryFinalize | memoryBump | stateBump | halt | syscallInstrs => trivial)
    (trace.providerDataFor_consistent id)

/-- The range-provider segment in physical registry order. -/
@[expose] def rangeTables : List (Table (ZMod p)) :=
  RangeChip.allWidths.map fun width => trace.providerTableFor (.range width)

/-- The thirty built provider and boundary tables, in the one physical order fixed by the
neutral provider registry. -/
@[expose] def providerTables : List (Table (ZMod p)) :=
  ProviderTableId.all.map trace.providerTableFor

/-- Pointwise positional agreement between the completeness provider builder and the
circuit-bearing soundness registry. -/
@[simp] theorem providerTableFor_component (id : ProviderTableId) :
    (trace.providerTableFor id).component = Soundness.providerTableFor (p := p) id := rfl

/-- Pointwise provider-table completeness. This is the sole proof that dispatches on all provider
identities; list-level assembly below only reasons through `List.map`. -/
theorem providerTableFor_constraints (wf : trace.WellFormed) (id : ProviderTableId) :
    (trace.providerTableFor id).Constraints := by
  cases id with
  | byte provider =>
      cases provider with
      | u8Range =>
          exact ByteChip.U8Range.traceTable_constraints _ _ _
            (wf.provider (.byte .u8Range)) (trace.providerInputsFor_capacity (.byte .u8Range)) (trace.providerDataFor_consistent (.byte .u8Range))
      | msb => exact ByteChip.MSB.traceTable_constraints _ _ _ (wf.provider (.byte .msb)) (trace.providerInputsFor_capacity (.byte .msb)) (trace.providerDataFor_consistent (.byte .msb))
      | andByte =>
          exact ByteChip.AndByte.traceTable_constraints _ _ _
            (wf.provider (.byte .andByte)) (trace.providerInputsFor_capacity (.byte .andByte)) (trace.providerDataFor_consistent (.byte .andByte))
      | orByte =>
          exact ByteChip.OrByte.traceTable_constraints _ _ _ (wf.provider (.byte .orByte)) (trace.providerInputsFor_capacity (.byte .orByte)) (trace.providerDataFor_consistent (.byte .orByte))
      | xorByte =>
          exact ByteChip.XorByte.traceTable_constraints _ _ _
            (wf.provider (.byte .xorByte)) (trace.providerInputsFor_capacity (.byte .xorByte)) (trace.providerDataFor_consistent (.byte .xorByte))
      | ltu => exact ByteChip.Ltu.traceTable_constraints _ _ _ (wf.provider (.byte .ltu)) (trace.providerInputsFor_capacity (.byte .ltu)) (trace.providerDataFor_consistent (.byte .ltu))
  | range width =>
      exact RangeChip.traceTable_constraints width _ _ _
        (wf.provider (.range width)) (trace.providerInputsFor_capacity (.range width)) (trace.providerDataFor_consistent (.range width))
  | program =>
      exact ProgramProviderChip.traceTable_constraints _ _ _ (wf.provider .program) (trace.providerInputsFor_capacity .program) (trace.providerDataFor_consistent .program)
  | memoryInit =>
      exact MemoryProviderChip.traceTable_constraints _ _ _ (wf.provider .memoryInit) (trace.providerInputsFor_capacity .memoryInit) (trace.providerDataFor_consistent .memoryInit)
  | memoryFinalize => exact MemoryFinalizeChip.traceTable_constraints _ _ _ (trace.providerInputsFor_capacity .memoryFinalize) (trace.providerDataFor_consistent .memoryFinalize)
  | memoryBump =>
      exact MemoryBumpChip.traceTable_constraints _ _ _
        (memoryBumpTraceInputs_spec (wf.provider .memoryBump)) (trace.providerInputsFor_capacity .memoryBump) (trace.providerDataFor_consistent .memoryBump)
  | stateBump =>
      exact StateBumpChip.traceTable_constraints _ _ _
        (stateBumpTraceInputs_spec (wf.provider .stateBump)) (trace.providerInputsFor_capacity .stateBump) (trace.providerDataFor_consistent .stateBump)
  | halt =>
      exact HaltChip.traceTable_constraints _ _ _
        (HaltChip.haltTraceInputs_spec (trace.providerOccurrences .halt)) (trace.providerInputsFor_capacity .halt) (trace.providerDataFor_consistent .halt)
  | syscallInstrs =>
      exact SyscallInstrsChip.traceTable_constraints (trace.providerOccurrences .syscallInstrs) _ _
        (trace.providerDataFor_consistent .syscallInstrs)

/-- The full 55-table assembly is the instruction registry followed by the provider segment. -/
@[expose] def tables : List (Table (ZMod p)) :=
  trace.instructionTables ++ trace.providerTables

/-- Committed data is derived from complete physical table inputs, using Clean's canonical map. -/
@[expose] def data : ProverData (ZMod p) := Air.Flat.deriveProverData trace.tables (toElements trace.publicValues).toArray

/-- The provider segment projects to the ensemble's provider components in physical order. -/
theorem providerTables_map_component :
    trace.providerTables.map (·.component) = sp1ProviderTables := by
  simp only [providerTables, sp1ProviderTables, List.map_map]
  exact List.map_congr_left fun id _ => trace.providerTableFor_component id

/-- Every well-formed provider occurrence segment builds constraint-satisfying tables. -/
theorem providerTables_constraints (wf : trace.WellFormed) :
    ∀ table ∈ trace.providerTables, table.Constraints := by
  intro table tableMem
  rw [providerTables] at tableMem
  obtain ⟨id, _, rfl⟩ := List.mem_map.mp tableMem
  exact trace.providerTableFor_constraints wf id

/-- **The assembled tables are the ensemble's tables**, component for component and in order. One
`rfl`: every completeness-side `component` is by definition the wrapper `sp1Tables` /
`sp1ProviderTables` build, and `Table.build` record the component they were
given. -/
theorem tables_map_component :
    (trace.tables.map (·.component)) = (sp1Ensemble (p := p)).tables := by
  rw [tables, List.map_append, instructionTables_map_component,
    providerTables_map_component, sp1Ensemble_tables]

/-! ## The assembled witness -/

/-- The physical tables in registry order and the public verifier input. -/
@[expose] def witness : EnsembleWitness (sp1Ensemble (p := p)) :=
  EnsembleWitness.ofTables _ trace.tables trace.publicValues trace.tables_map_component

@[simp] theorem witness_publicInput : trace.witness.publicInput = trace.publicValues := rfl
@[simp] theorem witness_data : trace.witness.data = trace.data :=
  EnsembleWitness.ofTables_data _ _ _ _
@[simp] theorem witness_tables :
    trace.witness.tables = Air.Flat.withDerivedData trace.tables
      (by simpa only [← trace.tables_map_component, List.map_map, Function.comp_def] using (sp1Ensemble (p := p)).unique_names)
      (toElements trace.publicValues).toArray := rfl

/-! ## Constraints -/

/-- **The compiler's syscall table has no rows**, in the positional shape the two non-core buses'
silence lemmas ask for. `syscallInstrsTraceInputs` is `[]` by construction (`List Empty` in, empty
list out), so this is a property of *this compiler's trace* rather than of the chip — the chip
genuinely speaks on seven buses. It is exactly what stops holding when the compiler learns to emit
syscall rows. -/
theorem witness_syscallTable_nil :
    ∀ t : Air.Flat.Table (ZMod p),
      trace.witness.tables[syscallTablePosition]? = some t → t.table = [] := by
  intro t ht
  have hpos : (trace.witness.tables[syscallTablePosition]?).map (·.table) = some [] := by
    rw [← List.getElem?_map, witness_tables, Air.Flat.withDerivedData_map_table]
    rfl
  rw [ht] at hpos
  exact Option.some.inj hpos

/-- Every generated row satisfies the physical constraints at the data derived from all tables.
The public verifier's assertions are channel obligations, proved separately from this theorem. -/
theorem witness_constraints (wf : trace.WellFormed) : trace.witness.Constraints := by
  intro table member row rowMem
  have componentMem :=
    EnsembleWitness.component_mem_tables_of_mem (witness := trace.witness) member
  rw [witness_tables, Air.Flat.withDerivedData] at member
  obtain ⟨⟨built, builtMem⟩, _, rfl⟩ := List.mem_map.mp member
  apply sp1Ensemble_lookupFree.constraintsHold_setData componentMem (data := built.data)
  rw [tables] at builtMem
  rcases List.mem_append.mp builtMem with instructionMem | providerMem
  · exact trace.instructionTables_constraints wf built instructionMem row rowMem
  · exact trace.providerTables_constraints wf built providerMem row rowMem

end SupportedCoreTraceWitness

end SP1Clean.Soundness
