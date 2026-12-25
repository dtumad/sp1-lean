module

public import SP1Clean.Export.WriteSourceProjection
public import SP1Clean.Soundness.HostObservedProducers
public import SP1Clean.Soundness.WriteSourcePulls
import SP1Clean.Soundness.WriteSourceActivity

/-! # Authentic Memory predecessors from the physical supervisor

Read-back publishers and the execution decoder see the same ordinary rows, with the same
incoming State and active Memory pulls. The identification uses the original physical arrays
for any final hint cursor and any host event tape.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteSourceRegistry

open Circuit Air.Flat Semantics Soundness Channels WriteProbe WriteProbe.AccessInventory

variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}

/-- Projecting to the original local core preserves all ordinary row cells, including
the padding rows of each individual component. -/
theorem ordinary_rows (w : EnsembleWitness (base image source target final)) :
    (LocalCore.instructionTables (HostObserved.coreWitness w)).map Table.table =
      InstructionChipId.all.map fun id => (raw w (.ordinary id)).table := by
  have block : ((w.tables.drop 7).take 25).map Table.table =
      InstructionChipId.all.map fun id => (raw w (.ordinary id)).table := by
    rw [ordinary_tables, List.map_map]
    rfl
  refine Eq.trans ?_ block
  have aligned := (LocalCore.instructionTables_aligned (HostObserved.coreWitness w)).length_eq.symm
  have enough := w.same_length.symm.trans (base_length ..)
  apply List.ext_getElem
  · simp only [List.length_map, aligned, supportedChips_length, List.length_take, List.length_drop, enough]
    decide
  intro i left right
  simp only [List.length_map, LocalCore.instructionTables, List.length_take, List.length_drop] at left right
  simp only [List.getElem_map, LocalCore.instructionTables, List.getElem_take, List.getElem_drop]
  exact HostObserved.core_rows_before_halt w ⟨7 + i, by omega⟩
    (by change 7 + i < _; omega) (by change 7 + i < w.tables.length; omega)

private theorem decode_list (ids : List InstructionChipId) (ts : List (Table SP1Field)) :
    decodeInstructionTables (ids.map supportedChipFor) ts =
      (ids.zip (ts.map Table.table)).flatMap (fun (id,cells) => cells.map fun row => ⟨supportedChipFor id,row⟩) := by
  induction ids generalizing ts with
  | nil => rfl
  | cons id ids ih =>
    cases ts with
    | nil => rfl
    | cons t ts => simp only [List.map_cons,List.zip_cons_cons,List.flatMap_cons,decodeInstructionTables,ih]

/-- The ordinary decoder reads every registered physical cell once in the same order.
The activity test still belongs to the consumer. -/
theorem decoded_ordinary_rows (w : EnsembleWitness (base image source target final)) :
    LocalCore.instructionRows (HostObserved.coreWitness w) =
      InstructionChipId.all.flatMap fun id => (raw w (.ordinary id)).table.map fun row => ⟨supportedChipFor id, row⟩ := by
  change decodeInstructionTables (InstructionChipId.all.map supportedChipFor)
    (LocalCore.instructionTables (HostObserved.coreWitness w)) = _
  rw [decode_list, ordinary_rows]
  have pair := List.zip_map' (l := InstructionChipId.all) (f := id) (g := fun id => (raw w (.ordinary id)).table)
  rw [List.map_id] at pair
  rw [pair, List.flatMap_map]
  rfl

/-- The local execution decoder retains ownership of its ordinary rows in the source registry. -/
theorem ordinary_origin (witness : EnsembleWitness (base image source target final))
    {row : DecodedInstructionRow SP1Prime}
    (member : row ∈ LocalCore.instructionRows (HostObserved.coreWitness witness)) :
    ∃ id, row.chip = supportedChipFor id ∧ row.physical ∈ (raw witness (.ordinary id)).table := by
  rw [decoded_ordinary_rows] at member
  obtain ⟨id, _, mapped⟩ := List.mem_flatMap.mp member
  obtain ⟨cells, physical, rfl⟩ := List.mem_map.mp mapped
  exact ⟨id, rfl, physical⟩

-- Use Clean’s field equality for the active-message filters.
attribute [local instance 2000] FiniteField.instDecidableEq

private theorem raw_pull {xs : List (TypedInteraction (memoryChannel (p := SP1Prime)))} {prior : MemoryMsg SP1Field}
    (pulled : prior ∈ consumedMessages xs) :
    memoryChannel.pulledIfValue 1 prior ∈ xs.map TypedInteraction.raw := by
  obtain ⟨i, used, rfl⟩ := List.mem_map.mp pulled
  obtain ⟨member, active⟩ := List.mem_filter.mp used
  obtain ⟨direction, weight⟩ := of_decide_eq_true active
  refine List.mem_map.mpr ⟨i, member, ?_⟩
  have msg := i.message_toElements
  have channel := i.channel_eq
  generalize i.message = value at msg ⊢
  change i.raw.mult = 1 at weight
  cases h : i.raw
  simp_all only [Channel.pulledIfValue]

private theorem protected_memory (id : InstructionChipId) :
    (original (p := SP1Prime) (.ordinary id)).operations.interactionsWith memoryChannel.toRaw =
      (supportedChipFor id).table.operations.interactionsWith memoryChannel.toRaw := by
  change (ProtectedOrdinaryReceipt.component id).operations.interactionsWith _ = _
  rw [ProtectedOrdinaryReceipt.interactions id _ (by intro eq; exact Bool.noConfusion (congrArg (fun c => c.name == "SP1Memory") eq)),
    ProtectedOrdinaryReceipt.provider_interactions id _ (by intro eq; exact Bool.noConfusion (congrArg (fun c => c.name == "SP1Memory") eq))]

/-- Evaluate the existing typed input projection on the actual source array. -/
local instance (id : InstructionChipId) : ProvableType (supportedChipFor (p := SP1Prime) id).kind.Inputs :=
  (supportedChipFor (p := SP1Prime) id).kind.provableInputs

/-- Evaluate the registered output of the same instruction circuit. -/
local instance (id : InstructionChipId) : ProvableType (supportedChipFor (p := SP1Prime) id).kind.Cols :=
  (supportedChipFor (p := SP1Prime) id).kind.provableCols

private theorem incoming_meaning {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (generation : WitnessGeneration.Generation SP1Field Input) (provider : GeneralFormalCircuit SP1Field Input Output)
    (locations : AccessSupply.Layout SP1Prime Input)
    (view : Input SP1Field → Output SP1Field → Trace.RowView SP1Field)
    (agrees : OrdinarySources.IncomingAgrees provider locations view) (env : Environment SP1Field) :
    let component : Component SP1Field := { circuit := provider, generation, Assumptions := provider.Assumptions }
    eval env (locations.incoming (varFromOffset Input 0)) =
      statePullOfView (view (component.rowInput env) (component.rowOutput env)) := by
  have result := agrees (varFromOffset Input 0) (size Input) env
  simpa only [Component.rowInput, Component.rowOutput, circuit_norm, eval_varFromOffset_valueFromOffset] using result

private theorem ordinary_upper (id : InstructionChipId) (data : ProverData SP1Field) (physical : Array SP1Field) :
    let state := statePullMessage ((supportedChipFor id).decodeRow data physical)
    upper (.ordinary id) (Environment.fromArray physical data) = (state.clk_high, state.clk_low) := by
  let chip := supportedChipFor (p := SP1Prime) id
  have same := incoming_meaning chip.generation chip.circuit (OrdinarySources.layout id) chip.kind.view
    (OrdinarySources.incoming_agrees id) (Environment.fromArray physical data)
  exact congrArg (fun s : StateMsg SP1Field => (s.clk_high, s.clk_low)) same

/-- A unit pull from any decoded ordinary row produces its private receipt on the same
physical cells at the original incoming State clock. -/
theorem ordinary_row_predecessor (id : InstructionChipId) (data : ProverData SP1Field) (cells : Array SP1Field)
    {prior : MemoryMsg SP1Field}
    (pulled : prior ∈ (⟨supportedChipFor id, cells⟩ : DecodedInstructionRow SP1Prime).consumedMemoryMessages data) :
    (1, AccessSupply.readback (statePullMessage ((supportedChipFor id).decodeRow data cells)) prior) ∈
      rowRecords (.ordinary id) (Environment.fromArray cells data) := by
  have seen := raw_pull pulled
  rw [DecodedInstructionRow.interactionsWith_raw] at seen
  have originalPull : memoryChannel.pulledIfValue 1 prior ∈ (original (.ordinary id)).operations.interactionValuesWith
      memoryChannel.toRaw (Environment.fromArray cells data) := by
    unfold Operations.interactionValuesWith
    rw [protected_memory]
    exact seen
  have included := ordinary_records_of_pull id _ 1 prior originalPull
  change (1, AccessSupply.atClock (upper (.ordinary id) (Environment.fromArray cells data)) _) ∈ _ at included
  rwa [ordinary_upper] at included

/-- Every active predecessor read by every ordinary execution row occurs in the registered
physical source tape with that row's exact incoming State clock and original Memory word. -/
theorem ordinary_predecessor (witness : EnsembleWitness (base image source target final))
    {row : DecodedInstructionRow SP1Prime}
    (member : row ∈ LocalCore.instructionRows (HostObserved.coreWitness witness))
    (data : ProverData SP1Field) {prior : MemoryMsg SP1Field} {time : ℕ}
    (pulled : (prior, time) ∈ (row.ordinaryRowFacts data).memPulls) :
    let state := (row.ordinaryRowFacts data).statePull
    time = Semantics.StateMsg.timeNat state ∧
      (1, AccessSupply.atClock (state.clk_high, state.clk_low) prior) ∈ records (raw witness) := by
  obtain ⟨id, chip, physical⟩ := ordinary_origin witness member
  obtain ⟨msg, took, same⟩ := List.mem_map.mp pulled
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  refine ⟨rfl, ?_⟩
  have seen := raw_pull took
  rw [row.interactionsWith_raw] at seen
  let table := raw witness (.ordinary id)
  have transport : row.chip.table.operations.interactionValuesWith memoryChannel.toRaw (row.environment data) =
      table.component.operations.interactionValuesWith memoryChannel.toRaw (table.environment row.physical) := by
    rw [chip, raw_registered]
    unfold Operations.interactionValuesWith
    rw [protected_memory]
    exact Operations.interactionValuesWith_congr rfl
  have receipt := records_of_pull (raw witness) (raw_registered witness) (.ordinary id) row.physical
    physical 1 msg (transport ▸ seen)
  change (_, AccessSupply.atClock (upper (.ordinary id) (Environment.fromArray row.physical table.data)) _) ∈ _ at receipt
  rw [ordinary_upper, ← chip, ← row.chip.decodeRow_setData data table.data] at receipt
  exact receipt

/-- The ordinary case of the CPU execution inventory uses the same physical supply at every
State cut, before or after the State ledger orders the event occurrences. -/
theorem execution_ordinary_predecessor (witness : EnsembleWitness (base image source target final))
    {row : DecodedInstructionRow SP1Prime}
    (member : NativeCore.ExecutionRow.instruction row ∈
      LocalCore.executionRows (HostObserved.coreWitness witness))
    (data : ProverData SP1Field) {prior : MemoryMsg SP1Field} {time : ℕ}
    (pulled : (prior, time) ∈ (row.ordinaryRowFacts data).memPulls) :
    let state := (row.ordinaryRowFacts data).statePull
    time = Semantics.StateMsg.timeNat state ∧
      (1, AccessSupply.atClock (state.clk_high, state.clk_low) prior) ∈ records (raw witness) := by
  apply ordinary_predecessor witness _ data pulled
  simp only [LocalCore.executionRows, List.mem_append, List.mem_map,
    NativeCore.ExecutionRow.instruction.injEq, reduceCtorEq, and_false, exists_false, or_false] at member
  obtain ⟨_, active, rfl⟩ := member
  exact (List.mem_filter.mp active).1

/-- Every supported positive receipt in this witness has unit multiplicity. Its activity
comes from the constraints of the original source table. -/
theorem positive_record_unit (witness : EnsembleWitness (base image source target final)) (checked : witness.Constraints)
    {gate : SP1Field} {receipt : Readback SP1Field} (physical : (gate, receipt) ∈ records (raw witness)) (positive : gate ≠ 0) : gate = 1 :=
  (records_binary (raw witness) (raw_registered witness) (fun tag => checked _ ((originalSlot image source target final tag).table_mem witness))
    _ physical).resolve_left positive

private theorem decoded_at (chips : List (SupportedChip SP1Prime)) (tables : List (Table SP1Field))
    (i : ℕ) (chip : i < chips.length) (table : i < tables.length) {cells : Array SP1Field}
    (present : cells ∈ tables[i].table) : ⟨chips[i], cells⟩ ∈ decodeInstructionTables chips tables := by
  induction chips generalizing tables i with
  | nil => simp at chip
  | cons head tail ih =>
    cases tables with
    | nil => simp at table
    | cons first rest =>
      cases i with
      | zero => exact List.mem_append_left _ (List.mem_map.mpr ⟨cells, present, rfl⟩)
      | succ i => exact List.mem_append_right _ (ih rest i (by simpa using chip) (by simpa using table) present)

private theorem source_row (witness : EnsembleWitness (base image source target final)) (id : InstructionChipId)
    {cells : Array SP1Field} (present : cells ∈ (raw witness (.ordinary id)).table) :
    (⟨supportedChipFor id, cells⟩ : DecodedInstructionRow SP1Prime) ∈
      LocalCore.instructionRows (HostObserved.coreWitness witness) := by
  let core := HostObserved.coreWitness witness
  let i := InstructionChipId.all.idxOf id
  have inside : i < 25 := List.idxOf_lt_length_iff.mpr (InstructionChipId.mem_all id)
  have hc := core.same_length.symm.trans (LocalCore.tables_length image source)
  have hw := witness.same_length.symm.trans (HostObserved.tables_length (image := image)
    (source := source) (target := target) (final := final))
  have bound : i < (LocalCore.instructionTables core).length := by simp [LocalCore.instructionTables, hc, inside]
  have physical : cells ∈ ((LocalCore.instructionTables core)[i]'bound).table := by
    simp only [LocalCore.instructionTables, List.getElem_take, List.getElem_drop]
    rw [HostObserved.core_rows_before_halt witness ⟨7 + i, by omega⟩ _ (by change 7 + i < witness.tables.length; omega)]
    exact present
  have decoded := decoded_at (supportedChips (p := SP1Prime)) (LocalCore.instructionTables core) i
    (by simpa only [supportedChips_length] using inside) bound physical
  simp only [supportedChips, List.getElem_map, i, List.getElem_idxOf] at decoded
  exact decoded

private theorem consumed_of_raw {xs : List (TypedInteraction (memoryChannel (p := SP1Prime)))} {prior : MemoryMsg SP1Field}
    (pulled : memoryChannel.pulledIfValue 1 prior ∈ xs.map TypedInteraction.raw) : prior ∈ consumedMessages xs := by
  obtain ⟨i, member, same⟩ := List.mem_map.mp pulled
  have typed : i = TypedInteraction.pulledIfValue memoryChannel 1 prior := TypedInteraction.raw_injective same
  subst i
  simpa only [TypedInteraction.pulledIfValue_message] using
    (TypedInteraction.message_mem_consumedMessages _ xs member ⟨rfl, rfl⟩)

/-- Every accepted ordinary source receipt identifies its original active CPU event and
one of that event's actual Memory predecessors at its incoming State clock. -/
theorem ordinary_event_of_origin (witness : EnsembleWitness (base image source target final))
    (checked : witness.Constraints) (id : InstructionChipId) (record : Readback SP1Field)
    (origin : Origin (raw witness) (.ordinary id) record) :
    let core := HostObserved.coreWitness witness
    ∃ row, NativeCore.ExecutionRow.instruction row ∈ LocalCore.executionRows core ∧
      ∃ prior time, (prior, time) ∈ (row.ordinaryRowFacts core.data).memPulls ∧
        let state := (row.ordinaryRowFacts core.data).statePull
        record = AccessSupply.atClock (state.clk_high, state.clk_low) prior := by
  intro core
  obtain ⟨cells, present, weight, prior, positive, pulled, same⟩ := origin
  let table := raw witness (.ordinary id)
  let row : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
  have inserted := records_of_pull (raw witness) (raw_registered witness) (.ordinary id) cells present weight prior pulled
  have unit := positive_record_unit witness checked inserted positive
  subst weight
  have decoded : row ∈ LocalCore.instructionRows core := source_row witness id present
  have original : table.component.operations.interactionValuesWith memoryChannel.toRaw (table.environment cells) =
      row.chip.table.operations.interactionValuesWith memoryChannel.toRaw (row.environment core.data) := by
    rw [raw_registered]
    unfold Operations.interactionValuesWith
    rw [protected_memory]
    exact Operations.interactionValuesWith_congr rfl
  change _ ∈ table.component.operations.interactionValuesWith _ (table.environment cells) at pulled
  rw [original, ← row.interactionsWith_raw] at pulled
  have took : prior ∈ row.consumedMemoryMessages core.data := consumed_of_raw pulled
  have coreChecked := HostLocalCore.localWitness_constraints _ (HostHintQueueBoundary.projected_constraints _
    (HostFinalMemory.baseWitness_constraints _ (HostObserved.baseWitness_constraints witness checked)))
  have enabled : (row.toChipRow core.data).is_real = 1 := by
    by_contra disabled
    have empty := row.paddingMemoryMessages_eq_nil core.data (core.tables.drop 7) decoded
      (LocalCore.instructionRows_constraints core coreChecked row decoded) disabled
    exact List.not_mem_nil (empty.2 ▸ took)
  have member : row ∈ LocalCore.activeInstructionRows core := by
    simpa only [LocalCore.activeInstructionRows, List.mem_filter, decide_eq_true_eq] using And.intro decoded enabled
  refine ⟨row, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f := NativeCore.ExecutionRow.instruction) member)),
    prior, _, List.mem_map.mpr ⟨prior, took, rfl⟩, ?_⟩
  change record = AccessSupply.atClock (upper (.ordinary id) (Environment.fromArray cells table.data)) prior at same
  rw [ordinary_upper, ← (supportedChipFor id).decodeRow_setData core.data table.data] at same
  exact same

end SP1Clean.Export.WriteSourceRegistry
