import SP1Clean.Soundness.HostTableRegistry

/-! # Commitment histories in the installed local machine

The selected eight slot tables and their terminal are read from the actual mixed witness.
All other physical contributions on that bank's private channel are excluded by circuit
metadata. Verifier-owned endpoints therefore let the existing bank history theorem apply
without an auxiliary balance, provider, or semantic boundary premise.
-/

namespace SP1Clean.Soundness.HostHintReadBanks

open Circuit Air.Flat Semantics HostHintReadLocal HostHintReadHandoff HostCommitBank

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]
variable {extra : List (Component (ZMod p))}

local instance bankLimbBound : Fact (2 ^ 17 < p) := ⟨by have := Fact.out (p := 2 ^ 25 < p); omega⟩

variable {image : ProgramImage} {source : ExecutionSnapshot} {final : HostHintQueue.State (ZMod p)}
  {bankFinal : HostState} {channels : List (RawChannel (ZMod p))}

variable [sourceRegistration : HostFinalMemory.Registration image source extra HostCallReceivers.available
    (HostHintReadLocal.sourceResources source.host.io.hints) channels]
  {sourceNames : HostFinalMemory.UniqueNames image source extra HostCallReceivers.available
    (HostHintReadLocal.sourceResources source.host.io.hints)}

private def start (deferred : Bool) : ℕ := if deferred then 11 else 3
private def gap (deferred : Bool) : ℕ := if deferred then 7 else 14

private def selected {α : Type*} (deferred : Bool) (tables : List α) : List α :=
  (tables.drop (start deferred)).take 8 ++
    (tables.drop (start deferred + 8 + gap deferred)).take 1

private def outside {α : Type*} (deferred : Bool) (tables : List α) : List α :=
  tables.take (start deferred) ++ (tables.drop (start deferred + 8)).take (gap deferred) ++
    tables.drop (start deferred + 8 + gap deferred + 1)

/-- The physical COMMIT or deferred tables, followed by that bank's physical terminal. -/
def bankTables (deferred : Bool) (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames) : List (Table (ZMod p)) :=
  indices.map fun index =>
    (HostTableRegistry.installedBankSlot image source final bankFinal extra channels deferred index).table witness

private theorem auxiliary_length
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames) :
    (witness.tables.drop 63).length = 31 + extra.length := by
  have size := congrArg List.length (HostTableRegistry.auxiliary_components witness)
  simp only [List.length_map] at size
  exact size.trans (HostTableRegistry.auxiliary_length _ _)

private theorem slice_eq_ofFn {α : Type*} (rows : List α) (offset count : ℕ)
    (bound : offset + count ≤ rows.length) :
    (rows.drop offset).take count =
      List.ofFn (fun index : Fin count => rows[offset + index.val]'(by have := index.isLt; omega)) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro index left right
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

/-- The registered references select exactly the retained receiver/terminal inventory. -/
private theorem bankTables_eq (deferred : Bool)
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames) :
    bankTables deferred witness = selected deferred (witness.tables.drop 63) := by
  have size := auxiliary_length witness
  simp only [bankTables, indices, List.map_append, List.map_map, List.map_cons, List.map_nil,
    Function.comp_def, TableSlot.table, HostTableRegistry.installedBankSlot_index]
  rw [← List.ofFn_eq_map]
  cases deferred <;>
    simp only [selected, start, gap, Bool.false_eq_true, ite_false, ite_true, Nat.reduceAdd] <;>
    rw [slice_eq_ofFn _ _ 8 (by omega), slice_eq_ofFn _ _ 1 (by omega)] <;>
    simp only [List.ofFn_succ, List.ofFn_zero, List.getElem_drop, HostTableRegistry.bankPosition,
      Bool.false_eq_true, ite_false, ite_true, Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.reduceAdd,
      Nat.add_assoc]

/-- The original physical receiver prefix is retained under verifier projection. -/
theorem receiver_tables
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames) :
    HostLocalHandoff.receiverTables (HostHintQueueBoundary.projected witness) =
      (witness.tables.drop 63).take 21 := by
  change ((HostHintQueueBoundary.projected witness).tables.drop 63).take 21 = _
  rw [HostHintQueueBoundary.projected_drop witness 63 (by decide)]

private theorem read_calls (deferred : Bool) (slots : List (Fin 8))
    (tables terminal : List (Table (ZMod p))) (size : slots.length = tables.length) :
    (TransitionView.readIndexedActiveRows (slots.map some ++ [none]) (view deferred) (tables ++ terminal)).filterMap call? =
      ReceiverView.messages (slots.map (HostCallReceivers.commit deferred)) tables := by
  induction slots generalizing tables with
  | nil =>
      have empty : tables = [] := List.length_eq_zero_iff.mp size.symm
      subst tables
      cases terminal <;> simp [TransitionView.readIndexedActiveRows, TransitionView.readIndexedRows, call?, ReceiverView.messages]
  | cons slot slots ih =>
      cases tables with
      | nil => simp at size
      | cons table tables =>
          simp only [List.map_cons, List.cons_append, TransitionView.readIndexedActiveRows, TransitionView.readIndexedRows,
            List.zip_cons_cons, List.flatMap_cons, List.filter_append, List.filterMap_append] at ih ⊢
          rw [ReceiverView.messages_cons, ih tables (by simpa using size)]
          simp only [List.filter_map, List.filterMap_map, Function.comp_def, call?, Option.map_some,
            List.filterMap_eq_map', ReceiverView.tableMessages, HostCallReceivers.commit_message,
            view, HostCommitHistory.view_activity, HostCallReceivers.commit_activity]

/-- Erasing the bank terminal leaves precisely its eight physical handler tables. -/
theorem calls_eq_slot_tables (deferred : Bool)
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames) :
    (TransitionView.readIndexedActiveRows indices (view deferred) (bankTables deferred witness)).filterMap call? =
      ReceiverView.messages (List.ofFn fun slot => HostCallReceivers.commit deferred slot)
        (((HostLocalHandoff.receiverTables (HostHintQueueBoundary.projected witness)).drop
          (if deferred then 11 else 3)).take 8) := by
  have size := auxiliary_length witness
  have slotsSize : (List.finRange 8).length =
      (((witness.tables.drop 63).drop (start deferred)).take 8).length := by
    simp only [List.length_drop] at size
    cases deferred <;> simp [start, List.length_take, List.length_drop] <;> omega
  have read := read_calls deferred (List.finRange 8)
    (((witness.tables.drop 63).drop (start deferred)).take 8)
    (((witness.tables.drop 63).drop (start deferred + 8 + gap deferred)).take 1) slotsSize
  rw [receiver_tables]
  simp only [List.drop_take, List.take_take]
  cases deferred <;> simpa only [bankTables_eq, selected, start, indices, Bool.false_eq_true,
    ite_false, ite_true, Nat.reduceSub, min_eq_left (by decide : 8 ≤ 18),
    min_eq_left (by decide : 8 ≤ 10), List.ofFn_eq_map] using read

theorem tables_aligned (deferred : Bool)
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames) :
    List.Forall₂ (fun index table => (view deferred index).component = table.component)
      indices (bankTables deferred witness) := by
  have mapped : (bankTables deferred witness).map (·.component) =
      indices.map (fun index => (view deferred index).component) := by
    simp only [bankTables, List.map_map, Function.comp_def, TableSlot.table_component]
  have aligned : List.Forall₂ (· = ·)
      (indices.map fun index => (view (p := p) deferred index).component)
      ((bankTables deferred witness).map (·.component)) := by
    rw [List.forall₂_eq_eq_eq, mapped]
  simpa only [List.forall₂_map_left_iff, List.forall₂_map_right_iff] using aligned

private theorem bank_mem (deferred : Bool)
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames)
    (table : Table (ZMod p)) (member : table ∈ bankTables deferred witness) :
    table ∈ (HostHintQueueBoundary.projected witness).tables := by
  have within : table ∈ witness.tables.drop 63 := by
    rw [bankTables_eq] at member
    rcases List.mem_append.mp member with member | member <;>
      exact List.mem_of_mem_drop (List.mem_of_mem_take member)
  apply List.mem_of_mem_drop (i := 63)
  rw [HostHintQueueBoundary.projected_drop witness 63 (by decide)]
  exact within

private theorem flatMap_selected {α β : Type*} (deferred : Bool) (tables : List α) (f : α → List β)
    (silent : ∀ item ∈ outside deferred tables, f item = []) :
    tables.flatMap f = (selected deferred tables).flatMap f := by
  have first := congrArg (List.flatMap f) (List.take_append_drop (start deferred) tables).symm
  have slots := congrArg (List.flatMap f) (List.take_append_drop 8 (tables.drop (start deferred))).symm
  have middle := congrArg (List.flatMap f)
    (List.take_append_drop (gap deferred) (tables.drop (start deferred + 8))).symm
  have terminal := congrArg (List.flatMap f)
    (List.take_append_drop 1 (tables.drop (start deferred + 8 + gap deferred))).symm
  have empty : (outside deferred tables).flatMap f = [] := List.flatMap_eq_nil_iff.mpr silent
  simp only [outside, List.flatMap_append, List.append_eq_nil_iff] at empty
  simp only [List.flatMap_append, List.drop_drop] at first slots middle terminal
  rw [first, slots, middle, terminal, empty.1.1, empty.1.2, empty.2]
  simp only [selected, List.flatMap_append, List.nil_append, List.append_nil]

private theorem map_outside {α β : Type*} (f : α → β) (deferred : Bool) (tables : List α) :
    (outside deferred tables).map f = outside deferred (tables.map f) := by
  simp only [outside, List.map_append, List.map_take, List.map_drop]

private theorem outside_extend (deferred : Bool) (hints : List Bytes) (extra : List (Component (ZMod p))) :
    outside deferred (HostTableRegistry.auxiliary hints extra) =
      outside deferred (HostTableRegistry.auxiliary hints []) ++ extra := by
  cases deferred <;> rfl

variable [GroundingResources extra]

private theorem outside_quiet (deferred : Bool) (hints : List Bytes) :
    ChannelSilent (outside deferred (HostTableRegistry.auxiliary hints extra))
      (HostCommitChip.stateChannel deferred).toRaw = true := by
  rw [outside_extend, ChannelSilent, List.all_append, Bool.and_eq_true_iff]
  constructor
  · cases deferred <;> rfl
  · apply GroundingResources.quiet (extra := extra)
    cases deferred <;> simp [groundingChannels]

private theorem auxiliary_flatMap (deferred : Bool) (hints : List Bytes)
    (tables : List (Table (ZMod p))) (components : tables.map (·.component) = HostTableRegistry.auxiliary hints extra) :
    tables.flatMap (·.interactionsWith (HostCommitChip.stateChannel deferred).toRaw) =
      (selected deferred tables).flatMap (·.interactionsWith (HostCommitChip.stateChannel deferred).toRaw) := by
  apply flatMap_selected
  intro table member
  apply Table.interactionsWith_nil_of_channel_not_mem
  have mapped := List.mem_map_of_mem (f := fun table : Table (ZMod p) => table.component) member
  rw [map_outside, components] at mapped
  have absent := List.all_eq_true.mp (outside_quiet (extra := extra) deferred hints) table.component mapped
  intro used
  rw [List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)] at absent
  contradiction

private theorem auxiliary_interactions (deferred : Bool)
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames) :
    (witness.tables.drop 63).flatMap (·.interactionsWith (HostCommitChip.stateChannel deferred).toRaw) =
      (bankTables deferred witness).flatMap (·.interactionsWith (HostCommitChip.stateChannel deferred).toRaw) := by
  rw [bankTables_eq deferred witness]
  exact auxiliary_flatMap deferred source.host.io.hints _ (HostTableRegistry.auxiliary_components witness)

private theorem bank_fresh (deferred : Bool) :
    (HostCommitChip.stateChannel deferred).toRaw ∉
      (LocalCore.baseEnsemble (p := p) image source).channels :=
  LocalCore.not_mem_baseEnsemble_channels (by
    cases deferred <;> simp [LocalCore.baseChannelNames, HostCommitChip.stateChannel, Channel.toRaw])

private theorem wrapper_bank_silent (deferred : Bool) :
    (HostCommitChip.stateChannel deferred).toRaw ∉ (HostCallLedger.producer (p := p)).circuit.channels := by
  intro used
  have present := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)
  cases deferred <;> change false = true at present <;> exact Bool.noConfusion present

/-- The complete bank ledger retains physical rows and the verifier's two endpoint occurrences. -/
theorem interactions (deferred : Bool)
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames) :
    (witness.interactionsWith (HostCommitChip.stateChannel deferred).toRaw).Perm
      ([(HostCommitChip.stateChannel deferred).pushedValue
          (HostCommitBoundary.start (HostCommitEnsemble.sourceValues deferred source.host)),
        (HostCommitChip.stateChannel deferred).pulledValue
          (HostCommitBoundary.final (HostCommitEnsemble.sourceValues deferred bankFinal))] ++
        (bankTables deferred witness).flatMap
          (·.interactionsWith (HostCommitChip.stateChannel deferred).toRaw)) := by
  have wrapper : (HostLocalCore.hostCallTable (HostHintQueueBoundary.projected witness)).interactionsWith
      (HostCommitChip.stateChannel deferred).toRaw = [] := by
    apply Table.interactionsWith_nil_of_channel_not_mem
    rw [HostLocalCore.hostCallTable_component]
    exact wrapper_bank_silent deferred
  have split := HostLocalCore.interactions_split_new (HostHintQueueBoundary.projected witness)
    (HostCommitChip.stateChannel deferred).toRaw (by
      exact sourceRegistration.boundary (by cases deferred <;> simp)) (bank_fresh deferred)
    (by cases deferred <;> simp [HostCommitChip.stateChannel, WritePermissionProvider.channel, Channel.toRaw])
    (by cases deferred <;> simp [HostCommitChip.stateChannel, StaticTable.channel, ProgramImage.writePermissionTable, StaticTable.ofRows, Channel.toRaw])
  rw [wrapper, List.nil_append] at split
  have tail : HostLocalCore.auxiliaryTables (HostHintQueueBoundary.projected witness) =
      witness.tables.drop 63 := HostHintQueueBoundary.projected_drop witness 63 (by decide)
  rw [tail, auxiliary_interactions] at split
  have ledger := HostHintQueueBoundary.interactions_split witness (HostCommitChip.stateChannel deferred).toRaw
    (List.mem_append_left _ (sourceRegistration.boundary (by cases deferred <;> simp)))
  rw [split, ClosedVerifier.interactionsWith, ClosedVerifier.operations, HostBoundary.closed_main,
    HostBoundary.bank_values] at ledger
  exact ledger.trans (List.perm_append_comm ..)

/-- Both bank endpoints and every local specification follow from the complete mixed AIR.
The fold here contains the selected bank's calls; `HostBankCPUReplay` supplies CPU-order agreement. -/
theorem ordered_history (deferred : Bool)
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames)
    (constraints : witness.Constraints)
    (bytes : ∀ t ∈ (HostHintQueueBoundary.projected witness).tables, t.ChannelGuarantees Channels.byteChannel.toRaw)
    (funded : witness.BalancedChannel (HostCommitChip.stateChannel deferred).toRaw)
    (policy : HostPolicy) (characteristic : policy.characteristic = p) (context : HostReadContext) :
    ∃ path : List (Row (p := p)),
      path.Perm (TransitionView.readIndexedActiveRows indices (view deferred) (bankTables deferred witness)) ∧
      Multiset.Walk.IsWalk (edge deferred)
        (HostCommitBoundary.start (HostCommitEnsemble.sourceValues deferred source.host))
        (HostCommitBoundary.final (HostCommitEnsemble.sourceValues deferred bankFinal)) path ∧
      path.foldlM (execute deferred policy context) source.host =
        some ((HostCommitBoundary.final (HostCommitEnsemble.sourceValues (p := p) deferred bankFinal)).apply deferred source.host) := by
  have checked := HostHintQueueBoundary.projected_constraints witness constraints
  have physical (table : Table (ZMod p)) (member : table ∈ bankTables deferred witness) :
      table ∈ (HostHintQueueBoundary.projected witness).tables := bank_mem deferred witness table member
  have bank := BalancedInteractions.of_perm funded (interactions deferred witness)
  have history := HostCommitBank.ordered_history deferred (bankTables deferred witness)
    (HostCommitEnsemble.sourceValues deferred source.host) (HostCommitEnsemble.sourceValues deferred bankFinal)
    (tables_aligned deferred witness) (fun table member => checked table (physical table member))
    (fun table member => bytes table (physical table member)) bank policy characteristic context source.host
  simpa only [HostCommitEnsemble.source_apply] using history

/-- The actual bank calls, in strict clock order, execute from the source bank to its committed
final words. Only the administrative terminal is erased. `HostBankCPUReplay` connects this fold
to the CPU tape; neither a call-order premise nor a local specification is supplied here. -/
theorem ordered_calls_of_channels (deferred : Bool)
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames)
    (constraints : witness.Constraints)
    (bytes : ∀ t ∈ (HostHintQueueBoundary.projected witness).tables, t.ChannelGuarantees Channels.byteChannel.toRaw)
    (funded : witness.BalancedChannel (HostCommitChip.stateChannel deferred).toRaw)
    (policy : HostPolicy) (characteristic : policy.characteristic = p) (context : HostReadContext) :
    ∃ calls : List (HostCallChip.Message (ZMod p)),
      calls.Perm ((TransitionView.readIndexedActiveRows indices (view deferred) (bankTables deferred witness)).filterMap call?) ∧
      (calls.map fun call => Semantics.clkNat call.clk_high call.clk_low).Pairwise (· < ·) ∧
      calls.foldlM (executeCall deferred policy context) source.host =
        some ((HostCommitBoundary.final (HostCommitEnsemble.sourceValues (p := p) deferred bankFinal)).apply
          deferred source.host) := by
  obtain ⟨path, perm, walk, executed⟩ :=
    ordered_history deferred witness constraints bytes funded policy characteristic context
  have checked := HostHintQueueBoundary.projected_constraints witness constraints
  have physical (table : Table (ZMod p)) (member : table ∈ bankTables deferred witness) :
      table ∈ (HostHintQueueBoundary.projected witness).tables := bank_mem deferred witness table member
  have specs := rows_spec_of_byte deferred (bankTables deferred witness)
    (tables_aligned deferred witness) (fun table member => checked table (physical table member))
    (fun table member => bytes table (physical table member))
  refine ⟨path.filterMap call?, perm.filterMap call?,
    calls_pairwise deferred walk (fun row member => specs row (perm.mem_iff.mp member)), ?_⟩
  rw [fold_calls, executed]

/-- Complete source-hint registry funding specializes the bank history to the original host assembly. -/
theorem ordered_calls (deferred : Bool)
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames)
    (constraints : witness.Constraints) (balanced : HostHintQueueBoundary.Balanced witness)
    (policy : HostPolicy) (characteristic : policy.characteristic = p) (context : HostReadContext) :
    ∃ calls : List (HostCallChip.Message (ZMod p)),
      calls.Perm ((TransitionView.readIndexedActiveRows indices (view deferred) (bankTables deferred witness)).filterMap call?) ∧
      (calls.map fun call => Semantics.clkNat call.clk_high call.clk_low).Pairwise (· < ·) ∧
      calls.foldlM (executeCall deferred policy context) source.host =
        some ((HostCommitBoundary.final (HostCommitEnsemble.sourceValues (p := p) deferred bankFinal)).apply
          deferred source.host) := by
  have member : (HostCommitChip.stateChannel deferred).toRaw ∈
      (HostHintQueueBoundary.ensemble image source final bankFinal HostCallReceivers.available
        (sourceResources source.host.io.hints ++ extra) channels
        sourceNames sourceRegistration.unique sourceRegistration.tables sourceRegistration.boundary).channels := by
    exact List.mem_append_left _ (List.mem_append_left _ (sourceRegistration.boundary (by cases deferred <;> simp)))
  exact ordered_calls_of_channels deferred witness constraints
    (byte_guarantees (HostHintQueueBoundary.projected witness) (GroundingResources.sourceInterface source.host.io.hints extra)
      (HostHintQueueBoundary.projected_constraints witness constraints) (HostHintQueueBoundary.record_channels witness balanced).byte)
    (balanced _ member (HostHintQueueBoundary.visible_of_name _ (by cases deferred <;> exact of_decide_eq_true rfl)))
    policy characteristic context

omit [GroundingResources extra] in
/-- An active slot row is a physical handler row of the witness. It satisfies its call
specification and requests its slot's declaration with the call's own argument word. -/
theorem active_slot_of_byte (deferred : Bool)
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames)
    (constraints : witness.Constraints)
    (bytes : ∀ t ∈ (HostHintQueueBoundary.projected witness).tables, t.ChannelGuarantees Channels.byteChannel.toRaw)
    {slot : Fin 8} {env : Environment (ZMod p)}
    (member : (some slot, env) ∈
      TransitionView.readIndexedActiveRows indices (view deferred) (bankTables deferred witness)) :
    HostCommitChip.Spec deferred slot (valueFromOffset HostCommitChip.RowInput 0 env).1 ∧
      CommitmentDeclaration.channel.pulledValue
          ⟨if deferred then 1 else 0, slot.val, (valueFromOffset HostCommitChip.RowInput 0 env).1.call.arg2, 1⟩ ∈
        witness.interactionsWith CommitmentDeclaration.channel.toRaw := by
  have checked := HostHintQueueBoundary.projected_constraints witness constraints
  have specs := rows_spec_of_byte deferred (bankTables deferred witness) (tables_aligned deferred witness)
    (fun table member => checked table (bank_mem deferred witness table member))
    (fun table member => bytes table (bank_mem deferred witness table member))
  refine ⟨specs _ member, ?_⟩
  obtain ⟨read, active⟩ := TransitionView.mem_readIndexedActiveRows.mp member
  simp only [view, HostCommitHistory.view_activity] at active
  have argument : Eval.eval env (varFromOffset (F := ZMod p) HostCommitChip.RowInput 0).1.call.arg2 =
      (valueFromOffset HostCommitChip.RowInput 0 env).1.call.arg2 := by
    have call := HostCallReceivers.commit_message (p := p) deferred slot env
    change Eval.eval env (varFromOffset (F := ZMod p) HostCommitChip.RowInput 0).1.call = _ at call
    rw [← call]
    simp only [circuit_norm]
  have values : (view (p := p) deferred (some slot)).component.operations.interactionValuesWith
      CommitmentDeclaration.channel.toRaw env =
        [CommitmentDeclaration.channel.pulledValue
          ⟨if deferred then 1 else 0, slot.val, (valueFromOffset HostCommitChip.RowInput 0 env).1.call.arg2, 1⟩] := by
    simp only [Operations.interactionValuesWith, Component.interactionsWith_eq, Component.rowOperations]
    change (((HostCommitChip.circuit deferred slot).main (varFromOffset (F := ZMod p) HostCommitChip.RowInput 0)).operations
      (size HostCommitChip.RowInput)).interactionValuesWith CommitmentDeclaration.channel.toRaw env = _
    rw [HostCommitChip.guarded_declaration_values]
    beta_reduce
    rw [active]
    simp only [circuit_norm] at argument
    simp only [CommitmentDeclaration.request, Channel.pulledIfValue, Channel.pulledValue, circuit_norm, argument]
  have ledger := TransitionView.readIndexedRows_interactions indices (fun index => (view (p := p) deferred index).component)
    (bankTables deferred witness) CommitmentDeclaration.channel.toRaw (tables_aligned deferred witness)
  have banked : CommitmentDeclaration.channel.pulledValue
      ⟨if deferred then 1 else 0, slot.val, (valueFromOffset HostCommitChip.RowInput 0 env).1.call.arg2, 1⟩ ∈
        (bankTables deferred witness).flatMap (·.interactionsWith CommitmentDeclaration.channel.toRaw) := by
    rw [ledger]
    refine List.mem_flatMap.mpr ⟨(some slot, env), read, ?_⟩
    change _ ∈ (view (p := p) deferred (some slot)).component.operations.interactionValuesWith
      CommitmentDeclaration.channel.toRaw env
    rw [values]
    exact List.mem_singleton_self _
  obtain ⟨table, tableMem, emitted⟩ := List.mem_flatMap.mp banked
  have physical : table ∈ witness.tables := by
    rw [bankTables_eq] at tableMem
    rcases List.mem_append.mp tableMem with within | within <;>
      exact List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take within))
  exact EnsembleWitness.mem_interactionsWith.mpr (Or.inr ⟨table, physical, emitted⟩)

/-- On the closed seven-handler registry the projected Byte source supplies each active commitment slot. -/
theorem active_slot (deferred : Bool)
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames)
    (constraints : witness.Constraints) (balanced : HostHintQueueBoundary.Balanced witness)
    {slot : Fin 8} {env : Environment (ZMod p)}
    (member : (some slot, env) ∈
      TransitionView.readIndexedActiveRows indices (view deferred) (bankTables deferred witness)) :
    HostCommitChip.Spec deferred slot (valueFromOffset HostCommitChip.RowInput 0 env).1 ∧
      CommitmentDeclaration.channel.pulledValue
          ⟨if deferred then 1 else 0, slot.val, (valueFromOffset HostCommitChip.RowInput 0 env).1.call.arg2, 1⟩ ∈
        witness.interactionsWith CommitmentDeclaration.channel.toRaw := by
  have checked := HostHintQueueBoundary.projected_constraints witness constraints
  have bytes := byte_guarantees (HostHintQueueBoundary.projected witness)
    (GroundingResources.sourceInterface source.host.io.hints extra) checked
    (HostHintQueueBoundary.record_channels witness balanced).byte
  exact active_slot_of_byte deferred witness constraints bytes member

end SP1Clean.Soundness.HostHintReadBanks
