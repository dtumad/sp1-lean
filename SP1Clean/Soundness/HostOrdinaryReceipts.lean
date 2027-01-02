module

public import ToClean.Air.EnsembleRelabel
public import SP1Clean.Soundness.HostSailBoundary
public import SP1Clean.Soundness.ProtectedOrdinaryReceipt

/-! # Install ordinary receipt producers in the existing mixed assembly

Only the 25 instruction components change. They retain all original row arrays, constraints,
lookups and ledgers, including each store's byte-permission requests. Complete Memory checks,
host resources and the supplied Sail frame remain installed. The receipt protocol is registered
with the host inventory, next to its ordered observation consumer, before the producers are
installed. The host proofs hide both observation protocols. HostObserved adds the verifier links
selected by the supplied source and target.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness.HostOrdinaryReceipts

open Circuit Air.Flat Channels Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

/-- The physical registration retains the original input representation. -/
local instance (id : InstructionChipId) : ProvableType (supportedChipFor (p := p) id).kind.Inputs :=
  (supportedChipFor (p := p) id).kind.provableInputs
/-- The physical registration retains the original output representation. -/
local instance (id : InstructionChipId) : ProvableType (supportedChipFor (p := p) id).kind.Cols :=
  (supportedChipFor (p := p) id).kind.provableCols

/-- The original registration order selects the receipt-bearing protected instruction. -/
@[expose] def replace (index : ℕ) (original : Component (ZMod p)) : Component (ZMod p) :=
  if within : 7 ≤ index ∧ index < 32 then
    ProtectedOrdinaryReceipt.component
      (InstructionChipId.all[index - 7]'(by rw [InstructionChipId.all_length]; omega))
  else original

variable {image : ProgramImage} {source target : ExecutionSnapshot}
  {final : HostHintQueue.State (ZMod p)}
  {others : List (HostLocalHandoff.Receiver (p := p))} {resources : List (Component (ZMod p))}
  {channels : List (RawChannel (ZMod p))}
  {names : HostFinalMemory.UniqueNames image source (FinalMemoryChecks.checkTables target.sail.memorySnapshot) others resources}
  [registration : HostFinalMemory.Registration image source (FinalMemoryChecks.checkTables target.sail.memorySnapshot) others resources channels]

/-- The receipt protocol is registered with the host inventory. -/
class ReceiptRegistered (image : ProgramImage) (source : ExecutionSnapshot)
    (channels : List (RawChannel (ZMod p))) : Prop where
  registered : (InstructionReceipt.channel (p := p)).toRaw ∈
    HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)

/-- The canonical source-backed host registry includes the receipt protocol. -/
instance source_receiptRegistered (image : ProgramImage) (source : ExecutionSnapshot)
    (target : MemorySnapshot) :
    ReceiptRegistered (p := p) image source (HostFinalMemory.sourceChannels target) where
  registered := by
    have receipt := HostFinalMemory.external_registered target
      (show InstructionReceipt.channel.toRaw ∈ HostFinalMemory.externalChannels (p := p) by simp [HostFinalMemory.externalChannels])
    simp [HostLocalCore.registry, receipt]

private theorem base_length :
    (HostSailBoundary.ensemble (p := p) image source target final others resources channels names).tables.length =
      70 + others.length + resources.length := by
  simp only [HostSailBoundary.ensemble, PublicVerifier.install, HostFinalMemory.ensemble,
    ClosedVerifier.install, HostFinalMemory.withReceipts, HostFinalMemory.withRegisters,
    FinalReceiptEnsemble.install, Ensemble.replaceComponent, List.length_set, HostFinalMemory.base_tables_length]

private theorem protected_component (index : Fin 25) :
    (ProtectedLocalCore.tables (p := p) image source)[7 + index.val]'(by
      rw [ProtectedLocalCore.tables_length]; omega) =
        { generation := (supportedChipFor (p := p) (InstructionChipId.all[index.val]'(by
          rw [InstructionChipId.all_length]; exact index.isLt))).generation
          circuit := ProtectedOrdinaryReceipt.provider (InstructionChipId.all[index.val]'(by
            rw [InstructionChipId.all_length]; exact index.isLt))
          Assumptions := (ProtectedOrdinaryReceipt.provider (InstructionChipId.all[index.val]'(by
            rw [InstructionChipId.all_length]; exact index.isLt))).Assumptions
          circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h } := by
  rw [ProtectedLocalCore.tables_getElem image source (7 + index.val) (by omega)]
  fin_cases index <;> rfl

/-- Static registration identifies the actual protected instructions below all endpoint wrappers. -/
theorem original_component (index : Fin 25) :
    (HostSailBoundary.ensemble (p := p) image source target final others resources channels names).tables[7 + index.val]'(by
      rw [base_length]
      omega) =
      { generation := (supportedChipFor (p := p) (InstructionChipId.all[index.val]'(by
        rw [InstructionChipId.all_length]; exact index.isLt))).generation
        circuit := ProtectedOrdinaryReceipt.provider (InstructionChipId.all[index.val]'(by
          rw [InstructionChipId.all_length]; exact index.isLt))
        Assumptions := (ProtectedOrdinaryReceipt.provider (InstructionChipId.all[index.val]'(by
          rw [InstructionChipId.all_length]; exact index.isLt))).Assumptions
        circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h } := by
  change (HostFinalMemory.ensemble image source target.sail.memorySnapshot final target.host
    others resources channels names registration).tables[7 + index.val]'_ = _
  simp only [HostFinalMemory.tables_eq]
  rw [List.getElem_set_ne (by omega : 4 ≠ 7 + index.val),
    List.getElem_set_ne (by omega : 3 ≠ 7 + index.val),
    List.getElem_set_ne (by have := index.isLt; omega : 57 ≠ 7 + index.val)]
  rw [List.getElem_append_left (by rw [HostFinalMemory.prefix_length]; have := index.isLt; omega)]
  simp only [HostFinalMemory.beforeChecks]
  rw [HostLocalCore.core_component image source _ ⟨7 + index.val, by omega⟩,
    ite_eq_right (by have := index.isLt; omega : 58 ≠ 7 + index.val)]
  exact protected_component index

private theorem replacement_layout
    (index : Fin (HostSailBoundary.ensemble (p := p) image source target final others resources channels names).tables.length) :
    let original := (HostSailBoundary.ensemble image source target final others resources channels names).tables[index.val]
    let extended := replace index.val original
    Component.SameRows (fun ch => ch ≠ InstructionReceipt.channel.toRaw) extended original := by
  dsimp only
  by_cases within : 7 ≤ index.val ∧ index.val < 32
  · rw [show replace index.val _ = ProtectedOrdinaryReceipt.component
        (InstructionChipId.all[index.val - 7]'(by rw [InstructionChipId.all_length]; omega)) from dite_eq_left within]
    have selected := original_component (image := image) (source := source) (target := target)
      (final := final) (others := others) (resources := resources) (channels := channels) (names := names)
      ⟨index.val - 7, by omega⟩
    simp only [show 7 + (index.val - 7) = index.val by omega] at selected
    rw [selected]
    exact ⟨rfl, ProtectedOrdinaryReceipt.width _, ProtectedOrdinaryReceipt.fixedRowsMatch _,
      ProtectedOrdinaryReceipt.constraints _, ProtectedOrdinaryReceipt.lookups _,
      ProtectedOrdinaryReceipt.interactions _⟩
  · rw [show replace index.val _ = _ from dite_eq_right within]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- Each installed slot retains its ordered declarations, including duplicates. A protected
instruction appends exactly one receipt declaration. -/
theorem replacement_channels
    (index : Fin (HostSailBoundary.ensemble (p := p) image source target final others resources channels names).tables.length) :
    let original := (HostSailBoundary.ensemble image source target final others resources channels names).tables[index.val]
    (replace index.val original).circuit.channels = original.circuit.channels ++
      (if 7 ≤ index.val ∧ index.val < 32 then [InstructionReceipt.channel.toRaw] else []) := by
  dsimp only
  by_cases within : 7 ≤ index.val ∧ index.val < 32
  · rw [show replace index.val _ = ProtectedOrdinaryReceipt.component
        (InstructionChipId.all[index.val - 7]'(by rw [InstructionChipId.all_length]; omega)) from dite_eq_left within]
    have selected := original_component (image := image) (source := source) (target := target)
      (final := final) (others := others) (resources := resources) (channels := channels) (names := names)
      ⟨index.val - 7, by omega⟩
    simp only [show 7 + (index.val - 7) = index.val by omega] at selected
    rw [selected, ite_eq_left within]
    change _ ++ (_ ++ [_]) = (_ ++ _) ++ [_]
    exact (List.append_assoc ..).symm
  · rw [show replace index.val _ = _ from dite_eq_right within, ite_eq_right within, List.append_nil]

private theorem replacement_names :
    let base := HostSailBoundary.ensemble (p := p) image source target final others resources channels names
    (base.tables.mapIdx replace).map (·.circuit.name) = base.tables.map (·.circuit.name) := by
  dsimp only
  apply List.ext_getElem
  · simp only [List.length_map, List.length_mapIdx]
  · intro index left right
    rw [List.getElem_map, List.getElem_map, List.getElem_mapIdx]
    exact (replacement_layout (image := image) (source := source) (target := target)
      (final := final) (others := others) (resources := resources) (channels := channels) (names := names)
      ⟨index, by simpa only [List.length_map] using right⟩).name

/-- Install the producers without moving or removing any physical table. -/
@[expose] def ensemble (image : ProgramImage) (source target : ExecutionSnapshot)
    (final : HostHintQueue.State (ZMod p))
    (others : List (HostLocalHandoff.Receiver (p := p))) (resources : List (Component (ZMod p)))
    (channels : List (RawChannel (ZMod p)))
    (names : HostFinalMemory.UniqueNames image source (FinalMemoryChecks.checkTables target.sail.memorySnapshot) others resources)
    [HostFinalMemory.Registration image source (FinalMemoryChecks.checkTables target.sail.memorySnapshot) others resources channels]
    [ReceiptRegistered (p := p) image source channels] : Ensemble (ZMod p) SP1PublicIO :=
  let base := HostSailBoundary.ensemble image source target final others resources channels names
  { base with tables := base.tables.mapIdx replace
              unique_names := by
                rw [replacement_names]
                exact base.unique_names
              tables_channels := by
                intro component member channel used
                obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp member
                rw [List.getElem_mapIdx] at used
                have bound' : index < base.tables.length := by simpa using bound
                have declared := replacement_channels (image := image) (source := source) (target := target)
                  (final := final) (others := others) (resources := resources) (channels := channels)
                  (names := names) ⟨index, bound'⟩
                rw [declared] at used
                rcases List.mem_append.mp used with old | added
                · exact base.tables_channels _ (List.getElem_mem _) old
                · split at added
                  case isFalse => exact (List.not_mem_nil added).elim
                  obtain rfl := List.mem_singleton.mp added
                  change _ ∈ (((HostLocalCore.registry image source
                    (HintReadWordChip.stateChannel.toRaw :: channels) ++ [_]) ++ [_]) ++ [_]) ++ [_]
                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ (ReceiptRegistered.registered (image := image)
                      (source := source) (channels := channels))))) }

variable [receiptRegistered : ReceiptRegistered (p := p) image source channels]

/-- Receipt publication adds no tables. -/
theorem tables_length :
    (ensemble (p := p) image source target final others resources channels names).tables.length =
      (HostSailBoundary.ensemble image source target final others resources channels names).tables.length :=
  by simp only [ensemble, List.length_mapIdx]

/-- The producer decoration preserves every row and every non-receipt channel.
Its inverse transports a base witness to the producer installation without extra data. -/
theorem sameRows :
    Ensemble.SameRows (fun ch => ch ≠ InstructionReceipt.channel.toRaw)
      (HostSailBoundary.ensemble (p := p) image source target final others resources channels names)
      (ensemble image source target final others resources channels names) := by
  refine Ensemble.SameRows.ofDecoration _ _ _ tables_length rfl ?_
  intro i
  simp only [ensemble, List.getElem_mapIdx]
  exact (replacement_layout i).symm

/-- Component names stay at their original indices. -/
theorem table_names :
    (ensemble (p := p) image source target final others resources channels names).tables.map (·.circuit.name) =
      (HostSailBoundary.ensemble image source target final others resources channels names).tables.map (·.circuit.name) :=
  sameRows.names

/-- Each instruction retains its original physical position under a typed receipt registration. -/
@[expose] def slot (index : Fin 25) : TableSlot
    (ensemble (p := p) image source target final others resources channels names).tables
    (ProtectedOrdinaryReceipt.component (InstructionChipId.all[index.val]'(by
      rw [InstructionChipId.all_length]; exact index.isLt))) where
  index := ⟨7 + index.val, by rw [tables_length, base_length]; omega⟩
  component_eq := by
    simp only [ensemble, List.getElem_mapIdx, replace,
      show 7 ≤ 7 + index.val ∧ 7 + index.val < 32 by omega, and_self, ↓reduceDIte,
      Nat.add_sub_cancel_left]

/-- Read the literal receipt-bearing instruction table through its typed registration. -/
@[expose] def instructionTable (index : Fin 25)
    (witness : EnsembleWitness (ensemble image source target final others resources channels names)) : Table (ZMod p) :=
  (slot index).table witness

/-- Installed receipts use the sole existing decoder on the actual physical table arrays. -/
theorem instructionTable_receipts (index : Fin 25)
    (witness : EnsembleWitness (ensemble image source target final others resources channels names)) :
    (instructionTable index witness).interactionsWith InstructionReceipt.channel.toRaw =
      (instructionTable index witness).table.map (fun physical =>
        let row := (supportedChipFor (p := p) (InstructionChipId.all[index.val]'(by
          rw [InstructionChipId.all_length]; exact index.isLt))).decodeRow witness.data physical
        InstructionReceipt.channel.pushedIfValue row.is_real (statePushMessage row)) := by
  have registered := (slot (image := image) (source := source) (target := target) (final := final)
    (others := others) (resources := resources) (channels := channels) (names := names) index).table_component witness
  change (instructionTable index witness).component = _ at registered
  have shared : (instructionTable index witness).data = witness.data :=
    witness.same_data _ ((slot index).table_mem witness)
  simp only [Table.interactionsWith, registered, ProtectedOrdinaryReceipt.row_receipt,
    Table.environment, shared]
  exact List.map_eq_flatMap.symm

/-- Physical cost includes every disabled padding occurrence. -/
theorem instructionTable_receipt_count (index : Fin 25)
    (witness : EnsembleWitness (ensemble image source target final others resources channels names)) :
    ((instructionTable index witness).interactionsWith InstructionReceipt.channel.toRaw).length =
      (instructionTable index witness).length := by
  rw [instructionTable_receipts, List.length_map]

/-- Forget only the additional receipts, retaining every physical row and public field. -/
@[expose] def baseWitness (witness : EnsembleWitness (ensemble image source target final others resources channels names)) :
    EnsembleWitness (HostSailBoundary.ensemble image source target final others resources channels names) :=
  sameRows.transport witness

/-- Receipt publication preserves the complete physical row arrays, including all padding. -/
theorem baseWitness_rows (witness : EnsembleWitness
    (ensemble image source target final others resources channels names)) :
    (baseWitness witness).tables.map (·.table) = witness.tables.map (·.table) :=
  sameRows.arrays witness

/-- Retaining every name and input layout preserves the complete canonical data function. -/
theorem baseWitness_data (witness : EnsembleWitness
    (ensemble image source target final others resources channels names)) :
    (baseWitness witness).data = witness.data :=
  sameRows.data witness

/-- The complete public header remains attached to the same physical instruction rows. -/
theorem baseWitness_publicInput (witness : EnsembleWitness
    (ensemble image source target final others resources channels names)) :
    (baseWitness witness).publicInput = witness.publicInput :=
  sameRows.publicInput witness

/-- Projection retains all local checks, including the supplied Memory and Sail target checks. -/
theorem baseWitness_constraints
    (witness : EnsembleWitness (ensemble image source target final others resources channels names))
    (checked : witness.Constraints) : (baseWitness witness).Constraints :=
  sameRows.constraints witness checked

/-- Complete ledgers on every original channel are unchanged, including WritePermission. -/
theorem baseWitness_interactions
    (witness : EnsembleWitness (ensemble image source target final others resources channels names))
    (channel : RawChannel (ZMod p)) (different : channel ≠ InstructionReceipt.channel.toRaw) :
    (baseWitness witness).interactionsWith channel = witness.interactionsWith channel :=
  sameRows.ledger witness channel different

end SP1Clean.Soundness.HostOrdinaryReceipts
