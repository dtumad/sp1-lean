module

public import SP1Clean.Export.MixedPhysicalMemorySides
import SP1Clean.Soundness.TypedSelectors

/-! # Signed balance of the original SP1Memory interior

Both directions count complete records. The generated physical multiplicities are binary,
so the signed sum of the full padded 29-table ledger equals that of the genuine mixed tape.
-/

public section

namespace SP1Clean.Export.MixedPhysicalMemory
open Circuit Air.Flat Channels Semantics Soundness Machine TraceGen FormalModel.Shard
open WriteProbe WriteProbe.AccessInventory OrdinaryMemoryTransfers

private theorem raw_sides (rows : List (TypedInteraction (memoryChannel (p := SP1Prime)))) (binary : ∀ i ∈ rows, IsBool i.mult) (msg : Array SP1Field) :
    balanceOf (rows.map TypedInteraction.raw) msg =
      balanceOf ((producedMessages rows).map memoryChannel.pushedValue) msg + balanceOf ((consumedMessages rows).map memoryChannel.pulledValue) msg := by
  induction rows with
  | nil => simp [balanceOf, producedMessages, consumedMessages]
  | cons i rest ih =>
    have tail := ih (fun j h => binary j (List.mem_cons_of_mem _ h))
    change balanceOf (i.raw :: rest.map TypedInteraction.raw) msg = _
    rw [balanceOf_cons, tail]
    have h := binary i List.mem_cons_self
    change i.raw.mult = 0 ∨ i.raw.mult = 1 at h
    rcases h with h | h <;> cases d : i.raw.direction <;>
      simp [producedMessages, consumedMessages, TypedInteraction.mult, d, h, Channel.pushedValue,
        Channel.pulledValue, Interaction.signedMult, balanceOf_cons] <;> ac_rfl

private theorem mem_interior (id : Source) (later : 6 ≤ WriteSourceRegistry.position id) :
    NativeCore.MemoryBinary (original (p := SP1Prime) id) := by
  cases id with
  | finalizer ram => cases ram <;> contradiction
  | ordinary id =>
    intro data cells valid i member
    change i ∈ (ProtectedOrdinaryReceipt.component id).operations.interactionValuesWith memoryChannel.toRaw _ at member
    rw [Operations.interactionValuesWith, ProtectedOrdinaryReceipt.interactions id _ (ne_of_apply_ne RawChannel.name (by decide)),
      ProtectedOrdinaryReceipt.provider_interactions id _ (ne_of_apply_ne RawChannel.name (by decide))] at member
    have originalValid : (supportedChipFor id).table.operations.ConstraintsHold (Environment.fromArray cells data) := by
      change (ProtectedOrdinaryReceipt.component id).operations.ConstraintsHold _ at valid
      simpa only [Operations.ConstraintsHold, ProtectedOrdinaryReceipt.constraints, ProtectedOrdinaryReceipt.provider_constraints,
        ProtectedOrdinaryReceipt.lookups, ProtectedOrdinaryReceipt.provider_lookups] using valid
    apply NativeCore.instruction_memoryBinary _ _ data cells originalValid i member
    exact List.mem_map_of_mem (f := SupportedChip.table) (List.mem_map_of_mem (f := supportedChipFor) id.mem_all)
  | host f => cases f with
    | ecall =>
      intro data physical valid i h
      change i ∈ HostCallLedger.producer.operations.interactionValuesWith memoryChannel.toRaw _ at h
      rw [HostCallProjection.memory_values] at h
      exact NativeCore.syscall_memoryBinary data physical (HostCallProjection.constraints_original _ valid) i h
    | word last =>
      intro data physical valid i h
      have binary := HintReadCoverage.row_activity_binary (last, Environment.fromArray physical data) valid
      change i ∈ (HintReadCoverage.view last).component.operations.interactionValuesWith memoryChannel.toRaw _ at h
      rw [HintReadWriteLedger.row_memory_values (last, Environment.fromArray physical data)] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact binary
  | refresh =>
    intro data physical valid i member
    have binary := MemoryBumpChip.selectorBinary_of_shallow _ _ _ (shallowConstraints_of_componentConstraints
      (MemoryBumpChip.circuit (p := SP1Prime)) _ valid)
    rw [Operations.interactionValuesWith, Component.interactionsWith_eq] at member
    change i ∈ (((MemoryBumpChip.main (varFromOffset MemoryBumpChip.Inputs 0)).operations (size MemoryBumpChip.Inputs)).interactionsWith (memoryChannel (p := SP1Prime)).toRaw).map (AbstractInteraction.eval (Environment.fromArray physical data)) at member
    rw [memoryBumpMain_memoryInteractions] at member
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact binary

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (requested : List ℕ) (data : ProverData SP1Field) (hint : ProverHint SP1Field)

/-- The signed sum of every committed interior Memory interaction equals the signed sum of
the complete prior and post records of the mixed execution. -/
theorem interior_balance (msg : Array SP1Field) :
    let tables := WriteMixedSourceTables.sourcesForKeys run routed data hint requested
    let tape := MixedMemoryHistory.stream image source events rows
    balanceOf (interior.flatMap (fun id => (tables id).interactionsWith memoryChannel.toRaw)) msg =
      balanceOf ((tape.map (message true)).map memoryChannel.pushedValue) msg + balanceOf ((tape.map (message false)).map memoryChannel.pulledValue) msg := by
  intro tables tape
  let ledger := interior.flatMap (fun id => typedTableInteractionsWith (tables id) memoryChannel)
  have raw : ledger.map TypedInteraction.raw = interior.flatMap (fun id => (tables id).interactionsWith memoryChannel.toRaw) := by
    change (interior.flatMap _).map _ = interior.flatMap (fun id => (tables id).interactionsWith memoryChannel.toRaw)
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro id _
    exact typedTableInteractionsWith_raw ..
  have binary (i) (h : i ∈ ledger) : IsBool i.mult := by
    obtain ⟨id,atId,used⟩ := List.mem_flatMap.mp h
    have later : 6 ≤ WriteSourceRegistry.position id := by
      rcases WriteMixedSourceTables.finalizer_or_later id with ⟨ram,rfl⟩ | later
      · cases ram <;> exact False.elim (by revert atId; decide)
      · exact later
    have pos := WriteMixedSourceTables.sourcesForKeys_registered run routed data hint requested id
    have good := (WriteMixedSourceTables.sourcesForKeys_valid run routed data hint requested id).1
    have bi : NativeCore.MemoryBinary (tables id).component := pos ▸ mem_interior id later
    have mem := List.mem_map_of_mem (f := TypedInteraction.raw) used
    rw [typedTableInteractionsWith_raw] at mem
    change i.raw ∈ (tables id).table.flatMap _ at mem
    obtain ⟨physical,atRow,atInteraction⟩ := List.mem_flatMap.mp mem
    exact bi _ _ (good physical atRow) i.raw atInteraction
  have trans (post : Bool) : (OrdinaryMemory.side post ledger).Perm (tape.map (message post)) := by
    have eq : OrdinaryMemory.side post ledger =
        interior.flatMap (fun id => OrdinaryMemory.side post (typedTableInteractionsWith (tables id) memoryChannel)) := by
      cases post <;> first | exact consumedMessages_flatMap _ _ | exact producedMessages_flatMap _ _
    rw [eq]
    exact interior_side run routed requested data hint post
  rw [← raw, raw_sides ledger binary]
  exact congrArg₂ (· + ·) (balanceOf_perm ((trans true).map memoryChannel.pushedValue)) (balanceOf_perm ((trans false).map memoryChannel.pulledValue))

end SP1Clean.Export.MixedPhysicalMemory
