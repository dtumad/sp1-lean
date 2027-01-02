module

public import SP1Clean.Proofs.Completeness.OrdinaryMemoryMessageShape
public import SP1Clean.Proofs.Completeness.OrdinaryRegisterLedger
import SP1Clean.Soundness.TypedMemoryBalance

/-! # Ordinary Memory ledgers on the actual installed instruction tables

The two installed wrappers preserve every original Memory interaction. Filtering the
unit-weight pulls and pushes of the completed physical table removes precisely its
inactive suffix and retains every separate occurrence in the active instruction bucket.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.OrdinaryMemory

open Circuit Air.Flat Channels Semantics Soundness

/-- Every committed physical row retains the original Memory ledger, in the original order. -/
theorem installed_interactions (id : InstructionChipId) (data : ProverData SP1Field) (cells : Array SP1Field) :
    typedInteractionValuesWith (installedInstruction id).operations memoryChannel (Environment.fromArray cells data) =
      (⟨supportedChipFor id, cells⟩ : DecodedInstructionRow SP1Prime).interactionsWith data memoryChannel := by
  apply List.map_injective_iff.mpr TypedInteraction.raw_injective
  change (typedInteractionValuesWith _ _ _).map _ = (typedInteractionValuesWith _ _ _).map _
  rw [typedInteractionValuesWith_raw, typedInteractionValuesWith_raw]
  unfold Operations.interactionValuesWith
  rw [ProtectedOrdinaryReceipt.interactions id _ (ne_of_apply_ne RawChannel.name (by decide)),
    ProtectedOrdinaryReceipt.provider_interactions id _ (ne_of_apply_ne RawChannel.name (by decide))]
  rfl

private theorem gated (r : DecodedInstructionRow SP1Prime) (id : InstructionChipId) (registered : r.chip = supportedChipFor id)
    (data : ProverData SP1Field) (checked : r.chip.table.operations.ConstraintsHold (r.environment data))
    {i : TypedInteraction memoryChannel} (member : i ∈ r.interactionsWith data memoryChannel) :
    i.mult = 0 ∨ i.mult = (r.toChipRow data).is_real := by
  have reg : r.chip ∈ supportedChips := registered ▸ List.mem_map.mpr ⟨id, id.mem_all, rfl⟩
  have shape := supportedChip_memorySelectorConstraintShape r.chip reg data r.physical checked
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp member
  simpa only [TypedInteraction.mult, TypedInteraction.eval, AbstractInteraction.eval,
    DecodedInstructionRow.environment, ChipRow.is_real, DecodedInstructionRow.toChipRow_view] using
    shape s.val s.property

/-- Choose the positive or negative unit messages without changing their physical order. -/
@[expose] noncomputable def side (post : Bool) (rows : List (TypedInteraction (memoryChannel (p := SP1Prime)))) : List (MemoryMsg SP1Field) :=
  if post then producedMessages rows else consumedMessages rows

private theorem side_flatMap {α : Type} (post : Bool) (l : List α) (f : α → List (TypedInteraction (memoryChannel (p := SP1Prime)))) :
    side post (l.flatMap f) = l.flatMap (side post ∘ f) := by
  cases post <;> first | exact consumedMessages_flatMap l f | exact producedMessages_flatMap l f

private theorem padding (id : InstructionChipId) (post : Bool) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let c := installedInstruction id
    let inp := InstalledInstructionTables.paddingInput id
    let cells := c.buildRow inp data hint
    let r : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
    side post (r.interactionsWith data memoryChannel) = [] := by
  intro c inp cells r
  have old := (c.buildRow_constraintsHold inp data hint ((InstalledInstructionTables.compiler id).padding_valid _ _)).1
  have checked : r.chip.table.operations.ConstraintsHold (r.environment data) := by
    change (supportedChipFor id).table.operations.ConstraintsHold (Environment.fromArray cells data)
    simpa only [c, cells, Operations.ConstraintsHold, ProtectedOrdinaryReceipt.constraints, ProtectedOrdinaryReceipt.provider_constraints,
      ProtectedOrdinaryReceipt.lookups, ProtectedOrdinaryReceipt.provider_lookups] using old
  have zero (i : TypedInteraction memoryChannel) (h : i ∈ r.interactionsWith data memoryChannel) : i.mult = 0 := by
    rcases gated r id rfl data checked h with z | g
    · exact z
    · exact g.trans (InstalledInstructionTables.padding_inactive id data data hint)
  cases post <;> unfold side producedMessages consumedMessages <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    rw [List.filter_eq_nil_iff.mpr (fun i h => by simp [zero i h]), List.map_nil]

/-- The constructed table's complete unit-transfer lists, before any chronological permutation. -/
theorem table_side (id : InstructionChipId) (events : List id.Event) (post : Bool)
    (valid : ∀ e ∈ events, id.Valid e) (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    let t := InstalledInstructionTables.table id events data hint fit
    side post (typedTableInteractionsWith t memoryChannel) = events.flatMap (fun e =>
      let cells := (installedInstruction id).buildRow (InstalledInstructionTables.activeInput id e) t.data hint
      let r : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
      if post then posted id r t.data else opened r t.data) := by
  intro t
  rw [typedTableInteractionsWith_eq_flatMap t t.data, side_flatMap]
  simp only [t, InstalledInstructionTables.table, Table.build_component, Table.build_data, Table.build_table, InstalledInstructionTables.inputs_eq,
    List.map_append, List.map_replicate, List.flatMap_append, List.flatMap_map, Function.comp_apply]
  generalize (installedInstruction id).inputData _ data = generation
  have pad : ∀ n, (List.replicate n ((installedInstruction id).buildRow (InstalledInstructionTables.paddingInput id) generation hint)).flatMap
      (fun cells => side post (typedInteractionValuesWith (installedInstruction id).operations memoryChannel (Environment.fromArray cells generation))) = [] := by
    intro n
    apply List.flatMap_eq_nil_iff.mpr
    intro cells h
    cases List.eq_of_mem_replicate h
    rw [installed_interactions]
    exact padding id post generation hint
  simp only [Function.comp_def]
  rw [pad, List.append_nil]
  apply List.flatMap_congr
  intro e used
  rw [installed_interactions]
  let input := InstalledInstructionTables.activeInput id e
  let cells := (installedInstruction id).buildRow input generation hint
  let r : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
  have decoded := (installedInstruction id).rowInput_buildRow input generation generation hint
  have adapter := (GeneratedInstructionView.of_cells id e generation cells decoded).2
  have eqs := active id r generation rfl (active_constraints id e (valid e used) generation generation hint)
    (InstalledInstructionTables.active_is_real id e (valid e used) generation generation hint)
    (adapter ▸ event_imm id e (valid e used))
  cases post <;> first | exact eqs.1 | exact eqs.2

end SP1Clean.TraceGen.OrdinaryMemory
