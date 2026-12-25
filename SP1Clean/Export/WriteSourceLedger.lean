module

public import SP1Clean.Export.WriteSourceProjection

/-! # The complete read-back ledger at the installed supervisor registry -/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteSourceRegistry

open Circuit Air.Flat Semantics WriteProbe WriteProbe.AccessInventory

variable (image : ProgramImage) (source target : ExecutionSnapshot) (final : HostHintQueue.State SP1Field)

attribute [local irreducible] base withSources

/-- The original supervisor has no raw WRITE readback channel. -/
theorem readback_absent : readbackChannel.toRaw ∉ (base image source target final).channels := by
  have names := (withSources image source target final).unique_channel_names
  rw [channels_eq, List.map_cons, List.nodup_cons] at names
  exact fun used => names.1 (List.mem_map_of_mem (f := RawChannel.name) used)

/-- Publishing the original Memory sources introduces no verifier readback occurrences. -/
theorem verifier_silent (env : Environment SP1Field) :
    (withSources image source target final).verifierOperations.interactionValuesWith readbackChannel.toRaw env = [] := by
  change ((withSources image source target final).verifier.operations.circuitOperations).interactionValuesWith _ env = []
  rw [verifier_eq]
  have empty : (base image source target final).verifierOperations.interactionsWith readbackChannel.toRaw = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro interaction member
    change interaction ∈ (base image source target final).verifier.operations.circuitOperations.interactions at member
    rw [Verifier.Operations.circuitOperations_interactions] at member
    have registered := (base image source target final).verifier_channels
      (Verifier.Operations.channel_mem_of_mem_interactions member)
    have ne : interaction.channel ≠ readbackChannel.toRaw :=
      fun equal => readback_absent image source target final (equal ▸ registered)
    simpa using ne
  exact congrArg (List.map (AbstractInteraction.eval env)) empty

variable {image source target final}

/-- The original source tables, with all their rows and canonical supervisor data. -/
@[expose] def rawSource (w : EnsembleWitness (withSources image source target final)) (id : Source) : Table SP1Field :=
  raw (project w) id

theorem rawSource_component (w : EnsembleWitness (withSources image source target final)) (id : Source) :
    (rawSource w id).component = original id := raw_registered (project w) id

private theorem ordinary_at {i : ℕ} (found : sourceAt i = none)
    (installed : i < (withSources image source target final).tables.length)
    (prior : i < (base image source target final).tables.length) :
    (withSources image source target final).tables[i] = (base image source target final).tables[i] := by
  simp only [tables_eq, List.getElem_mapIdx, decorate, found, Option.elim_none]

private theorem table_ledger_at (w : EnsembleWitness (withSources image source target final)) (i : Fin w.tables.length) :
    w.tables[i.val].interactionsWith readbackChannel.toRaw = (sourceAt i.val).toList.flatMap
      (fun id => (publish id (rawSource w id) (rawSource_component w id)).interactionsWith readbackChannel.toRaw) := by
  cases found : sourceAt i.val with
  | some id =>
    have pos : position id = i.val := eq_of_beq (List.find?_some (p := fun s => position s == i.val) found)
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, rawSource, raw, publish_project]
    unfold TableSlot.table
    apply congrArg (fun t : Table SP1Field => t.interactionsWith readbackChannel.toRaw)
    exact getElem_congr_idx (pos.symm.trans (publisherSlot_index image source target final id).symm)
  | none =>
    change w.tables[i.val].interactionsWith readbackChannel.toRaw = []
    apply Table.interactionsWith_nil_of_channel_not_mem
    intro used
    have inNew : i.val < (withSources image source target final).tables.length := by rw [w.same_length]; exact i.isLt
    have same := w.same_circuits i.val inNew
    have inOld : i.val < (base image source target final).tables.length := by
      simpa only [tables_eq, List.length_mapIdx] using inNew
    have original := same.symm.trans (ordinary_at found inNew inOld)
    exact readback_absent image source target final ((base image source target final).tables_channels _
      (List.getElem_mem inOld) (original ▸ used))

private theorem indexOrder (n : ℕ) (size : n = 98) :
    ((List.finRange n).filterMap (fun i => sourceAt i.val)).Perm sources := by
  have unique : ((List.finRange n).filterMap (fun i => sourceAt i.val)).Nodup := by
    apply List.Nodup.filterMap _ (List.nodup_finRange _)
    intro i j id hi hj
    exact Fin.ext ((position_of_sourceAt hi).symm.trans (position_of_sourceAt hj))
  apply (List.perm_ext_iff_of_nodup unique sources_nodup).mpr
  intro id
  refine ⟨fun _ => sources_complete _, fun registered => ?_⟩
  have fits : ∀ i ∈ sources.map position, i < 98 := by decide
  have bound : position id < n := by rw [size]; exact fits _ (List.mem_map_of_mem registered)
  exact List.mem_filterMap.mpr ⟨⟨position id, bound⟩, List.mem_finRange _, sourceAt_position id⟩

/-- Enumerate the complete 98-slot publisher prefix in the canonical source order.
A slot with no source contributes an empty ledger. -/
theorem readback_slots (rows : List (Table SP1Field)) (size : rows.length = 98) (f : Source → List (Interaction SP1Field))
    (atSlot : ∀ i : Fin rows.length, rows[i.val].interactionsWith readbackChannel.toRaw = (sourceAt i.val).toList.flatMap f) :
    (rows.flatMap (·.interactionsWith readbackChannel.toRaw)).Perm (sources.flatMap f) := by
  have ordered := (indexOrder rows.length size).flatMap (f := f) (g := f) (fun _ _ => List.Perm.refl _)
  refine (List.Perm.of_eq ?_).trans ordered
  rw [List.filterMap_eq_flatMap_toList, List.flatMap_assoc]
  conv_lhs => rw [← List.ofFn_getElem (xs := rows), List.ofFn_eq_map, List.flatMap_map]
  exact List.flatMap_congr (fun i _ => atSlot i)

/-- The added protocol on the decorated registry contains exactly the 31 true source ledgers.
The permutation changes component-group order only; every signed padding occurrence remains. -/
theorem readback_ledger (w : EnsembleWitness (withSources image source target final)) :
    (w.interactionsWith readbackChannel.toRaw).Perm
      (sources.flatMap (fun id =>
        (publish id (rawSource w id) (rawSource_component w id)).interactionsWith readbackChannel.toRaw)) := by
  let f := fun id => (publish id (rawSource w id) (rawSource_component w id)).interactionsWith readbackChannel.toRaw
  change (_ ++ w.tables.flatMap (·.interactionsWith readbackChannel.toRaw)).Perm (sources.flatMap f)
  rw [show w.verifierInteractionsWith readbackChannel.toRaw = [] from verifier_silent image source target final _, List.nil_append]
  have size : w.tables.length = 98 := by rw [← w.same_length, withSources_length]
  exact readback_slots w.tables size f (table_ledger_at w)

end SP1Clean.Export.WriteSourceRegistry
