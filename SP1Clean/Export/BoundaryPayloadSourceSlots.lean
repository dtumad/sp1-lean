module

public import SP1Clean.Export.BoundaryPayloadSourceRecords
public import SP1Clean.Export.BoundaryPayloadProjection

/-! # Every selected original RAM and host slot publishes its exact source list

The new receipt at each site evaluates over the same physical arrays as the
125-table projection. Disabled multiplicities and repeated records are preserved
in these ordered ledger equations.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat BoundaryPayload
variable (ctx : InstalledAssembly.Context)

private theorem selected (f : Publisher) : atPosition (position f) = some f := by
  cases f with
  | inl ram =>
    cases ram with
    | ordinary id mem => cases id <;> first | rfl | simp [RamSources.instructions] at mem
    | hint last => cases last <;> rfl
  | inr host => cases host <;> rfl

attribute [local irreducible] HintPeaks.assembly

private theorem marked_at (f : Publisher) : (marked ctx).tables[position f]? = some (publisher ctx f) := by
  have found : (marked ctx).tables[position f]? = some (decorate ctx (position f) (original ctx f)) :=
    ((sourceSlot ctx f).mapIdx (decorate ctx)).lookup
  simpa only [decorate, selected, Option.elim_some] using found

attribute [local irreducible] marked

/-- The same source slot after installing its signed RAM or host publication. -/
@[expose] def markedSource (f : Publisher) : TableSlot (marked ctx).tables (publisher ctx f) :=
  TableSlot.ofGetElem? (i := (position f)) (by exact marked_at ctx f)

private theorem slot_cells {a b : Ensemble SP1Field SP1PublicIO} {keep : RawChannel SP1Field → Prop} {x y : Component SP1Field}
    (same : Ensemble.SameRows keep a b) (w : EnsembleWitness b) (left : TableSlot a.tables x) (right : TableSlot b.tables y)
    (indices : left.index.val = right.index.val) :
    (left.table (same.transport w)).table = (right.table w).table := by
  have cells := same.rows w left.index
  apply cells.trans
  exact congrArg Table.table (getElem_congr_idx indices)

private theorem preserved_cells (w : EnsembleWitness (marked ctx)) (f : Publisher) :
    ((sourceSlot ctx f).table ((preserved ctx).transport w)).table = ((markedSource ctx f).table w).table :=
  @slot_cells (prior ctx) (marked ctx) _ (original ctx f) (publisher ctx f) (preserved ctx) w
    (sourceSlot ctx f) (markedSource ctx f)
    ((TableSlot.ofGetElem?_index (original_at ctx f)).trans (TableSlot.ofGetElem?_index (marked_at ctx f)).symm)

private theorem preserved_data (w : EnsembleWitness (marked ctx)) (f : Publisher) :
    ((sourceSlot ctx f).table ((preserved ctx).transport w)).data = ((markedSource ctx f).table w).data := by
  have a := ((preserved ctx).transport w).same_data _ ((sourceSlot ctx f).table_mem _)
  have b := w.same_data _ ((markedSource ctx f).table_mem _)
  exact a.trans (((preserved ctx).data w).trans b.symm)

private theorem silent (f : Publisher) (ch : RawChannel SP1Field) (fresh : ch ∈ channels) : ch ∉ (original ctx f).circuit.channels := by
  intro used
  exact old_separate ctx ch ((prior ctx).tables_channels _ (List.mem_of_getElem? (original_at ctx f)) used) fresh

/-- Funding of the fresh RAM source ledger at a selected position uses the original paired words. -/
theorem ram_source_ledger (w : EnsembleWitness (marked ctx)) (f : RamSources.Family) :
    ((markedSource ctx (.inl f)).table w).interactionsWith ramChannel.toRaw =
      (ramOccurrences ctx ((preserved ctx).transport w) f).map (fun r => ramChannel.pushedIfValue r.1 r.2) := by
  let t := (markedSource ctx (.inl f)).table w
  have oldQuiet := silent ctx (.inl f) ramChannel.toRaw List.mem_cons_self
  change t.table.flatMap _ = _
  unfold ramOccurrences occurrences Table.environment
  rw [preserved_cells,preserved_data,List.map_map,List.map_eq_flatMap]
  apply List.flatMap_congr
  intro row _
  change t.component.operations.interactionValuesWith ramChannel.toRaw (t.environment row) = _
  rw [(markedSource ctx (.inl f)).table_component w]
  unfold publisher
  have issued := Receipt.row_receipt (RamSources.original f).circuit ramChannel (fun _ _ => trivial) (RamSources.projection f) oldQuiet (t.environment row)
  simp only [CircuitType.eval_expr] at issued
  convert issued using 1 <;> with_unfolding_all rfl

/-- Each published host item exactly preserves its old gate, timestamp, route and unpadded length. -/
theorem host_source_ledger (w : EnsembleWitness (marked ctx)) (f : HostSources.Family) :
    ((markedSource ctx (.inr f)).table w).interactionsWith headerChannel.toRaw =
      (hostOccurrences ctx ((preserved ctx).transport w) f).map (fun r => headerChannel.pushedIfValue r.1 r.2) := by
  let t := (markedSource ctx (.inr f)).table w
  have oldQuiet := silent ctx (.inr f) headerChannel.toRaw (List.mem_cons_of_mem _ List.mem_cons_self)
  change t.table.flatMap _ = _
  unfold hostOccurrences occurrences Table.environment
  rw [preserved_cells,preserved_data,List.map_map,List.map_eq_flatMap]
  apply List.flatMap_congr
  intro row _
  change t.component.operations.interactionValuesWith headerChannel.toRaw (t.environment row) = _
  rw [(markedSource ctx (.inr f)).table_component w]
  unfold publisher
  have issued := Receipt.row_receipt (HostSources.original (HostResources.names ctx) f).circuit headerChannel (fun _ _ => trivial)
    (HostSources.projection (HostResources.names ctx) f) oldQuiet (t.environment row)
  simp only [CircuitType.eval_expr] at issued
  convert issued using 1 <;> with_unfolding_all rfl

end SP1Clean.Export.NativeShard.SpatialReads.Payload
