module

public import SP1Clean.Export.BoundaryPayloadSourceRecords
public import SP1Clean.Export.HintOccupancyObserver
import SP1Clean.Export.SpatialHintWordCharges

/-! # The same RAM arrays on the payload publisher and the CPU decoder

Both representations retain the original physical row order, including padding.
The resource observers replace individual circuits and append tables while
preserving all cells of the RAM publishers.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Soundness BoundaryPayload WriteObservationAssembly

variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  HostResources.assembly WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing

/-- The corresponding original supervisor source for every ordinary or HINT transfer. -/
@[expose] def ramId : RamSources.Family → WriteProbe.AccessInventory.Source
  | .ordinary id _ => .ordinary id
  | .hint last => .host (.word last)

/-- Projecting the occupancy, allocation and cumulative observers preserves the
cells of each original event-counter table other than the strengthened allocation seal. -/
theorem read_cells (w : EnsembleWitness (prior ctx)) (i : Fin 121) (other : 109 ≠ i.val) :
    ((HintPeaks.readWitness ctx w).tables[i.val]'(by
      rw [← EnsembleWitness.same_length,withCumulativeResources_count]; omega)).table =
      (w.tables[i.val]'(by rw [← w.same_length,HintPeaks.table_count]; omega)).table := by
  let marked := (HintPeaks.appended ctx).project w
  let projected := HintPeaks.project ctx w
  let old := HostResources.allocationObserver ctx projected
  let read := HintPeaks.readWitness ctx w
  have first := HostResources.readObserver_rows ctx old ⟨i.val,by rw [withEventCounter_count]; omega⟩
  have second := HostResources.allocationObserver_rows ctx projected ⟨i.val,by rw [HostResources.table_count]; omega⟩
    other
  have third := congrArg (fun ts => ts[i.val]?) ((HintPeaks.preserved ctx).arrays marked)
  have priorCount : (HintPeaks.prior ctx).tables.length = 123 := HostResources.allocation_table_count ctx
  have markedCount : (HintPeaks.marked ctx).tables.length = 123 := (HintPeaks.preserved ctx).length ▸ priorCount
  have last := (HintPeaks.appended ctx).rows w ⟨i.val,by rw [markedCount]; omega⟩
  change (read.tables.map Table.table)[i.val]? = (old.tables.map Table.table)[i.val]? at first
  change (old.tables.map Table.table)[i.val]? = (projected.tables.map Table.table)[i.val]? at second
  change (projected.tables.map Table.table)[i.val]? = (marked.tables.map Table.table)[i.val]? at third
  have joined := first.trans (second.trans third)
  have a : i.val < read.tables.length := by rw [← read.same_length,withCumulativeResources_count]; omega
  have b : i.val < marked.tables.length := by rw [← marked.same_length,markedCount]; omega
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,Option.map_some,Option.map_some] at joined
  exact (Option.some.inj joined).trans last

/-- An original payload publisher sees exactly the rows decoded by the native CPU or
word observer, including duplicate rows and zero selectors. -/
theorem ram_source_cells (w : EnsembleWitness (prior ctx)) (f : RamSources.Family) :
    let observer := hostObserver ctx (HintPeaks.readWitness ctx w)
    ((sourceSlot ctx (.inl f)).table w).table =
      (WriteSourceRegistry.raw (supervisor (observed observer)) (ramId f)).table := by
  intro observer
  let i := publisherIndex (ramId f)
  have lower : 3 ≤ i.val := by
    cases f with
    | ordinary id ram => change 3 ≤ 7 + InstructionChipId.all.idxOf id; omega
    | hint last => cases last <;> decide
  have same := supervisor_cells ctx (HintPeaks.readWitness ctx w) i lower
  have rows := read_cells ctx w ⟨i.val,by omega⟩ (by change 109 ≠ i.val; omega)
  change _ = ((WriteSourceRegistry.raw (supervisor (observed observer)) (ramId f)).table)
  refine Eq.trans ?_ same.symm
  refine Eq.trans ?_ rows.symm
  have index : (sourceSlot ctx (.inl f)).index.val = i.val := by
    cases f <;> exact TableSlot.ofGetElem?_index _
  unfold TableSlot.table
  simp only [index]

end SP1Clean.Export.NativeShard.SpatialReads.Payload
