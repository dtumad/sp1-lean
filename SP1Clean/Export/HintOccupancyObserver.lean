import SP1Clean.Export.HintOccupancyTickets
import SP1Clean.Export.HintOccupancyStore
import SP1Clean.Export.SpatialAllocationSoundness

/-! # The actual native observer underlying the peak-checked shard

Slot 114 decodes to the same complete node records all the way to the original
WRITE observer. This joins the two new raw ledgers to the existing unique physical
store, including all historical allocations.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
open Circuit Air.Flat Semantics Semantics.HintQueue Soundness Machine FormalModel.Shard HintNodeOccupancy WriteObservationAssembly
private abbrev F := ZMod SP1Prime
attribute [local instance 2000] FiniteField.instDecidableEq
variable (ctx : InstalledAssembly.Context)

/-- Reconstruct the 123-table read observer from a peak-checked witness. -/
def readWitness (w : EnsembleWitness (assembly ctx)) : EnsembleWitness (withCumulativeResources ctx) :=
  HostResources.readObserver ctx (HostResources.allocationObserver ctx (project ctx w))

private theorem slot_at {ens : Ensemble F SP1PublicIO} {c : Component F} (slot : TableSlot ens.tables c)
    (w : EnsembleWitness ens) : (w.tables.map Table.table)[slot.index.val]? = some (slot.table w).table := by
  rw [List.getElem?_map,List.getElem?_eq_getElem (w.same_length ▸ slot.index.isLt),Option.map_some]
  rfl

attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly
  WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing

private theorem allocator_cells (w : EnsembleWitness (assembly ctx)) :
    let host := hostObserver ctx (readWitness ctx w)
    let markedWitness := (appended ctx).project w
    ((slot ctx.image ctx.source ctx.target _ 16).table (observed host)).table =
      ((markedAllocator ctx).table markedWitness).table := by
  intro host markedWitness
  let projected := project ctx w
  let old := HostResources.allocationObserver ctx projected
  let read := readWitness ctx w
  have first := HostResources.observer_rows ctx read 16
  have second := HostResources.readObserver_rows ctx old ⟨114,by rw [withEventCounter_count]; decide⟩
  have third := HostResources.allocationObserver_rows ctx projected ⟨114,by rw [HostResources.table_count]; decide⟩
    (by change (109 : ℕ) ≠ 114; decide)
  have fourth := congrArg (fun ts => ts[114]?) ((preserved ctx).arrays markedWitness)
  have last := slot_at (markedAllocator ctx) markedWitness
  change (read.tables.map Table.table)[114]? = (old.tables.map Table.table)[114]? at second
  change (old.tables.map Table.table)[114]? = (projected.tables.map Table.table)[114]? at third
  change (projected.tables.map Table.table)[114]? = (markedWitness.tables.map Table.table)[114]? at fourth
  have joined := second.trans (third.trans (fourth.trans last))
  rw [List.getElem?_map,List.getElem?_eq_getElem (show 114 < read.tables.length by rw [← read.same_length,withCumulativeResources_count]; decide),Option.map_some] at joined
  exact first.trans (Option.some.inj joined)

private theorem guarded_eq (I : TypeMap) [ProvableType I] {a b : Table F} (cells : a.table = b.table) :
    guardedInputs I a = guardedInputs I b := by
  unfold guardedInputs
  rw [cells]
  apply List.map_congr_left
  exact fun _ _ => ProvableType.valueFromOffset_congr (ProvablePair I field) 0 (fun _ _ => rfl)

/-- On any raw accepting peak witness, the actual unique underlying native store satisfies
both live limits. The incoming host queue obtains its advertised ceilings from the public
statement. -/
theorem observer_fits (w : EnsembleWitness (assembly ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp)
    (input : QueueFits ctx.limits ctx.source.host.io.hints) :
    let host := hostObserver ctx (readWitness ctx w)
    ∀ store, PersistentQueue host store → StoreFits ctx.limits store := by
  intro host store stored
  obtain ⟨pOK,pFit,pPaid⟩ := project_valid ctx w checked fit balance
  obtain ⟨aOK,aFit,aPaid⟩ := HostResources.allocationObserver_valid ctx (project ctx w) pOK pFit pPaid
  obtain ⟨rOK,rFit,rPaid⟩ := HostResources.readObserver_valid ctx _ aOK aFit aPaid
  obtain ⟨hOK,hFit,hPaid⟩ := host_observer_funded ctx (readWitness ctx w) rOK rFit rPaid
  obtain ⟨fixed,dynamic,pair,first,second⟩ := suffix_pair ctx w
  let rows := enabledInputs (guardedInputs Step dynamic)
  have dynOK : dynamic.Constraints := checked _ (List.mem_of_mem_drop (pair ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  have localRows (r) (mem : r ∈ rows) (parent : r.parent.Bounded) : r.Valid ctx.limits := by
    obtain ⟨q,active,eq⟩ := List.mem_map.mp mem
    obtain ⟨found,on⟩ := List.mem_filter.mp active
    obtain ⟨cell,atCell,fromCell⟩ := List.mem_map.mp found
    have constraints := dynOK cell atCell
    rw [second] at constraints
    change q.1 = r at eq
    obtain rfl := eq
    rw [← fromCell] at on parent ⊢
    exact (step_valid_of_parent ctx.limits _ constraints).2 (of_decide_eq_true on) parent
  apply (checkOccupancies_iff stored.wellFormed).mp
  apply physical_store_peaks host hOK hFit hPaid stored ctx.limits input rows localRows _ (witness_parents ctx w checked fit balance pair first second)
  have physical := witness_tickets ctx w checked fit balance pair first second
  have same := guarded_eq WriteAllocation.Step (allocator_cells ctx w)
  change ((enabledInputs (guardedInputs WriteAllocation.Step _)).map _).Perm _
  rw [same]
  exact physical

end SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
