module

public import SP1Clean.Export.SpatialAllocationSeal
public import SP1Clean.Export.SpatialExecutionFacts
import SP1Clean.Export.NativeCumulativeSoundness
import SP1Clean.Export.WriteAllocationBudget

/-! # The public allocation ceiling on the recovered execution

The constrained singleton is the same physical seal consumed by the original queue
observer. Its historical frontier counts incoming entries and every new permanent node,
including allocations that precede a pop. The same CPU carrier establishes all resource
bounds and both complete release endpoints.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard WriteObservationAssembly HostHintReadCPU
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HostResources.assembly SpatialReads.assembly OrderedGaps.assembly NativeShard.assembly
  WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing

/-- Every original WRITE role retains its complete physical arrays through the spatial
and cumulative-resource projections. -/
theorem observer_rows (w : EnsembleWitness (withCumulativeResources ctx)) (k : Fin 19) :
    ((slot ctx.image ctx.source ctx.target _ k).table (observed (hostObserver ctx w))).table =
      (w.tables[98+k.val]'(by rw [← w.same_length,withCumulativeResources_count]; omega)).table := by
  let event := CumulativeInstallation.project (withEventCounter ctx) (dispatchSlot ctx) w
  let native := projectNative ctx w
  have first := NativeShard.observer_slot_arrays native k
  have second := retained_rows ctx w (98+k.val) (by omega) (by omega)
    (by rw [← EnsembleWitness.same_length,NativeShard.table_count]; omega)
    (by rw [← EnsembleWitness.same_length,SpatialReads.table_count]; omega)
  have third := ProgramCounterInstallation.project_rows (SpatialReads.assembly ctx) ctx.image (programSlot ctx) event
    ⟨98+k.val,by rw [SpatialReads.table_count]; omega⟩
  have last := CumulativeInstallation.project_rows (withEventCounter ctx) (dispatchSlot ctx) w
    ⟨98+k.val,by rw [withEventCounter_count]; omega⟩
  exact first.trans (second.trans (third.trans last))

/-- The checked frontier applies directly to the state decoded from the original observer
of the supplied arbitrary witness, with no auxiliary endpoint or allocation count premise. -/
theorem physical_allocation_bound (w : EnsembleWitness (withAllocationLimit ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    let prior := allocationObserver ctx w
    let host := hostObserver ctx (readObserver ctx prior)
    Address.toNat (finalQueue (observed host)).allocated ≤ allocationLimit ctx := by
  let prior := allocationObserver ctx w
  let read := readObserver ctx prior
  let host := hostObserver ctx read
  let old := slot ctx.image ctx.source ctx.target ctx.rebasedHintQueue 11
  let new := boundedSealSlot ctx
  obtain ⟨ok,room,paid⟩ := allocationObserver_valid ctx w checked fit raw
  obtain ⟨okRead,roomRead,paidRead⟩ := readObserver_valid ctx prior ok room paid
  obtain ⟨okHost,roomHost,internal⟩ := host_observer_funded ctx read okRead roomRead paidRead
  have same := readObserver_rows ctx prior ⟨109,by rw [withEventCounter_count]; decide⟩
  have iread : 109 < read.tables.length := by rw [← read.same_length,withCumulativeResources_count]; decide
  have iprior : 109 < prior.tables.length := by rw [← prior.same_length,table_count]; decide
  change (read.tables.map Table.table)[109]? = (prior.tables.map Table.table)[109]? at same
  simp only [List.getElem?_map,List.getElem?_eq_getElem iread,List.getElem?_eq_getElem iprior,Option.map_some,Option.some.injEq] at same
  have rows := (observer_rows ctx read 11).trans (same.trans (allocationObserver_seal ctx w))
  exact HostHintSnapshot.Seal.Allocations.physical_bound _ _ (old.table (observed host)) (new.table w)
    (old.table_component _) (new.table_component _) rows (new.table_constraints w checked)
    (native_sealed_frontier_bounded host okHost roomHost internal)

private theorem allocation_header (w : EnsembleWitness (withAllocationLimit ctx)) :
    (allocationObserver ctx w).publicInput = w.publicInput := rfl

attribute [local irreducible] withAllocationLimit allocationObserver readObserver ReplayedHintPeaks

/-- All established resource ceilings and the physical-store criterion for both live
hint peaks pertain to the same recovered execution and physical witness. -/
theorem allocation_witness {header : SP1PublicIO SP1Field} (w : EnsembleWitness (withAllocationLimit ctx))
    (input : w.publicInput = header) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    ∃ events, ExecutionFacts ctx header events ∧ events.length ≤ ctx.limits.events ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .readBytes ≤ ctx.limits.readBytes ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .writeBytes ≤ ctx.limits.writeBytes ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .allocatedHints ≤ ctx.limits.allocatedHints ∧
      ReplayedHintPeaks ctx (readObserver ctx (allocationObserver ctx w)) events := by
  let prior := allocationObserver ctx w
  let read := readObserver ctx prior
  obtain ⟨ok,room,paid⟩ := allocationObserver_valid ctx w checked fit raw
  obtain ⟨okRead,roomRead,paidRead⟩ := readObserver_valid ctx prior ok room paid
  obtain ⟨c,facts,reads,alloc,peaks⟩ := execution_frontier ctx read okRead roomRead paidRead
  have sealed := physical_allocation_bound ctx w checked fit raw
  change Address.toNat (finalQueue (observed (hostObserver ctx read))).allocated ≤ ctx.source.host.io.hints.length + ctx.limits.allocatedHints at sealed
  rw [alloc,Nat.add_le_add_iff_left] at sealed
  have writes := HintReadDemand.writeBytes facts.executes.2
  have count := execution_write_words ctx prior ok room paid c
  have ceiling := (source_bounds ctx prior ok room paid).writeBytes
  rw [count,← writes] at ceiling
  have head : read.publicInput = header := (readObserver_header ctx prior).trans ((allocation_header ctx w).trans input)
  exact ⟨c.events,head ▸ facts,carrier_event_bound ctx read okRead roomRead paidRead c,
    reads.trans_le (physical_read_bytes_bound ctx read okRead roomRead paidRead),ceiling,sealed,peaks⟩

/-- Raw acceptance bounds ticks, events, read bytes, padded guest writes and newly
allocated hints on one complete release execution. All public ceilings are naturals. -/
theorem allocation_soundness {header : SP1PublicIO SP1Field} {heights : List ℕ}
    (accepts : (withAllocationLimit ctx).Statement .logUp header heights) :
    ∃ events, ExecutionFacts ctx header events ∧ events.length ≤ ctx.limits.events ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .readBytes ≤ ctx.limits.readBytes ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .writeBytes ≤ ctx.limits.writeBytes ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .allocatedHints ≤ ctx.limits.allocatedHints := by
  obtain ⟨size,w,publicEq,shape,checked,raw⟩ := accepts
  have fit := w.interactionsFit_of_heights (shape ▸ size)
  obtain ⟨events,facts,ticks,reads,writes,alloc,_⟩ := allocation_witness ctx w publicEq checked fit raw
  exact ⟨events,facts,ticks,reads,writes,alloc⟩

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
