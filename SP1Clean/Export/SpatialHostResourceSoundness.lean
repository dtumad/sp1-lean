module

public import SP1Clean.Export.SpatialHostResourceProjection
import SP1Clean.Export.NativeCumulativeSoundness
import SP1Clean.Export.NativeHintWordCharges
import SP1Clean.Export.SpatialHintWordCharges
public import SP1Clean.Export.SpatialWriteTape

/-! # Semantic read and padded write ceilings on one complete spatial execution

The source amount constrained by the shared accumulator is the sum of the actual HINT
span counts. A cursor walk on the same committed arrays identifies that sum with all of
the real eight-byte transfers, including the final word of every empty or aligned hint.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat CumulativeBudget Semantics Soundness Machine FormalModel.Shard HostHintReadCPU WriteObservationAssembly
attribute [local instance 2000] FiniteField.instDecidableEq
variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly
  WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing

private theorem span_total (prior : EnsembleWitness (base ctx)) (t : Table SP1Field)
    (cells : ((hintSlot ctx).table prior).table = t.table) :
    activeReads (hintWork ctx prior) = ((HostHintReadCoverage.activeEnvs t t.data).map
      fun env => Address.toNat (HostHintReadCoverage.input env).span.count).sum := by
  simp only [activeReads,hintWork,HostHintReadCoverage.activeEnvs,HostHintReadCoverage.input,
    List.filter_map,List.map_map,Function.comp_def,HostHintReadCoverage.decoded_activity,HintSource.receipt,
    Table.environment,valueFromOffset_fromArray,cells]

private theorem source_cells (w : EnsembleWitness (assembly ctx)) :
    ((hintSlot ctx).table (project ctx w)).table = (originalTable ctx (readObserver ctx w) 63).table := by
  let i := (hintSlot ctx).index
  have new63 : i.val < w.tables.length := by rw [← w.same_length,table_count]; change (63 : ℕ) < 123; decide
  let obs := readObserver ctx w
  have old63 : i.val < obs.tables.length := by rw [← obs.same_length,withCumulativeResources_count]; change (63 : ℕ) < 123; decide
  have same := readObserver_rows ctx w i
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem old63,List.getElem?_eq_getElem new63] at same
  exact (project_rows ctx w i).trans (Option.some.inj same).symm

/-- The padded semantic charge on the original CPU path equals the sum of the two-source
verifier's real HINT_READ header amounts in natural word units. -/
theorem execution_write_words (w : EnsembleWitness (assembly ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp)
    (c : GroundingCarrier (cpuBoundary (hostObserver ctx (readObserver ctx w)))) :
    activeReads (hintWork ctx (project ctx w)) =
      HintReadDemand.continuing (c.events.filterMap HintReadDemand.length?) + (c.events.filterMap HintReadDemand.length?).length := by
  let obs := readObserver ctx w
  let host := hostObserver ctx obs
  obtain ⟨ok,room,paid⟩ := readObserver_valid ctx w checked fit raw
  obtain ⟨valid,capacity,openChannels⟩ := host_observer_funded ctx obs ok room paid
  have cells := (source_cells ctx w).trans (observer_hint_cells ctx obs).symm
  exact (span_total ctx _ _ cells).trans ((native_hint_spans valid capacity openChannels).symm.trans
    (native_hint_words valid capacity openChannels c))

/-- Public acceptance recovers one complete execution with both endpoints, its retired-event
limit, and its exact semantic read and padded-write resource ceilings. -/
theorem soundness {header : SP1PublicIO SP1Field} {heights : List ℕ} (accepts : (assembly ctx).Statement .logUp header heights) :
    ∃ events, ExecutionFacts ctx header events ∧ events.length ≤ ctx.limits.events ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .readBytes ≤ ctx.limits.readBytes ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .writeBytes ≤ ctx.limits.writeBytes := by
  obtain ⟨size,w,publicEq,shape,checked,raw⟩ := accepts
  have fit := w.interactionsFit_of_heights (shape ▸ size)
  let obs := readObserver ctx w
  obtain ⟨ok,room,paid⟩ := readObserver_valid ctx w checked fit raw
  obtain ⟨c,facts,reads⟩ := execution_facts ctx obs ok room paid
  have headerEq := (readObserver_header ctx w).trans publicEq
  have writes := HintReadDemand.writeBytes facts.executes.2
  have count := execution_write_words ctx w checked fit raw c
  have ceiling := (source_bounds ctx w checked fit raw).writeBytes
  rw [count,← writes] at ceiling
  exact ⟨c.events,headerEq ▸ facts,carrier_event_bound ctx obs ok room paid c,reads.trans_le (physical_read_bytes_bound ctx obs ok room paid),ceiling⟩

/-- On the complete execution recovered from acceptance, four semantic resource
ceilings remain to establish the full release statement. -/
theorem remaining_resources {header : SP1PublicIO SP1Field} {heights : List ℕ}
    (accepts : (assembly ctx).Statement .logUp header heights) :
    ∃ events, ExecutionFacts ctx header events ∧
      (ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events ↔
        ∀ k ∈ [ResourceKind.allocatedHints,.liveHints,.liveHintBytes,.boundaryBytes],
          executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events k ≤ ctx.limits.ceiling k) := by
  obtain ⟨events,facts,count,reads,writes⟩ := soundness ctx accepts
  refine ⟨events,facts,?_⟩
  rw [facts.readBounded_release_iff count reads]
  constructor
  · intro all k listed
    exact all k (List.mem_cons_of_mem _ listed)
  · intro remaining k listed
    rcases List.mem_cons.mp listed with rfl | rest
    · exact writes
    · exact remaining k rest

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
