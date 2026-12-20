module

public import SP1Clean.Export.BoundaryPayloadCpuCost
import SP1Clean.Export.BoundaryPayloadCarrier
import SP1Clean.Export.SpatialExecutionEndpoint

/-! # Exact live RAM on the authenticated RISC-V path from raw physical acceptance -/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Channels Semantics Soundness NativeCore HostHintReadCPU WriteObservationAssembly

variable (ctx : InstalledAssembly.Context)

private theorem listed_cost (w : EnsembleWitness (prior ctx))
    (h : ReplayInputs (hostObserver ctx (HintPeaks.readWitness ctx w))) {paths : MemoryPaths}
    (replay : RealizedMemoryReplay (hostObserver ctx (HintPeaks.readWitness ctx w)) paths) (cut : ℕ)
    {rows : List (RowFacts SP1Prime)} (pairing : List.Forall₂ AlignedFacts rows
      ((LocalCore.executionRows (cpuCore (hostObserver ctx (HintPeaks.readWitness ctx w)))).map
        (ExecutionRow.facts (cpuBoundary (hostObserver ctx (HintPeaks.readWitness ctx w))).data))) :
    ((ramRecords ctx w).map (ramBefore cut)).sum =
      ((replayEntries (hostObserver ctx (HintPeaks.readWitness ctx w)) rows).map (ramChangeAt cut)).sum := by
  rw [h.ram_before cut pairing,cpu_ram_cost h replay cut,ram_records ctx w]
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def]

/-- Every physical CPU cut reaches a paired Sail state. The sum of all original active
RAM publisher changes strictly before that retirement clock is exactly the change in
the state's byte support from the public incoming boundary. The caller may choose
any exhaustive grounding of this same witness. -/
theorem ram_support_at_cuts (w : EnsembleWitness (prior ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (paid : w.Balanced .logUp) (valid : ctx.image.Valid)
    (c : GroundingCarrier (cpuBoundary (hostObserver ctx (HintPeaks.readWitness ctx w))))
    (n : ℕ) (within : n ≤ c.ordered.length) :
    ∃ current, c.pairedTrajectory valid n = some current ∧
      ((ramRecords ctx w).map (ramBefore (c.timeline.start n))).sum =
        (current.memorySupport.card : ℤ) - ctx.source.realize.memorySupport.card := by
  let old := HintPeaks.readWitness ctx w
  let host := hostObserver ctx old
  obtain ⟨pOK,pFit,pPaid⟩ := HintPeaks.project_valid ctx w checked fit paid
  obtain ⟨aOK,aFit,aPaid⟩ := HostResources.allocationObserver_valid ctx _ pOK pFit pPaid
  obtain ⟨rOK,rFit,rPaid⟩ := HostResources.readObserver_valid ctx _ aOK aFit aPaid
  obtain ⟨_,⟨_,v,d,_,_,_,run,_,replay,_,_⟩,_⟩ := execution_endpoint ctx old rOK rFit rPaid
  obtain ⟨ok,room,funded⟩ := host_observer_funded ctx old rOK rFit rPaid
  have h := native_replay_inputs host ok room funded
  obtain ⟨rows,pairing,cuts⟩ := replay.memory_support_at_cuts run h
  have same := carrier_order_eq (w := host) c d
  obtain ⟨s,there,cost⟩ := cuts n (same ▸ within)
  have eventEq : c.events = d.events := congrArg (List.map ExecutionRow.event) same
  have here : c.pairedTrajectory valid n = some s := by
    unfold GroundingCarrier.pairedTrajectory ExecutionCarrier.pairedTrajectory
    rw [eventEq]
    exact there
  refine ⟨s,here,?_⟩
  rw [carrier_cut_eq (w := host) c d within]
  exact (listed_cost ctx w h replay _ pairing).trans cost

/-- Pointwise form on the semantic state's own replay. Repeated writes and restored
words contribute at their actual clocks, including on the final cut. -/
theorem ram_support_at_cut (w : EnsembleWitness (prior ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (paid : w.Balanced .logUp) (valid : ctx.image.Valid)
    (c : GroundingCarrier (cpuBoundary (hostObserver ctx (HintPeaks.readWitness ctx w))))
    (n : ℕ) (within : n ≤ c.ordered.length) {current : ExecutionState} (reached : c.pairedTrajectory valid n = some current) :
    ((ramRecords ctx w).map (ramBefore (c.timeline.start n))).sum =
      (current.memorySupport.card : ℤ) - ctx.source.realize.memorySupport.card := by
  obtain ⟨s,here,cost⟩ := ram_support_at_cuts ctx w checked fit paid valid c n within
  exact Option.some.inj (here.symm.trans reached) ▸ cost

end SP1Clean.Export.NativeShard.SpatialReads.Payload
