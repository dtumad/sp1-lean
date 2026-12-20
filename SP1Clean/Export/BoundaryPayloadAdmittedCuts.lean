module

public import SP1Clean.Export.BoundaryPayloadCuts
public import SP1Clean.FormalModel.ShardRelease
import SP1Clean.Semantics.Execution.ClockDeterminacy
import SP1Clean.Export.SpatialExecutionEndpoint

/-! # The resource bounds at the CPU cuts of a compiled local segment

Determinism at the complete final clock identifies the physical CPU order with
the supplied release execution. Its bounded prefix ends at the very Sail/host
snapshot whose payload is determined by the thirteen physical publishers.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Machine Soundness NativeCore WriteObservationAssembly HostHintReadCPU FormalModel.Shard
variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly
  WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing

/-- For a raw witness on an admitted tape, choose one exhaustive carrier and expose
its absolute end clock, all complete-cut bounds, and the exact last measurement. -/
theorem admitted_cuts {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (w : EnsembleWitness (prior ctx)) (ok : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    ∃ c : GroundingCarrier (cpuBoundary (hostObserver ctx (HintPeaks.readWitness ctx w))),
      c.timeline.start c.ordered.length = ctx.target.clock ∧
      (∀ n ≤ c.ordered.length,
        let size := (ctx.source.resources .boundaryBytes : ℤ) +
          ((ramRecords ctx w).map (ramBefore (c.timeline.start n))).sum +
          ((hostRecords ctx w).map (hostBefore (c.timeline.start n))).sum
        0 ≤ size ∧ size ≤ ctx.limits.boundaryBytes) ∧
      (ctx.target.resources .boundaryBytes : ℤ) = ctx.source.resources .boundaryBytes +
        ((ramRecords ctx w).map (ramBefore (c.timeline.start c.ordered.length))).sum +
        ((hostRecords ctx w).map (hostBefore (c.timeline.start c.ordered.length))).sum := by
  let read := HintPeaks.readWitness ctx w
  let host := hostObserver ctx read
  obtain ⟨pOK,pFit,pPaid⟩ := HintPeaks.project_valid ctx w ok fit raw
  obtain ⟨aOK,aFit,aPaid⟩ := HostResources.allocationObserver_valid ctx _ pOK pFit pPaid
  obtain ⟨rOK,rFit,rPaid⟩ := HostResources.readObserver_valid ctx _ aOK aFit aPaid
  obtain ⟨_,⟨_,v,c,_,_,_,run,_⟩,_⟩ := execution_endpoint ctx read rOK rFit rPaid
  have path : ExecutionPath (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize c.events ctx.target.realize := by
    simpa only [ctx.image.program_eq v] using run.path
  have same := (path.deterministic_of_final_clock execution.1.1.1.2 rfl).1
  have len : c.events.length = c.ordered.length := List.length_map ..
  have toCut {n : ℕ} {st : ExecutionState}
      (reached : executionTrajectory (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize c.events n = some st) :
      c.pairedTrajectory v n = some st := by
    simpa only [GroundingCarrier.pairedTrajectory,ExecutionCarrier.pairedTrajectory,ctx.image.program_eq v,FormalModel.Shard.policy] using reached
  obtain ⟨hostOK,hostFit,hostPaid⟩ := host_observer_funded ctx read rOK rFit rPaid
  have timeline := native_timeline_events (native_replay_inputs host hostOK hostFit hostPaid) c
  refine ⟨c,?_,?_,?_⟩
  · rw [timeline,← len,eventTimeline_start_le _ _ _ le_rfl,List.take_length]
    exact path.clock.symm
  · intro n within
    obtain ⟨st,left,_,pref,_⟩ := path.resources_split (same ▸ execution.1.1.2.2.1) n
    have reached := toCut (n := n) left.replay
    have bounded := (left.endpoint_fits execution.1.1.2.2.2.1 pref) .boundaryBytes
    have eq := boundary_at_cut ctx w ok fit raw v c n within reached
    change st.boundaryPayload ≤ ctx.limits.boundaryBytes at bounded
    dsimp only
    rw [← eq]
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast bounded⟩
  · have reached := toCut (n := c.ordered.length) (st := ctx.target.realize)
        (by simpa only [executionTrajectory,← len,List.take_length] using path.replay)
    have eq := boundary_at_cut ctx w ok fit raw v c _ le_rfl reached
    rw [← ctx.target.resources_realize]
    exact eq

end SP1Clean.Export.NativeShard.SpatialReads.Payload
