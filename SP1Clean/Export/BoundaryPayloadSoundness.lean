module

public import SP1Clean.Export.BoundaryPayloadSourceBound
import SP1Clean.Export.BoundaryPayloadCuts
import SP1Clean.Export.BoundaryPayloadRamActivity
public import SP1Clean.Export.HintOccupancyCapstone
import SP1Clean.Semantics.Resources.BoundaryPayloadPeak
import SP1Clean.Semantics.Execution.ClockDeterminacy
import SP1Clean.Export.BoundaryPayloadHostPorts
import SP1Clean.Export.SpatialExecutionFacts

/-! # Complete release-execution soundness of the 130 native AIR tables

Every physically accepted local shard recovers the complete Sail and host path at
its public endpoints. All resource peaks, including the size of the full boundary
at each intermediate retirement, belong to that same event tape.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard NativeCore WriteObservationAssembly HostHintReadCPU
variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly
  WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing

/-- Every reached cut of the native witness meets the public boundary-byte ceiling. -/
theorem boundary_at_cut_le (w : EnsembleWitness (assembly ctx)) (checked : w.Constraints) (fit : w.InteractionsFit .logUp)
    (paid : w.Balanced .logUp) (valid : ctx.image.Valid)
    (c : GroundingCarrier (cpuBoundary (hostObserver ctx (HintPeaks.readWitness ctx (project ctx w)))))
    (n : ℕ) (within : n ≤ c.ordered.length) {st : ExecutionState} (reached : c.pairedTrajectory valid n = some st) :
    st.boundaryPayload ≤ ctx.limits.boundaryBytes := by
  obtain ⟨ok,room,funded⟩ := project_valid ctx w checked fit paid
  have size := boundary_at_cut ctx (project ctx w) ok room funded valid c n within reached
  have limit := source_bound ctx w checked fit paid (ram_gate_bool ctx _ ok) (host_gate_bits ctx _ ok) (c.timeline.start n)
  omega

/-- An arbitrary public header and height vector accepted by the 130-table AIR ensemble give
one complete resource-bounded released execution, including all eight calls and both complete endpoints. -/
theorem soundness {header : SP1PublicIO (ZMod SP1Prime)} {heights : List ℕ}
    (accepted : (assembly ctx).Statement .logUp header heights) :
    ∃ events, ExecutionFacts ctx header events ∧ ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events := by
  obtain ⟨size,w,input,shape,checked,paid⟩ := accepted
  have fit := w.interactionsFit_of_heights (shape ▸ size)
  let old := project ctx w
  obtain ⟨ok,room,funded⟩ := project_valid ctx w checked fit paid
  have oldStatement : (HintPeaks.assembly ctx).Statement .logUp header old.heights :=
    ⟨(old.interactionsFit_iff .logUp).mpr room,old,(project_header ctx w).trans input,rfl,ok,funded⟩
  obtain ⟨events,facts,remaining⟩ := HintPeaks.remaining_boundary ctx oldStatement
  obtain ⟨pOk,pFit,pPaid⟩ := HintPeaks.project_valid ctx old ok room funded
  obtain ⟨aOk,aFit,aPaid⟩ := HostResources.allocationObserver_valid ctx _ pOk pFit pPaid
  obtain ⟨rOk,rFit,rPaid⟩ := HostResources.readObserver_valid ctx _ aOk aFit aPaid
  obtain ⟨c,other,_⟩ := execution_facts ctx (HintPeaks.readWitness ctx old) rOk rFit rPaid
  have same := (facts.executes.2.deterministic_of_final_clock other.executes.2 rfl).1
  refine ⟨events,facts,remaining.mpr ?_⟩
  rw [same]
  apply other.executes.2.boundaryBytes_le_of_cuts
  intro n within st reached
  have len : c.events.length = c.ordered.length := List.length_map ..
  rw [ctx.image.program_eq other.executes.1.1.1] at reached
  exact boundary_at_cut_le ctx w checked fit paid other.executes.1.1.1 c n (len ▸ within) reached

end SP1Clean.Export.NativeShard.SpatialReads.Payload
