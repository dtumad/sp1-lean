module

import SP1Clean.Export.BoundaryPayloadHostReplay
public import SP1Clean.Export.BoundaryPayloadRamSoundness
import SP1Clean.Export.BoundaryPayloadCarrier
import SP1Clean.Export.SpatialExecutionEndpoint

/-! # Complete payload at every cut of an accepted native execution

All thirteen original publisher families contribute on the same witness and the
same CPU clock. The supported execution frame preserves the Sail output component.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Soundness NativeCore WriteObservationAssembly HostHintReadCPU
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly
  WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing

/-- For any exhaustive grounding of the raw native witness, all earlier RAM and host
receipts reproduce the full size of the reached state, including at the final cut. -/
theorem boundary_at_cut (w : EnsembleWitness (prior ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (paid : w.Balanced .logUp) (valid : ctx.image.Valid)
    (c : GroundingCarrier (cpuBoundary (hostObserver ctx (HintPeaks.readWitness ctx w))))
    (n : ℕ) (within : n ≤ c.ordered.length) {st : ExecutionState} (reached : c.pairedTrajectory valid n = some st) :
    (st.boundaryPayload : ℤ) = ctx.source.resources .boundaryBytes +
      ((ramRecords ctx w).map (ramBefore (c.timeline.start n))).sum +
      ((hostRecords ctx w).map (hostBefore (c.timeline.start n))).sum := by
  let read := HintPeaks.readWitness ctx w
  let host := hostObserver ctx read
  obtain ⟨pOK,pFit,pPaid⟩ := HintPeaks.project_valid ctx w checked fit paid
  obtain ⟨aOK,aFit,aPaid⟩ := HostResources.allocationObserver_valid ctx _ pOK pFit pPaid
  obtain ⟨rOK,rFit,rPaid⟩ := HostResources.readObserver_valid ctx _ aOK aFit aPaid
  obtain ⟨_,⟨_,v,d,_,_,_,run,_⟩,_⟩ := execution_endpoint ctx read rOK rFit rPaid
  have order := carrier_order_eq (w := host) c d
  have eventEq : c.events = d.events := congrArg (List.map ExecutionRow.event) order
  obtain ⟨middle,found,path,_⟩ := run.path.replay_split n
  have there : d.pairedTrajectory v n = some st := by
    unfold GroundingCarrier.pairedTrajectory ExecutionCarrier.pairedTrajectory
    rw [← eventEq]
    exact reached
  obtain rfl : middle = st := Option.some.inj (found.symm.trans there)
  obtain ⟨ok,room,funded⟩ := host_observer_funded ctx read rOK rFit rPaid
  have inputs := native_replay_inputs host ok room funded
  have source := (LocalCore.public_contract_of_byte (cpuCore host) inputs.cpu.sourceChecks inputs.cpu.verifierByte).2.1
  have output := (path.sailFrame v (fun _ h => h) source.configured source.romLoaded).output
  have ram := ram_support_at_cut ctx w checked fit paid valid c n within reached
  have writes := host_payload_at_cut ctx w checked fit paid valid c n within reached
  rw [← ctx.source.resources_realize]
  change (middle.boundaryPayload : ℤ) = (ctx.source.realize.boundaryPayload : ℤ) + _ + _
  simp only [ExecutionState.boundaryPayload,output,Nat.cast_add]
  change (middle.host.payloadCost : ℤ) = ctx.source.realize.host.payloadCost + _ at writes
  omega

end SP1Clean.Export.NativeShard.SpatialReads.Payload
