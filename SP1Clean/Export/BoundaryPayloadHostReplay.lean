module

public import SP1Clean.Export.BoundaryPayloadHostPorts
import SP1Clean.Export.NativeHintPayloadCuts
import SP1Clean.Export.SpatialExecutionEndpoint
import SP1Clean.Export.BoundaryPayloadCarrier
import SP1Clean.Export.SpatialReadAuthentication

/-! # Host payload on the physical native verifier at every execution cut

Only the two original enabled host headers contribute. Every signed change is
joined to the retiring CPU clock and the same native memory and host replay.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Machine Semantics Semantics.HintQueue Soundness BoundaryPayload WriteEffects
  WriteObservationAssembly HostHintReadCPU
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly
  WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing

private theorem cut_arithmetic {now start debit writes : ℤ} (paid : now + debit = start + writes) :
    now = start + (-debit + writes) := by omega

private theorem native_changes {image : ProgramImage} {source target : ExecutionSnapshot}
    {host : EnsembleWitness (native image source target)} (ok : host.Constraints) (room : host.InteractionsFit .logUp)
    (paid : ExternalSourcesOpen host) {valid : image.Valid} {c : GroundingCarrier (cpuBoundary host)}
    {ds : List (Dispatch SP1Field)} {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length}
    {last : ExecutionState} {store : Store} (execution : NativeRealizedExecution host valid c paths last)
    (writes : SailWrites host valid c ds paths position) (tape : ObservedWriteTape host store ds)
    (reads : ∀ d ∈ ds, RealizedWriteInput paths image source target store d) {n : ℕ} (within : n ≤ c.ordered.length)
    {st : ExecutionState} (there : c.pairedTrajectory valid n = some st) :
    let hints := HostHintReadLocal.handlerTable (nativeHost host)
    let cut := c.timeline.start n
    (st.host.payloadCost : ℤ) = source.host.payloadCost +
      (((HostHintReadCoverage.activeEnvs hints hints.data).map fun e =>
        hostBefore cut (HostSources.hint (HostHintReadCoverage.input e))).sum +
       ((physicalDispatches (observed host)).map fun d => hostBefore cut (HostSources.write d)).sum) := by
  intro hints cut
  have total := execution.host_payload_prefix writes tape reads ok room paid within there
  let ds' := physicalDispatches (observed host)
  have one (d) (m : d ∈ ds') : hostBefore cut (HostSources.write d) =
      if Address.toNat d.request.header.clock < cut then dispatchDelta d else 0 := by
    have dv := (physical_dispatch_valid host ok room paid d m).1
    have classified := (tape.origin d (tape.exhaustive.mem_iff.mpr m)).1
    have clock : hostClock (HostSources.write d) = Address.toNat d.request.header.clock := by
      simp only [hostClock,HostSources.write,zero_ne_one,ite_false]
    rw [hostBefore,clock,write_header_delta dv classified]
    rfl
  have dispatch := congrArg List.sum (List.map_congr_left one)
  have debited := hint_payload_cut ok room paid c n
  change _ = _ + (_ + (ds'.map (fun d => hostBefore cut (HostSources.write d))).sum)
  rw [dispatch]
  rw [debited]
  exact cut_arithmetic total

/-- On a realized observer execution, the original two source families account for
the entire signed change in the encoded host state at each cut, including the final cut. -/
theorem host_payload_at_cuts (w : EnsembleWitness (prior ctx)) (checked : w.Constraints) (fit : w.InteractionsFit .logUp)
    (raw : w.Balanced .logUp) {valid : ctx.image.Valid}
    {c : GroundingCarrier (cpuBoundary (hostObserver ctx (HintPeaks.readWitness ctx w)))}
    {ds : List (Dispatch SP1Field)} {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length}
    {last : ExecutionState} {store : Store}
    (execution : NativeRealizedExecution (hostObserver ctx (HintPeaks.readWitness ctx w)) valid c paths last)
    (writes : SailWrites (hostObserver ctx (HintPeaks.readWitness ctx w)) valid c ds paths position)
    (tape : ObservedWriteTape (hostObserver ctx (HintPeaks.readWitness ctx w)) store ds)
    (replay : RealizedMemoryReplay (hostObserver ctx (HintPeaks.readWitness ctx w)) paths)
    {n : ℕ} (within : n ≤ c.ordered.length) {st : ExecutionState} (there : c.pairedTrajectory valid n = some st) :
    (st.host.payloadCost : ℤ) = ctx.source.host.payloadCost +
      ((hostRecords ctx w).map (hostBefore (c.timeline.start n))).sum := by
  let read := HintPeaks.readWitness ctx w
  let host := hostObserver ctx read
  obtain ⟨pOK,pFit,pPaid⟩ := HintPeaks.project_valid ctx w checked fit raw
  obtain ⟨aOK,aFit,aPaid⟩ := HostResources.allocationObserver_valid ctx _ pOK pFit pPaid
  obtain ⟨rOK,rFit,rPaid⟩ := HostResources.readObserver_valid ctx _ aOK aFit aPaid
  obtain ⟨ok,room,paid⟩ := host_observer_funded ctx read rOK rFit rPaid
  have authentic := authentic_receipts ctx read rOK rFit rPaid replay
  have coverage := (observed_write_tape ctx read rOK rFit rPaid).1
  have result := native_changes ok room paid execution writes tape (authentic.read_input coverage tape) within there
  rw [host_records,List.map_append,List.sum_append,List.map_map,List.map_map]
  exact result

/-- Both signed host publishers measure the reached host at each cut of any grounding
of the same raw witness. The native verifier supplies the memory replay and the WRITE tape. -/
theorem host_payload_at_cut (w : EnsembleWitness (prior ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (paid : w.Balanced .logUp) (valid : ctx.image.Valid)
    (c : GroundingCarrier (cpuBoundary (hostObserver ctx (HintPeaks.readWitness ctx w))))
    (n : ℕ) (within : n ≤ c.ordered.length) {st : ExecutionState} (reached : c.pairedTrajectory valid n = some st) :
    (st.host.payloadCost : ℤ) = ctx.source.host.payloadCost + ((hostRecords ctx w).map (hostBefore (c.timeline.start n))).sum := by
  let read := HintPeaks.readWitness ctx w
  let host := hostObserver ctx read
  obtain ⟨pOK,pFit,pPaid⟩ := HintPeaks.project_valid ctx w checked fit paid
  obtain ⟨aOK,aFit,aPaid⟩ := HostResources.allocationObserver_valid ctx _ pOK pFit pPaid
  obtain ⟨rOK,rFit,rPaid⟩ := HostResources.readObserver_valid ctx _ aOK aFit aPaid
  obtain ⟨_,⟨_,v,d,ds,paths,positions,run,tape,replay,writes,_⟩,_⟩ := execution_endpoint ctx read rOK rFit rPaid
  have same := carrier_order_eq (w := host) c d
  have eventEq : c.events = d.events := congrArg (List.map NativeCore.ExecutionRow.event) same
  have here : d.pairedTrajectory v n = some st := by
    unfold GroundingCarrier.pairedTrajectory NativeCore.ExecutionCarrier.pairedTrajectory
    rw [← eventEq]
    exact reached
  rw [carrier_cut_eq (w := host) c d within]
  exact host_payload_at_cuts ctx w checked fit paid run writes tape replay (same ▸ within) here

end SP1Clean.Export.NativeShard.SpatialReads.Payload
