module

public import SP1Clean.Export.WriteCpuGrounding
public import SP1Clean.Export.WriteRealizedTranscript

/-! # Positions of observed WRITE calls on the complete CPU timeline -/

public section

namespace SP1Clean.Export.WriteObservationAssembly
open Clean.Air.Flat Semantics Semantics.HintQueue Soundness NativeCore HostHintReadCPU WriteEffects
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}

/-- The dispatcher and its original CPU row agree on the complete ECALL message. Its
incoming State cut uses exactly the timestamp that authenticated x12 and each RAM byte. -/
@[expose] def DispatchAt {w : EnsembleWitness (assembly image source target final)} (carrier : GroundingCarrier (cpuBoundary w))
    (pos : Fin carrier.ordered.length) (d : Dispatch SP1Field) : Prop :=
  carrier.timeline.start pos.val = Address.toNat d.request.header.clock ∧
    ∃ input, carrier.ordered[pos.val] = .syscall input ∧
      let call := HostCallChip.message input
      call.code = #v[2,0,0,0] ∧ call.arg1 = d.request.header.descriptor ∧
        call.arg2 = d.request.header.address ∧ call.result = call.code

private theorem dispatch_pos {w : EnsembleWitness (assembly image source target final)} (carrier : GroundingCarrier (cpuBoundary w))
    {d : Dispatch SP1Field} (origin : DispatchOrigin w d) : ∃ pos, DispatchAt carrier pos d := by
  obtain ⟨_,packet,_,header,spec,_,env,live,call⟩ := origin
  let input := HostCallLedger.input env
  have sys : ExecutionRow.syscall input ∈ LocalCore.executionRows (cpuCore w) := by
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨input,?_,rfl⟩
    have physical := List.mem_map_of_mem (f := HostCallLedger.input) live
    rw [HostLocalCore.hostCallTable_projection (WriteSourceRegistry.hostWitness (supervisor (observed w)))] at physical
    exact physical
  obtain ⟨n,hn,eq⟩ := List.mem_iff_getElem.mp (carrier.exhaustive.mem_iff.mpr sys)
  let pos : Fin carrier.ordered.length := ⟨n,hn⟩
  have time := native_carrier_clock carrier pos
  change StateMsg.timeNat (carrier.ordered[n].edge _).1 = carrier.timeline.start n at time
  rw [eq] at time
  have clock := congrArg (fun msg : HostCallChip.Message SP1Field => clkNat msg.clk_high msg.clk_low) call
  have hclock := congrArg (fun h : WritePacket.Header SP1Field => Address.toNat h.clock) header
  refine ⟨pos,time.symm.trans (clock.trans (spec.2.trans hclock)),input,eq,?_,?_,?_,?_⟩
  · exact congrArg HostCallChip.Message.code call
  · exact (congrArg HostCallChip.Message.arg1 call).trans (congrArg WritePacket.Header.descriptor header)
  · exact (congrArg HostCallChip.Message.arg2 call).trans (congrArg WritePacket.Header.address header)
  · exact (congrArg HostCallChip.Message.result call).trans (congrArg HostCallChip.Message.code call).symm

/-- Every chronological WRITE is located at a unique genuine CPU step, strictly increasing
with the dispatcher index. Empty tapes and zero-length transfers use the same statement. -/
theorem ObservedWriteTape.cpu_positions {w : EnsembleWitness (native image source target)}
    {store : Store} {ds : List (Dispatch SP1Field)} (tape : ObservedWriteTape w store ds)
    (carrier : GroundingCarrier (cpuBoundary w)) :
    ∃ position : Fin ds.length → Fin carrier.ordered.length, StrictMono position ∧
      ∀ i, DispatchAt carrier (position i) ds[i.val] ∧ ∀ j, DispatchAt carrier j ds[i.val] → j = position i := by
  choose position bind using (fun i : Fin ds.length => dispatch_pos carrier (tape.origin ds[i.val] (List.getElem_mem i.isLt)))
  refine ⟨position,?_,fun i => ⟨bind i,fun j seen => Fin.ext (carrier.timeline.strictMono_start.injective (seen.1.trans (bind i).1.symm))⟩⟩
  intro i j ij
  have earlier := (List.pairwise_iff_getElem.mp tape.chronological) i.val j.val (by simp)
    (by simp) ij
  simp only [List.getElem_map] at earlier
  by_contra! reversed
  have late := carrier.timeline.strictMono_start.monotone (show (position j).val ≤ (position i).val from reversed)
  rw [(bind j).1,(bind i).1] at late
  exact Nat.not_le_of_gt earlier late

end SP1Clean.Export.WriteObservationAssembly
