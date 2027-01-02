module

import SP1Clean.Export.NativeWriteCallCoverage
public import SP1Clean.Export.NativeCpuInduction
import SP1Clean.Export.WriteGuardedHandoffs
import SP1Clean.Proofs.Chips.WritePacket.Physical

/-! # Exact WRITE positions on the same physical CPU and Sail trajectory -/

public section

namespace SP1Clean.Export.WriteObservationAssembly
open Clean.Air.Flat Semantics Semantics.HintQueue Soundness NativeCore HostHintReadCPU WriteEffects
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}

private theorem cpu_call {c : GroundingCarrier (cpuBoundary w)} {i : Fin c.ordered.length}
    {row : SyscallInstrsChip.Inputs SP1Field} (atRow : c.ordered[i.val] = .syscall row) :
    HostCallChip.message row ∈ HostCallLedger.calls (HostLocalCore.hostCallTable (nativeHost w)) (nativeHost w).data := by
  have physical := c.exhaustive.mem_iff.mp (atRow ▸ List.getElem_mem i.isLt)
  have active : row ∈ activeSystemRows (LocalCore.systemTable (HostLocalCore.localWitness (nativeHost w)) 3)
      (syscallInstrsRow (HostLocalCore.localWitness (nativeHost w)).data) (·.is_real) := by
    simpa [LocalCore.executionRows] using physical
  rw [← HostLocalCore.hostCallTable_projection (nativeHost w)] at active
  obtain ⟨env,enabled,rfl⟩ := List.mem_map.mp active
  exact List.mem_map_of_mem (f := HostCallLedger.call) enabled

private theorem packet_clock (checked : w.Constraints) (p : WritePacket.Inputs SP1Field) (live : p ∈ physicalPackets (observed w)) :
    clkNat p.call.clk_high p.call.clk_low = Address.toNat p.header.clock := by
  let slot := packetSlot image source target (SP1Clean.HostHintQueueBoundary.initial target.host.io.hints)
  have specs := guarded_table_facts (I := WritePacket.Inputs) (t := slot.table (observed w)) (P := WritePacket.Spec) (by
    intro row m
    have localOK := slot.table_constraints (observed w) ((observed_constraints w).mp checked) row m
    rw [slot.table_component] at localOK
    exact WritePacket.packet_valid_at _ localOK)
  exact (specs.2 p live).2

/-- Every original WRITE has exactly one chronological dispatcher position, and every such
position contains a real original WRITE. This uses full guarded receiver code separation,
including the non-real padding rows in all three original hint handler tables. -/
theorem ObservedWriteTape.all_cpu_positions (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {store : Store} {ds : List (Dispatch SP1Field)} (tape : ObservedWriteTape w store ds) (c : GroundingCarrier (cpuBoundary w)) :
    ∃ position : Fin ds.length → Fin c.ordered.length, StrictMono position ∧
      (∀ k, DispatchAt c (position k) ds[k.val]) ∧ ∀ i : Fin c.ordered.length,
        (∃ input, c.ordered[i.val] = .syscall input ∧ (HostCallChip.message input).code.toBitVec64 = SyscallKind.write.code) ↔
          ∃! k, position k = i := by
  obtain ⟨position,increasing,atCall⟩ := tape.cpu_positions c
  refine ⟨position,increasing,fun k => (atCall k).1,fun i => ⟨?_,?_⟩⟩
  · rintro ⟨input,atRow,code⟩
    obtain ⟨p,mp,call,d,md,header⟩ := native_cpu_write_dispatch w checked fit raw (cpu_call atRow) code
    obtain ⟨j,bound,eq⟩ := List.mem_iff_getElem.mp (tape.exhaustive.mem_iff.mpr md)
    let k : Fin ds.length := ⟨j,bound⟩
    have clock := native_carrier_clock c i
    change StateMsg.timeNat (c.ordered[i.val].edge _).1 = c.timeline.start i.val at clock
    rw [atRow] at clock
    have callClock := congrArg (fun m : HostCallChip.Message SP1Field => clkNat m.clk_high m.clk_low) call
    have headerClock := congrArg (fun h : WritePacket.Header SP1Field => Address.toNat h.clock) header
    have atTime : c.timeline.start (position k).val = c.timeline.start i.val :=
      (atCall k).1.1.trans ((congrArg (fun item : Dispatch SP1Field => Address.toNat item.request.header.clock) eq).trans
        (headerClock.trans ((packet_clock checked p mp).symm.trans (callClock.trans clock))))
    have same := Fin.ext (c.timeline.strictMono_start.injective atTime)
    exact ⟨k,same,fun other also => increasing.injective (also.trans same.symm)⟩
  · rintro ⟨k,rfl,_⟩
    obtain ⟨_,input,eq,code,_,_,_⟩ := (atCall k).1
    refine ⟨input,eq,?_⟩
    rw [code]
    decide

end SP1Clean.Export.WriteObservationAssembly
