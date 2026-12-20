module

public import SP1Clean.Export.NativeHostReadContracts
public import SP1Clean.Export.WriteDispatchOrigin
import SP1Clean.Export.WriteWordOwner
import SP1Clean.Proofs.Chips.WritePacket.Physical

/-! # Every real CPU WRITE enters the chronological dispatcher -/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore WriteSourceRegistry
attribute [local irreducible] withSources preprocessing assembly HostLocalCore.tables LocalCore.tables SnapshotMemoryEnsemble.inventory
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}

/-- Decode WRITE on the complete original x5 word. -/
@[expose] def writeCall (m : HostCallChip.Message SP1Field) : Bool := decide (m.code.toBitVec64 = SyscallKind.write.code)

private theorem packet_calls (t : Table SP1Field) :
    ReceiverView.tableMessages WritePacket.receiver t = ((enabledInputs (guardedInputs WritePacket.Inputs t)).map WritePacket.Inputs.call) := by
  simp only [ReceiverView.tableMessages,enabledInputs,guardedInputs,List.filter_map,List.map_map,Function.comp_def]
  have active (env : Environment SP1Field) : env (varFromOffset WritePacket.Row 0).2 = (valueFromOffset WritePacket.Row 0 env).2 := by
    simpa only [eval_varFromOffset_valueFromOffset] using (Guarded.eval_activity env (varFromOffset WritePacket.Row 0))
  have decoded (env : Environment SP1Field) : (WritePacket.receiver (p := SP1Prime)).message env = (valueFromOffset WritePacket.Row 0 env).1.call := by
    change eval env (varFromOffset WritePacket.Row 0).1.call = _
    have projection (v : Var WritePacket.Row SP1Field) : eval env v.1.call = (eval env v).1.call := by
      simp only [WritePacket.Inputs.call,ClockParts.high24,ClockParts.low24,circuit_norm]
    rw [projection,eval_varFromOffset_valueFromOffset]
  apply congr
  · exact congrArg List.map (funext fun row => decoded (t.environment row))
  · apply List.filter_congr
    intro row _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact iff_of_eq (congrArg (· = 1) (active (t.environment row)))

private theorem packet_is_write (p : WritePacket.Inputs SP1Field) : writeCall p.call = true := by
  change decide (Word.toBitVec64 (#v[2,0,0,0] : Word SP1Field) = SyscallKind.write.code) = true
  decide

/-- The exact signed HostCall balance matches every original ECALL occurrence with
one guarded receiver among all eight, retaining repeats and the precise WRITE packets. -/
theorem native_cpu_calls (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    (HostCallLedger.calls (HostLocalCore.hostCallTable (nativeHost w)) (nativeHost w).data).Perm
      (HostLocalHandoff.calls (nativeHost w) ++ (physicalPackets (observed w)).map WritePacket.Inputs.call) := by
  let slot := packetSlot image source target (SP1Clean.HostHintQueueBoundary.initial target.host.io.hints)
  have seen := (observed_constraints w).mp checked
  have prior := supervisor_constraints _ seen
  have allCalls := eight_calls _ prior (slot.table (observed w)) (slot.table_component _) (slot.table_constraints _ seen)
    (native_packet_balance w fit raw)
  change (HostCallLedger.calls _ _).Perm (HostLocalHandoff.calls _ ++ ReceiverView.tableMessages WritePacket.receiver _) at allCalls
  rw [packet_calls] at allCalls
  exact allCalls

/-- Filtering away WRITE by its full code keeps exactly the original seven receivers,
with their true multiplicities, even when the included WRITE packet table is nonempty. -/
theorem native_nonwrite_projection {α : Type*} (w : EnsembleWitness (native image source target))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (select : HostCallChip.Message SP1Field → Option α) (quiet : ∀ call, writeCall call = true → select call = none) :
    ((HostCallLedger.calls (HostLocalCore.hostCallTable (nativeHost w)) (nativeHost w).data).filterMap select).Perm
      ((HostLocalHandoff.calls (nativeHost w)).filterMap select) := by
  have projected := (native_cpu_calls w checked fit raw).filterMap select
  have empty : ((physicalPackets (observed w)).map WritePacket.Inputs.call).filterMap select = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro call m
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp m
    exact quiet _ (packet_is_write row)
  simpa only [List.filterMap_append,empty,List.append_nil] using projected

/-- Every non-WRITE original ECALL has a matching original guarded receiver even when
the same segment contains dynamic WRITEs and physically padded packets. -/
theorem native_nonwrite_call (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) {call : HostCallChip.Message SP1Field}
    (cpu : call ∈ HostCallLedger.calls (HostLocalCore.hostCallTable (nativeHost w)) (nativeHost w).data)
    (nonwrite : call.code.toBitVec64 ≠ SyscallKind.write.code) : call ∈ HostLocalHandoff.calls (nativeHost w) := by
  rcases List.mem_append.mp ((native_cpu_calls w checked fit raw).mem_iff.mp cpu) with original | packet
  · exact original
  · obtain ⟨row, _, rfl⟩ := List.mem_map.mp packet
    exact (nonwrite (of_decide_eq_true (packet_is_write row))).elim

/-- Filtering the complete original HostCall inventory by the released WRITE code returns
exactly the active native receiver packets, preserving every physical occurrence. -/
theorem native_cpu_write_calls (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    ((HostCallLedger.calls (HostLocalCore.hostCallTable (nativeHost w)) (nativeHost w).data).filter writeCall).Perm
      ((physicalPackets (observed w)).map WritePacket.Inputs.call) := by
  let old := supervisor (observed w)
  let host := nativeHost w
  have seen := (observed_constraints w).mp checked
  have prior := supervisor_constraints _ seen
  have localOK := HostHintQueueBoundary.projected_constraints _ (HostFinalMemory.baseWitness_constraints _ (HostObserved.baseWitness_constraints old prior))
  obtain ⟨store,stored⟩ := native_persistent_queue w checked fit raw
  have specs := native_host_queue_specs checked fit raw stored
  have permitted := HostQueueCallProjection.calls_code_of_guarantees (includeVerify := true) host localOK (native_host_bytes w checked fit raw) specs
  have oldEmpty : (HostLocalHandoff.calls host).filter writeCall = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m mm yes
    exact HostReceiptProfile.ne_write (permitted m mm) (of_decide_eq_true yes)
  have filtered := (native_cpu_calls w checked fit raw).filter writeCall
  rw [List.filter_append, oldEmpty, List.nil_append] at filtered
  have all : (((physicalPackets (observed w)).map WritePacket.Inputs.call).filter writeCall) =
      ((physicalPackets (observed w)).map WritePacket.Inputs.call) := by
    apply List.filter_eq_self.mpr
    intro m inside
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp inside
    exact packet_is_write p
  rw [all] at filtered
  exact filtered

/-- A WRITE from the genuine CPU has an actual receiver and dispatcher, including an
unpublished descriptor or a zero-length buffer. The complete call and packet header survive. -/
theorem native_cpu_write_dispatch (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) {call : HostCallChip.Message SP1Field}
    (cpu : call ∈ HostCallLedger.calls (HostLocalCore.hostCallTable (nativeHost w)) (nativeHost w).data)
    (code : call.code.toBitVec64 = SyscallKind.write.code) :
    ∃ packet ∈ physicalPackets (observed w), packet.call = call ∧
      ∃ d ∈ physicalDispatches (observed w), d.request.header = packet.header := by
  have takes := native_cpu_write_calls w checked fit raw
  obtain ⟨packet,mp,eq⟩ := List.mem_map.mp (takes.mem_iff.mp (List.mem_filter.mpr ⟨cpu,decide_eq_true code⟩))
  obtain ⟨d,md,header⟩ := List.mem_map.mp ((native_dispatch_headers w checked fit raw).1.mem_iff.mp (List.mem_map_of_mem mp))
  exact ⟨packet,mp,eq,d,md,header⟩

end SP1Clean.Export.WriteObservationAssembly
