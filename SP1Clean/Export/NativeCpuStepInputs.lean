module

public import SP1Clean.Export.NativeCpuInduction
import SP1Clean.Soundness.HostHintReadSyscallExecution
import SP1Clean.Soundness.HostLocalCoreProgram
import SP1Clean.Soundness.SyscallInputs

/-! # Clock, running-state and instruction evidence at an original native CPU step -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore TimedGrounding HostHintReadCPU WriteSourceRegistry
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
variable {w : EnsembleWitness (assembly image source target final)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  LocalCore.tables HostLocalCore.tables

/-- Every original CPU constraint is retained by its physical native table projection. -/
theorem ReplayInputs.core_checked (h : ReplayInputs w) : (cpuCore w).Constraints :=
  HostLocalCore.localWitness_constraints _ (HostHintQueueBoundary.projected_constraints _
    (HostFinalMemory.baseWitness_constraints _ (HostObserved.baseWitness_constraints _ h.checked)))

/-- The native State walk and complete semantic event tape agree on clock time at every
position, including the extension after the terminal row. -/
theorem native_timeline_events (h : ReplayInputs w) (c : GroundingCarrier (cpuBoundary w)) :
    c.timeline = eventTimeline c.events source.clock := by
  have same : (cpuCore w).publicInput = (cpuBoundary w).publicInput := HostHintQueueBoundary.SourceWitness.localPublicInput (cpuBoundary w)
  have encoding := LocalCore.source_state_encoding_of_checks (cpuCore w) h.cpu.sourceChecks
  rw [same] at encoding
  apply ExecutionCarrier.timeline_eq_events c source.clock encoding.1
  intro event member
  have duration := (LocalCore.executionRows_advancing_of_orderingChannels (cpuCore w) h.core_checked h.cpu member).2
  rw [event.edge_setData (cpuCore w).data (cpuBoundary w).data,ExecutionRow.edge_eq_facts] at duration
  exact duration

/-- For a nonempty physical segment, the verified incoming exit flag permits execution.
A stopped source has identical State endpoints and therefore no strictly advancing rows. -/
theorem native_source_running (h : ReplayInputs w) (c : GroundingCarrier (cpuBoundary w)) (i : Fin c.ordered.length) :
    source.host.exitCode = none := by
  by_contra stopped
  have same : (cpuCore w).publicInput = (cpuBoundary w).publicInput := HostHintQueueBoundary.SourceWitness.localPublicInput (cpuBoundary w)
  have contract := LocalCore.public_contract_of_byte (cpuCore w) h.cpu.sourceChecks h.cpu.verifierByte
  rw [same] at contract
  have binding := contract.2.2.2 stopped
  have clock : StateMsg.timeNat (finalBoundaryStateMessage (cpuBoundary w).publicInput) =
      StateMsg.timeNat (initialBoundaryStateMessage (cpuBoundary w).publicInput) := by
    change clkNat (cpuBoundary w).publicInput.final_clk_high (cpuBoundary w).publicInput.final_clk_low =
      clkNat (cpuBoundary w).publicInput.init_clk_high (cpuBoundary w).publicInput.init_clk_low
    rw [binding.1,binding.2]
  have length := c.aligned.length_eq
  simp only [List.length_map] at length
  have nonempty : 0 < c.rows.length := length ▸ (Nat.zero_lt_of_lt i.isLt)
  have strict := c.timeline.strictMono_start nonempty
  rw [c.timeline_start,c.finalClock,clock] at strict
  exact Nat.lt_irrefl _ strict

/-- The genuine active syscall instruction satisfies its operand, clock and next-PC laws
from its own local constraints, actual Byte lookups and the original program ROM. -/
theorem native_syscall_contract (h : ReplayInputs w) (row : SyscallInstrsChip.Inputs SP1Field)
    (member : ExecutionRow.syscall row ∈ LocalCore.executionRows (cpuCore w))
    (currency : ∀ mp ∈ (syscallRowFacts row).memPulls, MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1) :
    SyscallInstrsChip.Spec row ∧ SyscallInstrsChip.PulledFacts row := by
  let core := cpuCore w
  have checked := h.core_checked
  have programBalance : core.BalancedChannel programChannel.toRaw :=
    Eq.mpr (congrArg BalancedInteractions (core_program_ledger (supervisor (observed w)))) h.program
  have program := LocalCore.program_guarantees_of_balance image source core checked programBalance
  have active : row ∈ activeSystemRows (LocalCore.systemTable core 3) (syscallInstrsRow core.data) (·.is_real) := by
    simpa [LocalCore.executionRows] using member
  obtain ⟨physical,physicalMem,eq,_⟩ := activeSystemRows_member _ _ _ active
  have contract := syscallInstrsRow_contract_of_component _ core.data (LocalCore.systemTable_component core 3)
    (core.same_data _ (LocalCore.systemTable_mem core 3)) (LocalCore.systemTable_constraints core checked 3)
    (h.cpu.byte _ (LocalCore.systemTable_mem core 3)) (program.2 _ (LocalCore.systemTable_mem core 3)) physicalMem (by rwa [eq])
  rw [eq] at contract
  exact contract

/-- The full physical syscall event satisfies the released row law and has the
same clock as its incoming State message, including the two low-clock limbs. -/
theorem native_syscall_event_law (h : ReplayInputs w) (row : SyscallInstrsChip.Inputs SP1Field)
    (live : ExecutionRow.syscall row ∈ LocalCore.executionRows (cpuCore w))
    (currency : ∀ mp ∈ (syscallRowFacts row).memPulls, MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1) :
    (syscallEventOfRow row).RowLaw ∧ (syscallEventOfRow row).clock = StateMsg.timeNat (SyscallInstrsChip.statePulledMessage row) := by
  have contract := native_syscall_contract h row live currency
  have active : row ∈ activeSystemRows (LocalCore.systemTable (cpuCore w) 3) (syscallInstrsRow (cpuCore w).data) (·.is_real) := by
    simpa [LocalCore.executionRows] using live
  obtain ⟨_,_,_,real⟩ := activeSystemRows_member _ _ _ active
  exact ⟨rowLaw_of_spec_and_pulledFacts row contract.1 contract.1.selectorsValid contract.2 real,
    syscallEvent_startsAt row (Fact.out (p := 2^24 < SP1Prime)) contract.1 real⟩

/-- An actual ECALL row fetches ECALL from the committed image. At its genuine incoming
cut, the native Memory receipts give precisely the registers the host interpreter reads. -/
theorem native_syscall_registers (h : ReplayInputs w) (c : GroundingCarrier (cpuBoundary w)) (valid : image.Valid)
    (i : Fin c.ordered.length) (row : SyscallInstrsChip.Inputs SP1Field) (atRow : c.ordered[i.val] = .syscall row)
    {current : ExecutionState} (atState : c.pairedTrajectory valid i.val = some current)
    (currency : ∀ mp ∈ (syscallRowFacts row).memPulls,
      LocalValueAt (c.trajectory valid) source.sail.realize c.timeline (MemoryMsg.locOf mp.1) mp.2 mp.1.value) :
    (image.toGuestProgram valid).fetchWord (StateMsg.pcBits (SyscallInstrsChip.statePulledMessage row)) = some Semantics.ECALL_ENC ∧
      (HostReadContext.ofSail current.sail).register 5 = some (Word.toBitVec64 (HostCallChip.message row).code) ∧
      (HostReadContext.ofSail current.sail).register 10 = some (Word.toBitVec64 (HostCallChip.message row).arg1) ∧
      (HostReadContext.ofSail current.sail).register 11 = some (Word.toBitVec64 (HostCallChip.message row).arg2) := by
  let old := supervisor (observed w)
  let host := hostWitness old
  have checked := HostHintQueueBoundary.projected_constraints _ (HostFinalMemory.baseWitness_constraints _
    (HostObserved.baseWitness_constraints _ h.checked))
  have balance : host.BalancedChannel programChannel.toRaw :=
    Eq.mpr (congrArg BalancedInteractions (host_core_ledger old _ (by simp [LocalCore.baseEnsemble,sp1Ensemble_channels]))) h.program
  have live := c.exhaustive.mem_iff.mp (atRow ▸ List.getElem_mem i.isLt)
  have active : row ∈ activeSystemRows (LocalCore.systemTable (HostLocalCore.localWitness host) 3)
      (syscallInstrsRow (HostLocalCore.localWitness host).data) (·.is_real) := by simpa [LocalCore.executionRows] using live
  rw [← HostLocalCore.hostCallTable_projection host] at active
  obtain ⟨env,enabled,rfl⟩ := List.mem_map.mp active
  have clock := native_carrier_clock (w := w) c i
  rw [atRow] at clock
  have reads := HostLocalCore.hostCall_registers valid host (HostHintReadLocal.source_program_silent source)
    checked balance env enabled (c.trajectory valid) source.sail.realize current.sail c.timeline i.val
    (congrArg (Option.map ExecutionState.sail) atState) clock currency
  have fetch := HostLocalCore.hostCall_program_committed valid host (HostHintReadLocal.source_program_silent source) checked balance env enabled
  exact ⟨(fetch.ecall_of_opcode rfl).1,reads⟩

end SP1Clean.Export.WriteObservationAssembly
