module

public import SP1Clean.Export.NativeCpuStepInputs
import SP1Clean.Soundness.SyscallRunEvent

/-! # Labeled ECALL steps on the reconstructed native CPU and paired Sail/host replay -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU WriteEffects
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] WriteSourceRegistry.withSources preprocessing assembly SnapshotMemoryEnsemble.inventory
  OrderedMemoryEnsemble.Inventory.views HostLocalCore.tables LocalCore.tables

private theorem paired_pc {c : GroundingCarrier (cpuBoundary w)} (valid : image.Valid) {i : Fin c.ordered.length}
    {current : ExecutionState} (before : c.pairedTrajectory valid i.val = some current) {r : RowFacts SP1Prime}
    (clock : StateMsg.timeNat r.statePull = c.timeline.start i.val)
    (truth : LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline r.statePull) :
    current.sail.regs.get? LeanRV64D.Register.PC = some (StateMsg.pcBits r.statePull) := by
  obtain ⟨n,sail,there,when_,pc,_,_⟩ := truth
  obtain rfl := start_injective c.timeline (when_.symm.trans clock)
  have same : sail = current.sail := Option.some.inj (there.symm.trans (congrArg (Option.map ExecutionState.sail) before))
  exact same ▸ pc

private theorem current_time (h : ReplayInputs w) {c : GroundingCarrier (cpuBoundary w)} (valid : image.Valid)
    {i : Fin c.ordered.length} {current : ExecutionState} (before : c.pairedTrajectory valid i.val = some current) :
    current.clock = c.timeline.start i.val := by
  have covered : i.val ≤ c.events.length := by simpa only [ExecutionCarrier.events,List.length_map] using i.isLt.le
  rw [native_timeline_events h c,eventTimeline_start_le _ _ _ covered]
  exact replayEvents?_clock before

/-- Evidence at one actual ECALL cut. Its register reads, decoded label and clock all
come from the same native CPU occurrence and the same incoming paired state. -/
structure SyscallReplay (valid : image.Valid) (c : GroundingCarrier (cpuBoundary w)) (i : Fin c.ordered.length)
    (row : SyscallInstrsChip.Inputs SP1Field) (current : ExecutionState) : Prop where
  atRow : c.ordered[i.val] = .syscall row
  paired : c.pairedTrajectory valid i.val = some current
  running : current.host.exitCode = none
  pc : current.sail.regs.get? LeanRV64D.Register.PC = some (StateMsg.pcBits (SyscallInstrsChip.statePulledMessage row))
  fetch : (image.toGuestProgram valid).fetchWord (StateMsg.pcBits (SyscallInstrsChip.statePulledMessage row)) = some Semantics.ECALL_ENC
  registers : (HostReadContext.ofSail current.sail).register 5 = some (Word.toBitVec64 (HostCallChip.message row).code) ∧
    (HostReadContext.ofSail current.sail).register 10 = some (Word.toBitVec64 (HostCallChip.message row).arg1) ∧
    (HostReadContext.ofSail current.sail).register 11 = some (Word.toBitVec64 (HostCallChip.message row).arg2)
  law : (syscallEventOfRow row).RowLaw
  clock : current.clock = (syscallEventOfRow row).clock

/-- The committed opcode, grounded ECALL operands and timed State edge provide all
row evidence used by every guarded host receiver to realize the next labeled step. -/
theorem native_syscall_replay (h : ReplayInputs w) (valid : image.Valid) (c : GroundingCarrier (cpuBoundary w))
    (i : Fin c.ordered.length) (row : SyscallInstrsChip.Inputs SP1Field) (atRow : c.ordered[i.val] = .syscall row)
    {current : ExecutionState} (before : c.pairedTrajectory valid i.val = some current)
    (pull : LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline (syscallRowFacts row).statePull)
    (currency : ∀ mp ∈ (syscallRowFacts row).memPulls, MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1 ∧
      LocalValueAt (c.trajectory valid) source.sail.realize c.timeline (MemoryMsg.locOf mp.1) mp.2 mp.1.value) :
    SyscallReplay valid c i row current := by
  have live := c.exhaustive.mem_iff.mp (atRow ▸ List.getElem_mem i.isLt)
  obtain ⟨fetch, registers⟩ := native_syscall_registers h c valid i row atRow before (fun mp me => (currency mp me).2.2)
  have law := native_syscall_event_law h row live (fun mp me => ⟨(currency mp me).1,(currency mp me).2.1⟩)
  have time := native_carrier_clock (w := w) c i
  rw [atRow] at time
  have pc := paired_pc valid before (r := syscallRowFacts row) time pull
  exact ⟨atRow, before, replayEvents?_running_of_fetch (native_source_running h c i) before pc fetch,
    pc, fetch, registers, law.1, (current_time h valid before).trans (time.symm.trans law.2.symm)⟩

/-- A concrete run of the host interpreter with the receiver's physical result produces
the complete ECALL transition and the very next paired state in this trace. -/
theorem SyscallReplay.step {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {i : Fin c.ordered.length}
    {row : SyscallInstrsChip.Inputs SP1Field} {current : ExecutionState} (cut : SyscallReplay valid c i row current)
    {execution : HostExecution}
    (ran : current.host.run (FormalModel.Shard.policy SP1Prime image) (.ofSail current.sail) = some execution)
    (out : execution.result = Word.toBitVec64 (HostCallChip.message row).result) :
    let next : ExecutionState := ⟨execution.apply current.sail (StateMsg.pcBits (SyscallInstrsChip.statePulledMessage row)),
      execution.effect.state, current.clock + Machine.syscallSchedule.duration⟩
    c.pairedTrajectory valid (i.val+1) = some next ∧
      ExecutionStep (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) current c.ordered[i.val].event next := by
  intro next
  have label := syscall_event_of_run row current.host _ _ execution cut.registers ran out cut.law current.clock cut.clock
  have actual := HostState.step_of_run cut.pc cut.fetch ran current.clock
  rw [label] at actual
  have step : ExecutionStep (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) current c.ordered[i.val].event next := by
    rw [cut.atRow]
    exact .syscall actual
  refine ⟨?_, step⟩
  change ExecutionCarrier.pairedTrajectory c _ _ _ _ = _
  have member := c.exhaustive.mem_iff.mp (List.getElem_mem i.isLt)
  rw [ExecutionCarrier.pairedTrajectory_succ c _ _ _ member (c.time_of_ordered_at (List.getElem?_eq_getElem i.isLt))]
  change (c.pairedTrajectory valid i.val).bind _ = _
  rw [cut.paired,Option.bind_some]
  exact step.replay

end SP1Clean.Export.WriteObservationAssembly
