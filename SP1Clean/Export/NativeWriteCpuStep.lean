import SP1Clean.Export.NativeCpuStepInputs
import SP1Clean.Export.NativeWriteHookReplay
import SP1Clean.Soundness.SyscallRunEvent

/-! # Complete architectural WRITE transitions on the reconstructed physical CPU -/

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU WriteEffects
private abbrev F := ZMod SP1Prime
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

/-- The concrete receipt, real ECALL registers and real host at the incoming cut determine
the semantic WRITE event and its successor on the same trajectory. Every RAM cell is framed. -/
theorem SailWrites.cpu_step {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch F)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} (writes : SailWrites w valid c ds paths position)
    (h : ReplayInputs w) (k : Fin ds.length) (earlier : PrefixSteps c valid (position k).val) :
    let i := position k
    let cpu := c.ordered[i.val]
    let facts := eventFacts (cpuBoundary w).data (cpuWords w) cpu
    LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline facts.statePull →
    (∀ mp ∈ facts.memPulls, MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1 ∧
      LocalValueAt (c.trajectory valid) source.sail.realize c.timeline (MemoryMsg.locOf mp.1) mp.2 mp.1.value) →
    ∃ current bytes next, c.pairedTrajectory valid i.val = some current ∧ c.pairedTrajectory valid (i.val+1) = some next ∧
      paths.writeBytes? image source ds[k.val] = some bytes ∧ ds[k.val].route.Effect current.host bytes next.host ∧
      ExecutionStep (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) current cpu.event next ∧
      ∀ cell : RamCell, locContent next.sail (.ram cell) = locContent current.sail (.ram cell) := by
  intro i cpu facts pull currency
  let d := ds[k.val]
  let policy := FormalModel.Shard.policy SP1Prime image
  obtain ⟨current,bytes,host,before,_,read,effect,executed⟩ := writes.execute k earlier
  obtain ⟨_,row,ordered,code,descriptor,address,result⟩ := writes.atCall k
  have atRow : cpu = .syscall row := ordered
  have live : ExecutionRow.syscall row ∈ LocalCore.executionRows (cpuCore w) :=
    c.exhaustive.mem_iff.mp (ordered ▸ List.getElem_mem i.isLt)
  have original (mp) (member : mp ∈ (syscallRowFacts row).memPulls) :
      MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1 ∧
        LocalValueAt (c.trajectory valid) source.sail.realize c.timeline (MemoryMsg.locOf mp.1) mp.2 mp.1.value := by
    apply currency mp
    apply List.mem_append_left
    rw [atRow]; exact member
  have ⟨fetched,registers⟩ := native_syscall_registers h c valid i row ordered before (fun mp me => (original mp me).2.2)
  have law := native_syscall_event_law h row live (fun mp me => ⟨(original mp me).1,(original mp me).2.1⟩)
  have time := native_carrier_clock (w := w) c i
  rw [ordered] at time
  change StateMsg.timeNat (SyscallInstrsChip.statePulledMessage row) = c.timeline.start i.val at time
  have truth : LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline (syscallRowFacts row).statePull := by
    change LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline (cpu.facts (cpuBoundary w).data).statePull at pull
    rw [atRow] at pull
    exact pull
  have pc := paired_pc valid before (r := syscallRowFacts row) time truth
  let execution : HostExecution := ⟨.write,d.request.header.descriptor.toBitVec64,d.request.header.address.toBitVec64,
    SyscallKind.write.code,⟨host,none⟩⟩
  have fixed : Word.toBitVec64 (#v[2,0,0,0] : Word F) = SyscallKind.write.code := by decide
  have running := replayEvents?_running_of_fetch (native_source_running h c i) before pc fetched
  have ran : current.host.run policy (.ofSail current.sail) = some execution := by
    apply (HostState.run_eq_some_iff ..).mpr
    exact ⟨running,registers.1.trans (congrArg some ((congrArg Word.toBitVec64 code).trans fixed)),
      registers.2.1.trans (congrArg some (congrArg Word.toBitVec64 descriptor)),
      registers.2.2.trans (congrArg some (congrArg Word.toBitVec64 address)),rfl,executed⟩
  have out : execution.result = Word.toBitVec64 (HostCallChip.message row).result := by rw [result,code]; exact fixed.symm
  have label := syscall_event_of_run row current.host policy _ execution registers ran out law.1 current.clock
    ((current_time h valid before).trans (time.symm.trans law.2.symm))
  let next : ExecutionState := ⟨execution.apply current.sail (StateMsg.pcBits (SyscallInstrsChip.statePulledMessage row)),host,
    current.clock + Machine.syscallSchedule.duration⟩
  have step : ExecutionStep policy (image.toGuestProgram valid) current cpu.event next := by
    have atPc : current.sail.regs.get? LeanRV64D.Register.PC = some (StateMsg.pcBits (SyscallInstrsChip.statePulledMessage row)) := pc
    have actual := HostState.step_of_run atPc fetched ran current.clock
    rw [label] at actual
    rw [atRow]
    exact .syscall actual
  have successor : c.pairedTrajectory valid (i.val+1) = some next := by
    change ExecutionCarrier.pairedTrajectory c _ _ _ _ = _
    have member := c.exhaustive.mem_iff.mp (List.getElem_mem i.isLt)
    rw [ExecutionCarrier.pairedTrajectory_succ c _ _ _ member (c.time_of_ordered_at (List.getElem?_eq_getElem i.isLt))]
    change (c.pairedTrajectory valid i.val).bind _ = _
    rw [before,Option.bind_some]
    exact step.replay
  exact ⟨current,bytes,next,before,successor,read,effect,step,fun _ => rfl⟩

end SP1Clean.Export.WriteObservationAssembly
