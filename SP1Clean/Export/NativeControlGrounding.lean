module

public import SP1Clean.Export.NativeCpuGrounding
import SP1Clean.Export.NativeWriteCallCoverage
import SP1Clean.Export.NativeSyscallReplay

/-! # Native ECALL coverage by the five control receivers and the guarded hint rows -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU HostHintReadLocal WriteSourceRegistry WriteEffects
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- A queue operation matches the complete physical CPU call and belongs to a guarded
HINT_READ or HINT_LEN table. The index distinguishes read and the two length selectors. -/
@[expose] def QueueMatches (w : EnsembleWitness (native image source target)) (r : SyscallInstrsChip.Inputs SP1Field)
    (q : HostQueueOrder.Row (p := SP1Prime)) : Prop :=
  q ∈ HostQueueOrder.activeRows (queueTables (nativeHost w)) ∧ HostCallChip.message r = HostQueueCPUOrder.call q

private theorem original_call {row : SyscallInstrsChip.Inputs SP1Field}
    (member : ExecutionRow.syscall row ∈ LocalCore.executionRows (cpuCore w)) :
    HostCallChip.message row ∈ HostCallLedger.calls (HostLocalCore.hostCallTable (nativeHost w)) (nativeHost w).data := by
  let host := nativeHost w
  change ExecutionRow.syscall row ∈ LocalCore.executionRows (HostLocalCore.localWitness host) at member
  have active : row ∈ activeSystemRows (LocalCore.systemTable (HostLocalCore.localWitness host) 3)
      (syscallInstrsRow (HostLocalCore.localWitness host).data) (·.is_real) := by simpa [LocalCore.executionRows] using member
  rw [← HostLocalCore.hostCallTable_projection host] at active
  obtain ⟨env, present, rfl⟩ := List.mem_map.mp active
  exact List.mem_map_of_mem (f := HostCallLedger.call) present

/-- A non-WRITE native call matches an active hint or has a fully executable control receiver. -/
theorem native_control_or_queue (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {row : SyscallInstrsChip.Inputs SP1Field} (member : ExecutionRow.syscall row ∈ LocalCore.executionRows (cpuCore w))
    (nonwrite : (HostCallChip.message row).code.toBitVec64 ≠ SyscallKind.write.code) :
    (∃ q, QueueMatches w row q) ∨
      ((HostCallChip.message row).code.toBitVec64 ≠ SyscallKind.hintRead.code ∧
      ∀ (current : ExecutionState), current.host.exitCode = none →
        (HostReadContext.ofSail current.sail).register 5 = some (Word.toBitVec64 (HostCallChip.message row).code) →
        (HostReadContext.ofSail current.sail).register 10 = some (Word.toBitVec64 (HostCallChip.message row).arg1) →
        (HostReadContext.ofSail current.sail).register 11 = some (Word.toBitVec64 (HostCallChip.message row).arg2) →
        ∃ execution, current.host.run (FormalModel.Shard.policy SP1Prime image) (.ofSail current.sail) = some execution ∧
          execution.result = Word.toBitVec64 (HostCallChip.message row).result ∧ execution.effect.write = none) := by
  have h := native_replay_inputs w checked fit raw
  have prior := native_nonwrite_call w checked fit raw (original_call (w := w) member) nonwrite
  have constraints := HostHintQueueBoundary.projected_constraints _ (HostFinalMemory.baseWitness_constraints _
    (HostObserved.baseWitness_constraints _ h.checked))
  rcases HostQueueCallProjection.calls_run_or_queue_of_guarantees (includeVerify := true) (nativeHost w) constraints
    (native_host_bytes w checked fit raw) _ prior with queue | control
  · exact Or.inl queue
  · exact Or.inr ⟨control.1, fun current running x5 x10 x11 => control.2 current.host running _ rfl _ ⟨x5,x10,x11⟩⟩

/-- Every non-WRITE ECALL either matches a concrete hint row or is grounded completely
by its control receiver. Its return and actual paired successor come from host execution. -/
theorem native_control_grounding (valid : image.Valid) (c : GroundingCarrier (cpuBoundary w))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (i : Fin c.ordered.length) {row : SyscallInstrsChip.Inputs SP1Field} (atRow : c.ordered[i.val] = .syscall row)
    (nonwrite : (HostCallChip.message row).code.toBitVec64 ≠ SyscallKind.write.code) :
    (∃ q, QueueMatches w row q) ∨
      let facts := eventFacts (cpuBoundary w).data (cpuWords w) (.syscall row)
      LocalStepFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline facts ∧
        FrameFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline facts := by
  have member := c.exhaustive.mem_iff.mp (atRow ▸ List.getElem_mem i.isLt)
  rcases native_control_or_queue checked fit raw member nonwrite with queue | ⟨notRead,dispatch⟩
  · exact Or.inl queue
  right
  have h := native_replay_inputs w checked fit raw
  have noWords := native_nonread_words checked fit raw (.syscall row) member (fun r eq => (ExecutionRow.syscall.inj eq) ▸ notRead)
  apply c.syscall_engineFacts_of_effects valid (.syscall row) member row rfl (h.syscall_grounding _ row member valid)
  intro pull currency
  have time := native_carrier_clock (w := w) c i
  rw [atRow] at time
  have incoming := pull
  obtain ⟨n,state,present,when_,_⟩ := pull
  have same := start_injective c.timeline (when_.symm.trans time)
  subst n
  obtain ⟨current, paired, _⟩ := Option.map_eq_some_iff.mp present
  have cut := native_syscall_replay h valid c i row atRow paired incoming
    (fun mp inside => currency mp (List.mem_append_left _ inside))
  obtain ⟨execution,ran,out,noWrite⟩ := dispatch current cut.running cut.registers.1 cut.registers.2.1 cut.registers.2.2
  obtain ⟨after,step⟩ := cut.step ran out
  rw [atRow] at step
  refine ⟨i.val,current,_,atRow ▸ List.getElem?_eq_getElem i.isLt,paired,after,step,?_,?_⟩
  · intro word inside
    change word ∈ wordsAt (cpuBoundary w).data (cpuWords w) (.syscall row) at inside
    rw [noWords] at inside
    exact (List.not_mem_nil inside).elim
  · intro cell _
    simp only [locContent, HostExecution.apply, HostEffect.applyMemory, noWrite]
    rfl

/-- The remaining timed grounding obligations are the actual matched HINT_LEN and
HINT_READ rows on the chronological CPU tape, including the empty-queue length case. -/
theorem SailWrites.ground_of_hint_rows {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (hints : ∀ (i : Fin c.ordered.length) (row : SyscallInstrsChip.Inputs SP1Field), c.ordered[i.val] = .syscall row →
      ∀ q, QueueMatches w row q → PrefixSteps c valid i.val →
      let facts := eventFacts (cpuBoundary w).data (cpuWords w) (.syscall row)
      LocalStepFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline facts ∧
        FrameFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline facts) :
    PrefixSteps c valid c.ordered.length ∧
    LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline (finalBoundaryStateMessage (cpuBoundary w).publicInput) ∧
    ∀ loc msg, LocalCore.memoryFinalFrontier (cpuCore w) loc = some msg →
      LocalValueAt (c.trajectory valid) source.sail.realize c.timeline loc (StateMsg.timeNat (finalBoundaryStateMessage (cpuBoundary w).publicInput)) msg.value := by
  apply writes.ground_of_syscalls checked fit raw
  intro i row atRow nonwrite earlier
  rcases native_control_grounding valid c checked fit raw i atRow nonwrite with ⟨q,matched⟩ | grounded
  · exact hints i row atRow q matched earlier
  · exact grounded

end SP1Clean.Export.WriteObservationAssembly
