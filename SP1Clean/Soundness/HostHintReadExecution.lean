import SP1Clean.Soundness.HostHintReadInstructionExecution
import SP1Clean.Soundness.HostHintReadSyscallExecution
import SP1Clean.Soundness.LocalCoreHaltExecution

/-! # Closed grounding for the installed instruction, control, and hint assembly

Ordinary, SyscallInstrs, and legacy HALT rows all use the same paired Sail/host replay and the
complete physical Memory ledger. Source genesis, every event step/frame fact, and final frontier
currency follow from constraints and balance. No event-semantic premise remains. This is the
grounding stage: `HostHintReadExecutionPath` derives the installed assembly's local execution
soundness. Complete outgoing snapshot authentication, the full eight-call compiler, and the final
local-execution equivalence remain separate capstone obligations.
-/

namespace SP1Clean.Soundness.HostHintReadCPU

open Circuit Air.Flat Channels Semantics NativeCore HostHintReadLocal TimedGrounding

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]
variable {extra : List (Component (ZMod p))} [GroundingResources extra]

local instance executionLt24 : Fact (2 ^ 24 < p) := ⟨by have := Fact.out (p := 2 ^ 25 < p); omega⟩
local instance executionLt17 : Fact (2 ^ 17 < p) := ⟨by have := Fact.out (p := 2 ^ 25 < p); omega⟩

variable {image : ProgramImage} {source : ExecutionSnapshot}
  {final : HostHintQueue.State (ZMod p)} {bankFinal : HostState} {channels : List (RawChannel (ZMod p))}

variable [sourceRegistration : HostFinalMemory.Registration image source extra HostCallReceivers.available
    (HostHintReadLocal.sourceResources source.host.io.hints) channels]
  {sourceNames : HostFinalMemory.UniqueNames image source extra HostCallReceivers.available
    (HostHintReadLocal.sourceResources source.host.io.hints)}

/-- The original legacy HALT row binds the real zero syscall code, its 16-bit exit value,
its incoming clock and the ECALL instruction fetched from the public image. -/
structure HaltGroundingInputs (valid : image.Valid) (row : HaltChip.Inputs (ZMod p)) : Prop where
  code : Word.toBitVec64 row.x5_memory.prev_value = 0
  high : row.x10_memory.prev_value[1] = 0 ∧ row.x10_memory.prev_value[2] = 0 ∧ row.x10_memory.prev_value[3] = 0
  clock : ((row.state.clk_0_16 - 1) * (8 : ZMod p)⁻¹).val < 2 ^ 13 ∧ row.state.clk_16_24.val < 2 ^ 8
  fetch : (image.toGuestProgram valid).fetchWord (StateMsg.pcBits (HaltChip.statePulledMessage row)) = some Target.ECALL_ENC

/-- Legacy HALT obtains its complete local evidence from its own active row and committed Program lookup. -/
theorem halt_grounding_inputs (valid : image.Valid) (core : EnsembleWitness (LocalCore.ensemble (p := p) image source))
    (checked : core.Constraints) (ordering : LocalCore.OrderingChannels core)
    (programBalance : core.BalancedChannel programChannel.toRaw) {row : HaltChip.Inputs (ZMod p)}
    (member : ExecutionRow.halt row ∈ LocalCore.executionRows core) : HaltGroundingInputs valid row := by
  obtain ⟨code, high, clock⟩ := LocalCore.haltRows_staticFacts_of_byte core checked ordering.byte member
  exact ⟨code, high, clock, ((LocalCore.halt_program_committed_of_balance valid core checked programBalance member).ecall_of_opcode rfl).1⟩

/-- Original queue-boundary witness projection supplies the same checked legacy HALT inputs. -/
theorem source_halt_inputs (valid : image.Valid)
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames)
    (constraints : witness.Constraints) (balanced : HostHintQueueBoundary.Balanced witness)
    {row : HaltChip.Inputs (ZMod p)}
    (member : ExecutionRow.halt row ∈
      LocalCore.executionRows (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness))) :
    HaltGroundingInputs valid row := by
  apply halt_grounding_inputs valid _ (HostLocalCore.localWitness_constraints _ (HostHintQueueBoundary.projected_constraints witness constraints))
    (HostHintQueueBoundary.SourceWitness.orderingChannels witness constraints balanced) _ member
  change BalancedInteractions ((HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).interactionsWith _)
  rw [HostLocalCore.localWitness_program _ (source_program_silent source)]
  exact HostHintQueueBoundary.projected_core_balancedChannel witness balanced _
    (by simp [LocalCore.baseEnsemble, sp1Ensemble_channels])

omit [GroundingResources extra] in
/-- On its actual incoming paired state the legacy HALT changes the host exit code, parks
the Sail PC, and reaches the same successor as replay of the physically decoded event. -/
theorem GroundingCarrier.halt_step (valid : image.Valid)
    {witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames} (carrier : GroundingCarrier witness)
    (runningSource : source.host.exitCode = none) (timeline : carrier.timeline = eventTimeline carrier.events source.clock)
    {row : HaltChip.Inputs (ZMod p)}
    (evidence : HaltGroundingInputs valid row)
    (member : ExecutionRow.halt row ∈
      LocalCore.executionRows (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)))
    (pull : LocalStateTruth (image.toGuestProgram valid) (carrier.trajectory valid) carrier.timeline
      (haltRowFacts row).statePull)
    (currency : ∀ mp ∈ (haltRowFacts row).memPulls, MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1 ∧
      LocalValueAt (carrier.trajectory valid) source.sail.realize carrier.timeline (MemoryMsg.locOf mp.1) mp.2 mp.1.value)
    (n : ℕ) (time : StateMsg.timeNat (HaltChip.statePulledMessage row) = carrier.timeline.start n) :
    ∃ before after, carrier.pairedTrajectory valid n = some before ∧ carrier.pairedTrajectory valid (n + 1) = some after ∧
      ExecutionStep ⟨{ readOnly := image.readOnly }, p⟩ (image.toGuestProgram valid) before (.syscall (haltEventOfRow row)) after ∧
      after.sail = { before.sail with regs := before.sail.regs.insert LeanRV64D.Register.PC Machine.haltPc } ∧
      after.host.exitCode = some ((Word.toBitVec64 row.x10_memory.prev_value).setWidth 32) := by
  obtain ⟨m, state, present, atTime, pc, _⟩ := pull
  have same : m = n := start_injective carrier.timeline (atTime.symm.trans time)
  subst m
  change (carrier.pairedTrajectory valid n).map ExecutionState.sail = some state at present
  obtain ⟨whole, paired, sail⟩ := Option.map_eq_some_iff.mp present
  have before : carrier.trajectory valid n = some whole.sail := by
    simp only [GroundingCarrier.trajectory, paired, Option.map_some]
  have atPc : whole.sail.regs.get? LeanRV64D.Register.PC =
      some (StateMsg.pcBits (HaltChip.statePulledMessage row)) := by rwa [sail]
  have running := replayEvents?_running_of_fetch runningSource paired atPc evidence.fetch
  have atIndex := ExecutionCarrier.ordered_at carrier member time
  have covered : n ≤ carrier.events.length := by
    have bound := (List.getElem?_eq_some_iff.mp atIndex).1
    simpa only [ExecutionCarrier.events, List.length_map] using Nat.le_of_lt bound
  have currentTime : whole.clock = carrier.timeline.start n := by
    rw [timeline, eventTimeline_start_le _ _ _ covered]
    exact replayEvents?_clock paired
  have step := HaltChip.executionStep_of_currency row ⟨{ readOnly := image.readOnly }, p⟩ rfl _ whole
    evidence.code evidence.high running (currentTime.trans time.symm) atPc evidence.fetch before time currency
  refine ⟨whole, _, paired, ?_, step, rfl, rfl⟩
  change ExecutionCarrier.pairedTrajectory carrier _ _ _ (n + 1) = _
  rw [ExecutionCarrier.pairedTrajectory_succ carrier _ _ _ member time]
  change (carrier.pairedTrajectory valid n).bind _ = _
  rw [paired, Option.bind_some]
  exact step.replay

omit [GroundingResources extra] in
/-- The retained legacy HALT table also executes on the complete carrier. Its existing
16-bit exit restriction follows from its own assertions; no stronger HALT domain is claimed. -/
theorem GroundingCarrier.halt_engineFacts (valid : image.Valid)
    {witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames} (carrier : GroundingCarrier witness)
    (runningSource : source.host.exitCode = none) (timeline : carrier.timeline = eventTimeline carrier.events source.clock)
    {row : HaltChip.Inputs (ZMod p)}
    (evidence : HaltGroundingInputs valid row)
    (member : ExecutionRow.halt row ∈
      LocalCore.executionRows (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)))
    (noWords : wordsAt witness.data (TransitionView.readIndexedActiveRows HintReadCoverage.variants HintReadCoverage.view
      (wordTables (HostHintQueueBoundary.projected witness))) (.halt row) = []) :
    LocalStepFact (image.toGuestProgram valid) (carrier.trajectory valid) source.sail.realize carrier.timeline
        (eventFacts witness.data (TransitionView.readIndexedActiveRows HintReadCoverage.variants HintReadCoverage.view
          (wordTables (HostHintQueueBoundary.projected witness))) (.halt row)) ∧
      FrameFact (image.toGuestProgram valid) (carrier.trajectory valid) source.sail.realize carrier.timeline
        (eventFacts witness.data (TransitionView.readIndexedActiveRows HintReadCoverage.variants HintReadCoverage.view
          (wordTables (HostHintQueueBoundary.projected witness))) (.halt row)) := by
  simp only [eventFacts, noWords, List.map_nil, List.append_nil]
  change LocalStepFact _ _ _ _ (haltRowFacts row) ∧ FrameFact _ _ _ _ (haltRowFacts row)
  apply halt_engineFacts_of_currencyStep row evidence.clock _ _ _ _
    (fun n time => ExecutionCarrier.originalTimeStep carrier member n time)
  intro pull currency n time
  obtain ⟨before, after, paired, successor, _, parked, _⟩ :=
    carrier.halt_step valid runningSource timeline evidence member pull currency n time
  simp only [GroundingCarrier.trajectory, paired, successor, Option.map_some, parked]

/-- The original queue-boundary assembly supplies both step and frame evidence at every
physical CPU row of its carrier. -/
theorem GroundingCarrier.event_engineFacts (valid : image.Valid)
    {witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames} (carrier : GroundingCarrier witness)
    (constraints : witness.Constraints) (balanced : HostHintQueueBoundary.Balanced witness)
    (event : ExecutionRow p) (member : event ∈ LocalCore.executionRows (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness))) :
    let facts := eventFacts witness.data (TransitionView.readIndexedActiveRows HintReadCoverage.variants HintReadCoverage.view
      (wordTables (HostHintQueueBoundary.projected witness))) event
    LocalStepFact (image.toGuestProgram valid) (carrier.trajectory valid) source.sail.realize carrier.timeline facts ∧
      FrameFact (image.toGuestProgram valid) (carrier.trajectory valid) source.sail.realize carrier.timeline facts := by
  cases event with
  | instruction row =>
    exact carrier.instruction_engineFacts valid (carrier.source_running constraints balanced member) member
      (source_instruction_inputs valid witness constraints balanced member)
      (source_wordsAt_nil_of_not_read witness constraints balanced _ member (fun _ impossible => by cases impossible))
  | syscall row => exact carrier.syscall_engineFacts valid constraints balanced member
  | halt row =>
    exact carrier.halt_engineFacts valid (carrier.source_running constraints balanced member) (carrier.timeline_events constraints balanced)
      (source_halt_inputs valid witness constraints balanced member) member
      (source_wordsAt_nil_of_not_read witness constraints balanced _ member (fun _ impossible => by cases impossible))

/-- Raw constraints and balance now discharge every event's timed grounding obligations.
The result authenticates all operand values and the final State/Memory frontier on actual
paired replay, including empty local segments. Complete outgoing snapshot binding is separate. -/
theorem GroundingCarrier.ground (valid : image.Valid)
    {witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames} (carrier : GroundingCarrier witness)
    (constraints : witness.Constraints) (balanced : HostHintQueueBoundary.Balanced witness) :
    (∀ event ∈ LocalCore.executionRows (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)),
      LocalStateTruth (image.toGuestProgram valid) (carrier.trajectory valid) carrier.timeline (event.facts witness.data).statePull ∧
      ∀ pull ∈ (eventFacts witness.data (TransitionView.readIndexedActiveRows HintReadCoverage.variants HintReadCoverage.view
          (wordTables (HostHintQueueBoundary.projected witness))) event).memPulls,
        MemoryMsg.isU64 pull.1 ∧ MemoryMsg.ClkBound pull.1 ∧
          LocalValueAt (carrier.trajectory valid) source.sail.realize carrier.timeline (MemoryMsg.locOf pull.1) pull.2 pull.1.value) ∧
      LocalStateTruth (image.toGuestProgram valid) (carrier.trajectory valid) carrier.timeline
        (finalBoundaryStateMessage witness.publicInput) ∧
      (∀ loc message, LocalCore.memoryFinalFrontier (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)) loc = some message →
        LocalValueAt (carrier.trajectory valid) source.sail.realize carrier.timeline loc
          (StateMsg.timeNat (finalBoundaryStateMessage witness.publicInput)) message.value) := by
  apply carrier.ground_of_steps valid constraints balanced _ (carrier.trajectory_zero valid)
  exact carrier.event_engineFacts valid constraints balanced

end SP1Clean.Soundness.HostHintReadCPU
