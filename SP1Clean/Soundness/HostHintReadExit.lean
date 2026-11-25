import SP1Clean.Soundness.HostHintReadHostAgreement
import SP1Clean.Soundness.LocalCoreExit
import SP1Clean.Math.WordEquality

/-! # Public Exit values on the installed complete execution

The host auxiliaries are Exit-silent, so the complete installed ledger preserves the original
local Exit accounting even though its Memory ledger cannot be projected. A genuine terminal
HALT therefore binds the public field to the concrete host's canonical 32-bit exit. Running and
HALT-zero remain distinct in the path. `HostHintReadTerminalAgreement` connects the separate
terminal receipt's supplied optional status to this same execution.
-/

namespace SP1Clean.Soundness.HostHintReadCPU

open Circuit Air.Flat Channels Semantics NativeCore HostHintReadLocal

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]
variable {extra : List (Component (ZMod p))} [GroundingResources extra]
local instance exitLt24 : Fact (2 ^ 24 < p) := ⟨by have := Fact.out (p := 2 ^ 25 < p); omega⟩
local instance exitLt17 : Fact (2 ^ 17 < p) := ⟨by have := Fact.out (p := 2 ^ 25 < p); omega⟩

variable {image : ProgramImage} {source : ExecutionSnapshot}
  {final : HostHintQueue.State (ZMod p)} {bankFinal : HostState} {channels : List (RawChannel (ZMod p))}
variable [sourceRegistration : HostFinalMemory.Registration image source extra HostCallReceivers.available
    (HostHintReadLocal.sourceResources source.host.io.hints) channels]
  {sourceNames : HostFinalMemory.UniqueNames image source extra HostCallReceivers.available
    (HostHintReadLocal.sourceResources source.host.io.hints)}

/-- The original resource and host tables are silent on the numerical Exit protocol. -/
theorem source_exit_silent :
    ∀ component ∈ (HostHintReadHandoff.receiver (p := p) :: HostCallReceivers.available).map (·.component) ++
      (HostHintReadHandoff.wordResources ++ (sourceResources source.host.io.hints ++ extra)),
      exitChannel.toRaw ∉ component.circuit.channels := by
  have checked : ((HostHintReadHandoff.receiver (p := p) :: HostCallReceivers.available).map
      (fun view : HostLocalHandoff.Receiver (p := p) => view.component) ++
      (HostHintReadHandoff.wordResources ++ (sourceResources source.host.io.hints ++ extra))).all
      (fun component => !(component.circuit.channels.map RawChannel.name).contains
        (exitChannel (p := p)).toRaw.name) = true :=
      by exact GroundingResources.quiet (extra := extra) exitChannel.toRaw (by simp [groundingChannels])
  intro component member used
  have silent := List.all_eq_true.mp checked component member
  rw [List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)] at silent
  contradiction

/-- The complete original Exit ledger, including all gate-zero rows, is retained by the
local-core projection below the host handler and resource tables. -/
theorem local_exit_interactions
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames) :
    (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).interactionsWith exitChannel.toRaw =
      (HostHintQueueBoundary.projected witness).interactionsWith exitChannel.toRaw :=
  HostLocalCore.localWitness_other _ exitChannel.toRaw
    (by simp [LocalCore.baseEnsemble, sp1Ensemble_channels])
    (by simp [exitChannel, HostCallChip.channel, Channel.toRaw])
    (by simp [exitChannel, WritePermissionProvider.channel, Channel.toRaw]) source_exit_silent

/-- Exit balance projects from the full installed witness, independently of Memory balance. -/
theorem source_exit_balance
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames)
    (balanced : HostHintQueueBoundary.Balanced witness) :
    (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).BalancedChannel exitChannel.toRaw := by
  change BalancedInteractions ((HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).interactionsWith _)
  rw [local_exit_interactions witness]
  exact HostHintQueueBoundary.projected_core_balancedChannel witness balanced _
    (by simp [LocalCore.baseEnsemble, sp1Ensemble_channels])

private theorem halt_selector (row : SyscallInstrsChip.Inputs (ZMod p))
    (spec : SyscallInstrsChip.Spec row) (real : row.is_real = 1)
    (zero : (syscallEventOfRow row).rawCode = 0) : row.is_halt = 1 := by
  have selectors := spec.selectorsValid
  have id : (syscallEventOfRow row).syscallId = 0 := by
    simp only [Machine.CoreSyscallEvent.syscallId, zero]
    rfl
  have field : SyscallInstrsChip.syscallId row = ((SyscallInstrsChip.haltCode : ℕ) : ZMod p) :=
    (syscallId_field_iff row selectors real (by decide : 0 < 256)).mp id
  have selected : row.is_halt_zero.result = 1 := by
    rw [(selectors.2.1 real).1, ite_eq_left field]
  rw [selectors.2.2.2.1, selected, real, one_mul]

omit [GroundingResources extra] in
/-- The real HALT control row on a CPU carrier binds the event argument to the public Exit value.
The integer-word and program evidence belongs to the actual incoming occurrence. -/
theorem GroundingCarrier.halt_field_of_channels
    {witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames} (carrier : GroundingCarrier witness)
    (checked : (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).Constraints)
    (ordering : LocalCore.OrderingChannels (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)))
    (programBalance : (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).BalancedChannel programChannel.toRaw)
    (exitBalance : (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).BalancedChannel exitChannel.toRaw)
    (words : ∀ row ∈ carrier.ordered, ∀ mp ∈ (row.facts witness.data).memPulls, MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1)
    {call : Machine.CoreSyscallEvent} (member : .syscall call ∈ carrier.events)
    (zero : call.rawCode = 0) : (call.arg1.toNat : ZMod p) = witness.publicInput.exit_code := by
  obtain ⟨event,eventMem,same⟩ := List.mem_map.mp member
  have actual := carrier.exhaustive.mem_iff.mp eventMem
  have original := words event eventMem
  cases event with
  | instruction row => cases same
  | halt row =>
    cases Machine.ExecutionEvent.syscall.inj same
    have active : row ∈ activeSystemRows
        (LocalCore.systemTable (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)) 2)
        (haltRow (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).data) (·.is_real) := by simpa [LocalCore.executionRows] using actual
    have small : Word.isU64 row.x10_memory.prev_value := (original (HaltChip.memPulledMessage row row.x10_memory 10,
      StateMsg.timeNat (HaltChip.statePulledMessage row))
      (by simp [ExecutionRow.facts, haltRowFacts, HaltChip.memoryPairs])).1
    have emitted := LocalCore.halt_exit_code _ checked exitBalance active
    rw [HaltChip.exitMessage, Word.reduce_eq_toBitVec64 _ small] at emitted
    rw [HostLocalCore.localWitness_publicInput, HostHintQueueBoundary.projected_publicInput] at emitted
    exact emitted
  | syscall row =>
    cases Machine.ExecutionEvent.syscall.inj same
    have active : row ∈ activeSystemRows
        (LocalCore.systemTable (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)) 3)
        (syscallInstrsRow (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).data) (·.is_real) := by simpa [LocalCore.executionRows] using actual
    obtain ⟨physical, physicalMem, rowEq, real⟩ := activeSystemRows_member _ _ _ active
    have program := LocalCore.program_guarantees_of_balance image source _ checked programBalance
    have contract := syscallInstrsRow_contract_of_component _
      (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).data (LocalCore.systemTable_component _ 3)
      ((HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).same_data _ (LocalCore.systemTable_mem _ 3))
      (LocalCore.systemTable_constraints _ checked 3)
      (ordering.byte _ (LocalCore.systemTable_mem _ 3))
      (program.2 _ (LocalCore.systemTable_mem _ 3)) physicalMem (by rwa [rowEq])
    rw [rowEq] at contract
    have selected := halt_selector row contract.1 real zero
    have small : Word.isU64 row.op_b_memory.prev_value :=
      (syscallRowFacts_currency_split row original).2.1.1
    have emitted := LocalCore.syscall_exit_code _ checked exitBalance active selected
    rw [SyscallInstrsChip.exitMessage, Word.reduce_eq_toBitVec64 _ small] at emitted
    rw [HostLocalCore.localWitness_publicInput, HostHintQueueBoundary.projected_publicInput] at emitted
    exact emitted

private theorem GroundingCarrier.halt_field (valid : image.Valid)
    {witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames} (carrier : GroundingCarrier witness)
    (constraints : witness.Constraints) (balanced : HostHintQueueBoundary.Balanced witness)
    {call : Machine.CoreSyscallEvent} (member : .syscall call ∈ carrier.events)
    (zero : call.rawCode = 0) : (call.arg1.toNat : ZMod p) = witness.publicInput.exit_code := by
  have checks := HostHintQueueBoundary.projected_constraints witness constraints
  have checked := HostLocalCore.localWitness_constraints _ checks
  have interface := GroundingResources.sourceInterface (p := p) source.host.io.hints extra
  have ordering := HostHintQueueBoundary.projected_orderingChannels witness interface constraints balanced
  have programBalance : (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).BalancedChannel
      programChannel.toRaw := by
    change BalancedInteractions
      ((HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).interactionsWith programChannel.toRaw)
    rw [HostLocalCore.localWitness_program _ (source_program_silent source)]
    exact HostHintQueueBoundary.projected_core_balancedChannel witness balanced _
      (by simp [LocalCore.baseEnsemble, sp1Ensemble_channels])
  apply carrier.halt_field_of_channels checked ordering programBalance (source_exit_balance witness balanced) _ member zero
  intro event used mp present
  have incoming := (carrier.ground valid constraints balanced).1 event (carrier.exhaustive.mem_iff.mp used)
  have current := incoming.2 mp (List.mem_append_left _ present)
  exact ⟨current.1,current.2.1⟩

/-- Every newly halted endpoint has exactly the public Exit value, with no modular alias.
A stopped source instead admits only the existing identity path and preserves its prior status. -/
theorem GroundingCarrier.final_exit (valid : image.Valid)
    {witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames} (carrier : GroundingCarrier witness)
    (constraints : witness.Constraints) (balanced : HostHintQueueBoundary.Balanced witness)
    {target : ExecutionState}
    (path : ExecutionPath ⟨{ readOnly := image.readOnly }, p⟩ (image.toGuestProgram valid)
      source.realize carrier.events target) (running : source.host.exitCode = none)
    {code : BitVec 32} (halted : target.host.exitCode = some code) :
    code.toNat = witness.publicInput.exit_code.val := by
  obtain ⟨events, before, call, tape, _, step, zero, exit⟩ := path.ends_in_halt running halted
  have member : Machine.ExecutionEvent.syscall call ∈ carrier.events := by
    rw [tape]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have field := carrier.halt_field valid constraints balanced member zero
  have bounds := step.halt_bounds zero
  rw [← exit, ← field, ZMod.val_natCast_of_lt bounds.1,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt bounds.2]

end SP1Clean.Soundness.HostHintReadCPU
