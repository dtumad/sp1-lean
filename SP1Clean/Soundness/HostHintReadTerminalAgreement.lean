import SP1Clean.Soundness.HostTerminalLedger
import SP1Clean.Soundness.HostHintReadTerminalProjection
import SP1Clean.Soundness.HostHintReadExecutionPath
import SP1Clean.Semantics.Host.HostReplay

/-! # Optional terminal status agrees with the actual CPU replay

Full HostCall accounting connects terminal receipts to the carrier's syscall events. Legacy
padding contributes no event. The existing path supplies exactly the optional status checked
by the verifier, including running identities, stopped identities, and HALT with exit zero.
-/

namespace SP1Clean.Soundness.HostHintReadCPU

open Circuit Air.Flat Semantics NativeCore HostHintReadLocal

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]
variable {extra : List (Component (ZMod p))} [GroundingResources extra]
local instance terminalAgreementLimbBound : Fact (2 ^ 17 < p) := ⟨by have := Fact.out (p := 2 ^ 25 < p); omega⟩

private theorem wrapper_receipt (input : SyscallInstrsChip.Inputs (ZMod p)) :
    hostExitAfter none (ExecutionRow.syscall input).event =
      (HostTerminalLedger.receipt? (HostCallChip.message input)).map (fun word => (Word.toBitVec64 word).setWidth 32) := by
  simp only [hostExitAfter, ExecutionRow.event, rawCode_syscallEventOfRow,
    arg1_syscallEventOfRow, HostTerminalLedger.receipt?, HostCallChip.message, SyscallKind.code]
  -- Both `if`s decide the same halt test, spelled folded on the right and unfolded on the left.
  by_cases h : Word.toBitVec64 input.op_a_memory.prev_value = 0
  · have h' := h
    simp only [Word.toBitVec64, Word.toNat] at h'
    simp only [h, h', ite_true, Option.map_some]
    rfl
  · have h' := h
    simp only [Word.toBitVec64, Word.toNat] at h'
    simp only [h, h', ite_false, Option.map_none]

private theorem inventory_receipts (instructions : List (DecodedInstructionRow p))
    (wrappers : List (Environment (ZMod p))) :
    ((instructions.map ExecutionRow.instruction ++
      (wrappers.map fun env => ExecutionRow.syscall (HostCallLedger.input env))).filterMap
        (fun row => hostExitAfter none row.event)) =
      ((wrappers.map HostCallLedger.call).filterMap HostTerminalLedger.receipt?).map
        (fun word => (Word.toBitVec64 word).setWidth 32) := by
  have selected := HostQueueCPUReplay.filterMap_inventory
    ExecutionRow.instruction ExecutionRow.halt (fun env => ExecutionRow.syscall (HostCallLedger.input env))
    HostCallLedger.call (fun row => hostExitAfter none row.event)
    (fun message => (HostTerminalLedger.receipt? message).map (fun word => (Word.toBitVec64 word).setWidth 32))
    instructions [] wrappers (fun _ _ => rfl) (by simp) (fun env => wrapper_receipt (HostCallLedger.input env))
  simpa only [List.map_nil, List.append_nil, List.map_filterMap] using selected

variable {image : ProgramImage} {source : ExecutionSnapshot} {final : HostHintQueue.State (ZMod p)}
  {bankFinal : HostState} {channels : List (RawChannel (ZMod p))}
variable [sourceRegistration : HostFinalMemory.Registration image source extra HostCallReceivers.available
    (HostHintReadLocal.sourceResources source.host.io.hints) channels]
  {sourceNames : HostFinalMemory.UniqueNames image source extra HostCallReceivers.available
    (HostHintReadLocal.sourceResources source.host.io.hints)}

omit [GroundingResources extra] in
/-- Every semantic HALT receipt is exactly one authenticated physical handler receipt. -/
theorem GroundingCarrier.terminal_receipts_of_projection
    {witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames} (carrier : GroundingCarrier witness)
    (constraints : witness.Constraints)
    (handoff : let host := HostHintQueueBoundary.projected witness
      ((HostCallLedger.calls (HostLocalCore.hostCallTable host) host.data).filterMap HostTerminalLedger.receipt?).Perm
        ((HostLocalHandoff.calls host).filterMap HostTerminalLedger.receipt?)) :
    (carrier.events.filterMap (hostExitAfter none)).Perm
      (((HostLocalHandoff.calls (HostHintQueueBoundary.projected witness)).filterMap
        HostTerminalLedger.receipt?).map (fun word => (Word.toBitVec64 word).setWidth 32)) := by
  have inventory : ((LocalCore.executionRows
      (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness))).filterMap
        (fun row => hostExitAfter none row.event)) =
      ((HostCallLedger.calls (HostLocalCore.hostCallTable (HostHintQueueBoundary.projected witness)) witness.data).filterMap
        HostTerminalLedger.receipt?).map (fun word => (Word.toBitVec64 word).setWidth 32) := by
    have wrappers := HostLocalCore.hostCallTable_projection (HostHintQueueBoundary.projected witness)
    simp only [HostHintQueueBoundary.projected_data] at wrappers
    rw [LocalCore.executionRows, HostHintReadTerminal.legacy_rows_nil witness constraints,
      List.map_nil, List.append_nil, ← wrappers, List.map_map]
    exact inventory_receipts _ _
  have physical := (carrier.exhaustive.map ExecutionRow.event).filterMap (hostExitAfter none)
  simp only [List.filterMap_map, Function.comp_def] at physical
  rw [inventory] at physical
  simp only [HostHintQueueBoundary.projected_data] at handoff
  simpa only [ExecutionCarrier.events, List.filterMap_map, Function.comp_def] using
    physical.trans (handoff.map
      (fun word => (Word.toBitVec64 word).setWidth 32))

/-- The seven-handler handoff specializes the filtered HALT receipt projection. -/
theorem GroundingCarrier.terminal_receipts
    {witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames} (carrier : GroundingCarrier witness)
    (constraints : witness.Constraints) (balanced : HostHintQueueBoundary.Balanced witness) :
    (carrier.events.filterMap (hostExitAfter none)).Perm
      (((HostLocalHandoff.calls (HostHintQueueBoundary.projected witness)).filterMap
        HostTerminalLedger.receipt?).map (fun word => (Word.toBitVec64 word).setWidth 32)) := by
  have interface := GroundingResources.sourceInterface (p := p) source.host.io.hints extra
  have handoff := HostLocalHandoff.calls_perm_of_balancedChannel (HostHintQueueBoundary.projected witness)
    (resources_hostCall_silent interface) (HostHintQueueBoundary.projected_constraints witness constraints)
    (HostHintQueueBoundary.projected_hostCall_balancedChannel witness balanced)
  exact carrier.terminal_receipts_of_projection constraints (handoff.filterMap HostTerminalLedger.receipt?)

private theorem decode_exit (code : BitVec 32) :
    (Word.toBitVec64 (HostExitBoundary.encode (p := p) code)).setWidth 32 = code := by
  simp [HostExitBoundary.encode, Target.toBitVec64_bitVecToWord]

private theorem option_eq_of_perm {α : Type*} (left right : Option α)
    (same : left.toList.Perm right.toList) : left = right := by
  cases left <;> cases right
  · rfl
  · simp at same
  · simp at same
  · exact congrArg some (List.cons.inj (List.perm_singleton.mp same)).1

omit [GroundingResources extra] in
/-- The supplied optional exit is the actual endpoint's status, without a running-source premise. -/
theorem GroundingCarrier.final_terminal_of_receipts (valid : image.Valid)
    {witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames} (carrier : GroundingCarrier witness)
    (selected : (carrier.events.filterMap (hostExitAfter none)).Perm
      (((HostLocalHandoff.calls (HostHintQueueBoundary.projected witness)).filterMap HostTerminalLedger.receipt?).map
        (fun word => (Word.toBitVec64 word).setWidth 32)))
    (paid : ((HostLocalHandoff.calls (HostHintQueueBoundary.projected witness)).filterMap HostTerminalLedger.receipt?).Perm
      (if source.host.exitCode = none then bankFinal.exitCode.toList.map HostExitBoundary.encode else []))
    (initial : source.host.exitCode = none ∨ source.host.exitCode = bankFinal.exitCode)
    {target : ExecutionState}
    (path : ExecutionPath ⟨{ readOnly := image.readOnly }, p⟩ (image.toGuestProgram valid)
      source.realize carrier.events target) : target.host.exitCode = bankFinal.exitCode := by
  by_cases running : source.host.exitCode = none
  · have semantic := path.exit_receipts
    change carrier.events.filterMap (hostExitAfter none) =
      (if source.host.exitCode = none then target.host.exitCode.toList else []) at semantic
    rw [ite_eq_left running] at semantic
    have ledger := paid.map
      (fun word => (Word.toBitVec64 word).setWidth 32)
    rw [ite_eq_left running] at ledger
    have decoded : (bankFinal.exitCode.toList.map (HostExitBoundary.encode (p := p))).map
        (fun word => (Word.toBitVec64 word).setWidth 32) = bankFinal.exitCode.toList := by
      simp only [List.map_map, Function.comp_def, decode_exit, List.map_id_fun', id_eq]
    rw [decoded] at ledger
    have agrees := selected.trans ledger
    rw [semantic] at agrees
    exact option_eq_of_perm _ _ agrees
  · have status := initial.resolve_left running
    have unchanged := (path.of_halted running).2
    rw [unchanged]
    exact status

/-- The original host assembly's optional exit equals the semantic endpoint for every incoming status. -/
theorem GroundingCarrier.final_terminal (valid : image.Valid)
    {witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames} (carrier : GroundingCarrier witness)
    (constraints : witness.Constraints) (balanced : HostHintQueueBoundary.Balanced witness)
    {target : ExecutionState}
    (path : ExecutionPath ⟨{ readOnly := image.readOnly }, p⟩ (image.toGuestProgram valid)
      source.realize carrier.events target) : target.host.exitCode = bankFinal.exitCode := by
  exact carrier.final_terminal_of_receipts valid (carrier.terminal_receipts constraints balanced)
    (HostTerminalLedger.receipts witness constraints balanced) (HostTerminalLedger.source_status witness balanced) path

end SP1Clean.Soundness.HostHintReadCPU
