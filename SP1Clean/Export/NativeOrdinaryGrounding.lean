module

public import SP1Clean.Export.NativeCpuPermissions
public import SP1Clean.Soundness.HostHintReadInstructionExecution
import SP1Clean.Export.NativeCpuStepInputs

/-! # Native CPU grounding and normal retirement for every ordinary instruction -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore TimedGrounding HostHintReadCPU WriteSourceRegistry

variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- All 25 chip families obtain their static inputs, exact duration and write permission
from the original physical rows and native ledgers at this occurrence. -/
theorem native_instruction_inputs (valid : image.Valid) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) {row : DecodedInstructionRow SP1Prime}
    (member : ExecutionRow.instruction row ∈ LocalCore.executionRows (cpuCore w)) :
    InstructionGroundingInputs valid row (cpuBoundary w).data := by
  have h := native_replay_inputs w checked fit raw
  exact instruction_grounding_inputs valid (cpuCore w) _ h.core_checked h.cpu
    (Eq.mpr (congrArg BalancedInteractions (core_program_ledger (supervisor (observed w)))) h.program)
    member (native_instruction_authorization checked fit raw member).permitted

/-- Ordinary instructions ground their actual State and Memory footprints on the same
paired replay as WRITE, including the frame at every untargeted address. -/
theorem native_instruction_engineFacts (valid : image.Valid) (c : GroundingCarrier (cpuBoundary w))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (i : Fin c.ordered.length) {row : DecodedInstructionRow SP1Prime} (atRow : c.ordered[i.val] = .instruction row) :
    let facts := eventFacts (cpuBoundary w).data (cpuWords w) (.instruction row)
    LocalStepFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline facts ∧
      FrameFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline facts := by
  have member := c.exhaustive.mem_iff.mp (atRow ▸ List.getElem_mem i.isLt)
  exact c.instruction_engineFacts valid (native_source_running (native_replay_inputs w checked fit raw) c i) member
    (native_instruction_inputs valid checked fit raw member)
    (native_nonread_words checked fit raw _ member (fun _ impossible => by cases impossible))

/-- Given the grounded State and original operand receipts at this physical position,
its paired state retires the decoded Sail instruction and reaches the actual next state. -/
theorem native_instruction_step (valid : image.Valid) (c : GroundingCarrier (cpuBoundary w))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (i : Fin c.ordered.length) {row : DecodedInstructionRow SP1Prime} (atRow : c.ordered[i.val] = .instruction row)
    {current : ExecutionState} (paired : c.pairedTrajectory valid i.val = some current)
    (pull : LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline (row.ordinaryRowFacts (cpuBoundary w).data).statePull)
    (currency : ∀ mp ∈ (row.ordinaryRowFacts (cpuBoundary w).data).memPulls, MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1 ∧
      LocalValueAt (c.trajectory valid) source.sail.realize c.timeline (MemoryMsg.locOf mp.1) mp.2 mp.1.value) :
    ∃ next, c.pairedTrajectory valid (i.val + 1) = some next ∧
      ExecutionStep (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) current .ordinary next ∧
      Soundness.RowEffect (image.toGuestProgram valid) (row.toChipRow (cpuBoundary w).data).view current.sail next.sail := by
  have member := c.exhaustive.mem_iff.mp (atRow ▸ List.getElem_mem i.isLt)
  have time := native_carrier_clock (w := w) c i
  rw [atRow] at time
  obtain ⟨next, step, effect, _⟩ := c.instruction_step_effect valid
    (native_source_running (native_replay_inputs w checked fit raw) c i) (native_instruction_inputs valid checked fit raw member)
    pull currency paired time
  refine ⟨next, ?_, step, effect⟩
  change ExecutionCarrier.pairedTrajectory c _ _ _ (i.val + 1) = _
  rw [ExecutionCarrier.pairedTrajectory_succ c _ _ _ member time]
  change (c.pairedTrajectory valid i.val).bind _ = _
  rw [paired, Option.bind_some]
  exact step.replay

end SP1Clean.Export.WriteObservationAssembly
