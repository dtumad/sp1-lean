module

public import SP1Clean.Export.NativeOrdinaryGrounding
public import SP1Clean.Soundness.HostHintReadExecution
import SP1Clean.Export.NativeCpuStepInputs

/-! # Grounding original instructions and legacy HALT on the complete native trace -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU WriteEffects WriteSourceRegistry
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- The native Byte and Program ledgers authenticate the original HALT clock, restricted
exit value and ECALL opcode even when the segment also contains allocating WRITEs. -/
theorem native_halt_inputs (valid : image.Valid) (h : ReplayInputs w) {row : HaltChip.Inputs SP1Field}
    (member : ExecutionRow.halt row ∈ LocalCore.executionRows (cpuCore w)) : HaltGroundingInputs valid row :=
  halt_grounding_inputs valid (cpuCore w) h.core_checked h.cpu
    (Eq.mpr (congrArg BalancedInteractions (core_program_ledger (supervisor (observed w)))) h.program) member

/-- A real legacy HALT grounds its complete State and Memory footprints at the actual native cut. -/
theorem native_halt_engineFacts (valid : image.Valid) (c : GroundingCarrier (cpuBoundary w))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (i : Fin c.ordered.length) {row : HaltChip.Inputs SP1Field} (atRow : c.ordered[i.val] = .halt row) :
    let facts := eventFacts (cpuBoundary w).data (cpuWords w) (.halt row)
    LocalStepFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline facts ∧
      FrameFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline facts := by
  have h := native_replay_inputs w checked fit raw
  have member := c.exhaustive.mem_iff.mp (atRow ▸ List.getElem_mem i.isLt)
  exact c.halt_engineFacts valid (native_source_running h c i) (native_timeline_events h c)
    (native_halt_inputs valid h member) member (native_nonread_words checked fit raw _ member (fun _ impossible => by cases impossible))

/-- The native grounding induction discharges ordinary instructions, legacy HALT and every
WRITE/empty/ignored call internally. Its remaining row rule concerns only other ECALLs. -/
theorem SailWrites.ground_of_syscalls {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (other : ∀ (i : Fin c.ordered.length) (row : SyscallInstrsChip.Inputs SP1Field), c.ordered[i.val] = .syscall row →
      (HostCallChip.message row).code.toBitVec64 ≠ SyscallKind.write.code → PrefixSteps c valid i.val →
      let facts := eventFacts (cpuBoundary w).data (cpuWords w) (.syscall row)
      LocalStepFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline facts ∧
        FrameFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline facts) :
    PrefixSteps c valid c.ordered.length ∧
    LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline (finalBoundaryStateMessage (cpuBoundary w).publicInput) ∧
    ∀ loc msg, LocalCore.memoryFinalFrontier (cpuCore w) loc = some msg →
      LocalValueAt (c.trajectory valid) source.sail.realize c.timeline loc (StateMsg.timeNat (finalBoundaryStateMessage (cpuBoundary w).publicInput)) msg.value := by
  apply writes.ground checked fit raw
  intro i nonwrite earlier
  cases eq : c.ordered[i.val] with
  | instruction row => exact native_instruction_engineFacts valid c checked fit raw i eq
  | halt row => exact native_halt_engineFacts valid c checked fit raw i eq
  | syscall row => exact other i row eq (nonwrite row eq) earlier

end SP1Clean.Export.WriteObservationAssembly
