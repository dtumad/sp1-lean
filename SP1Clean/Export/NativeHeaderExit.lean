module

public import SP1Clean.Export.NativeExecutionEncoding
public import SP1Clean.Soundness.HostFinalMemoryExit
import SP1Clean.Semantics.Execution.ParkedSyscall
import SP1Clean.Soundness.HostHintReadExit
import SP1Clean.Soundness.LocalCoreExitEvent

/-! # The public SP1 Exit field on the complete mixed CPU tape -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Machine Soundness HostHintReadCPU HostHintReadLocal NativeCore WriteSourceRegistry

variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

private theorem exit_paid (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    (cpuCore w).BalancedChannel exitChannel.toRaw := by
  let old := supervisor (observed w)
  have core : exitChannel.toRaw ∈ (LocalCore.baseEnsemble (p := SP1Prime) image source).channels := by
    simp [LocalCore.baseEnsemble,sp1Ensemble_channels]
  have paid := supervisor_balance_of_silence w fit raw _ (core_registered old core)
    (ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  change BalancedInteractions ((HostLocalCore.localWitness (nativeHost w)).interactionsWith _)
  rw [HostLocalCore.localWitness_other _ exitChannel.toRaw core (by simp [exitChannel,HostCallChip.channel,Channel.toRaw])
    (by simp [exitChannel,WritePermissionProvider.channel,Channel.toRaw]) HostHintReadCPU.source_exit_silent]
  exact Eq.mpr (congrArg BalancedInteractions (host_core_ledger old _ core)) paid

/-- The numerical exit in the public header is the real new HALT code, or zero on
a continuing segment or one whose incoming host is already stopped. -/
theorem NativeRealizedExecution.public_exit {v : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {paths : MemoryPaths}
    (run : NativeRealizedExecution w v c paths target.realize) (checked : w.Constraints) (fit : w.InteractionsFit .logUp)
    (raw : ExternalSourcesOpen w) : (cpuBoundary w).publicInput.exit_code.val = ((SP1StateBoundary.haltCode source target).getD 0).toNat := by
  have inputs := native_replay_inputs w checked fit raw
  have paid : (cpuCore w).BalancedChannel exitChannel.toRaw := exit_paid fit raw
  have program : (cpuCore w).BalancedChannel programChannel.toRaw :=
    Eq.mpr (congrArg BalancedInteractions (core_program_ledger (supervisor (observed w)))) inputs.program
  have header : (cpuCore w).publicInput = (cpuBoundary w).publicInput := HostHintQueueBoundary.SourceWitness.localPublicInput (cpuBoundary w)
  apply HostFinalMemory.publicExit_value
  · intro code running halted
    obtain ⟨_,_,call,tape,_,step,zero,eqCode⟩ := run.path.ends_in_halt running halted
    have member : ExecutionEvent.syscall call ∈ c.events := tape ▸ List.mem_append_right _ (List.mem_singleton_self _)
    have field := c.halt_field_of_channels inputs.core_checked inputs.cpu program paid (fun row m mp hm => by
      obtain ⟨n,bound,rfl⟩ := List.mem_iff_getElem.mp m
      let i : Fin c.ordered.length := ⟨n,bound⟩
      have facts := (run.grounded.cpu_inputs i i.isLt).2 mp (List.mem_append_left _ hm)
      exact ⟨facts.1,facts.2.1⟩) member zero
    have bounds := step.halt_bounds zero
    have small : call.arg1.toNat < SP1Prime := bounds.1
    rw [← eqCode,← field,ZMod.val_natCast_of_lt small,BitVec.toNat_setWidth,Nat.mod_eq_of_lt bounds.2]
  · intro nonzero
    obtain ⟨call,member,parked⟩ := LocalCore.parked_of_nonzero_exit (cpuCore w) inputs.core_checked paid (by rwa [header])
    have present := (c.exhaustive.map ExecutionRow.event).mem_iff.mpr member
    obtain ⟨running,halt⟩ := run.path.halt_of_parked present parked
    exact ⟨running,_,halt⟩

end SP1Clean.Export.WriteObservationAssembly
