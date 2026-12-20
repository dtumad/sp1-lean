module

public import SP1Clean.Export.NativeTargetMemory
public import SP1Clean.Soundness.HostObservedDynamic
import SP1Clean.Export.WriteObservationByte
import SP1Clean.Soundness.MemorySnapshotRealization

/-! # The final realized Sail state of the native eight-handler execution -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness HostHintReadCPU WriteSourceRegistry

variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- The actual CPU walk and the complete ordinary receipt/terminal walk fix all five dynamic
bookkeeping registers of the supplied target, including the host-only and inhibited cases. -/
theorem native_sail_dynamic (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) (c : GroundingCarrier (cpuBoundary w)) :
    FormalModel.Shard.DynamicMatch source target c.events := by
  let old := supervisor (observed w)
  have replay := native_replay_inputs w checked fit raw
  have boundary := native_sail_boundary w fit raw
  have header : (cpuBoundary w).publicInput = old.publicInput :=
    (HostFinalMemory.baseWitness_publicInput (HostObserved.baseWitness old)).trans (HostObserved.baseWitness_publicInput old)
  rw [header] at boundary
  apply HostObserved.dynamicMatch_of_channels old replay.checked replay.cpu boundary
    ((HostObserved.observationSlot 0).table_channelGuarantees old _ (supervisor_byte (observed w)
      ((observed_constraints w).mp checked) (observed_byte_balance w fit raw))) _ _
    ⟨c.ordered,c.exhaustive,c.cpuWalk,rfl⟩
  all_goals
    apply supervisor_balance_of_silence w fit raw _ (HostObserved.external_registered (by simp [HostFinalMemory.externalChannels]))
    · exact fun h => Bool.noConfusion (congrArg (fun ch => ch.name == "sp1.native.write_readback") h)
    · exact of_decide_eq_true rfl
    · exact of_decide_eq_true rfl

/-- The full Sail state, including all keys of its RAM map, every register and optional
bookkeeping field, the simulator cycle count and the output, is exactly the supplied target. -/
theorem NativeRealizedExecution.target_sail {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)}
    {paths : MemoryPaths} {last : ExecutionState} (execution : NativeRealizedExecution w valid c paths last)
    (replay : RealizedMemoryReplay w paths) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    last.sail = target.sail.realize := by
  have steps : c.OrdinarySteps valid := native_ordinary_steps checked fit raw execution.grounded
  have boundary := native_sail_boundary w fit raw
  have dynamic := native_sail_dynamic w checked fit raw c
  have cpu := execution.path.replay
  have realized := MemorySnapshotRealization.realizes_of_observations target.sail.memorySnapshot last.sail (execution.target_words replay checked fit raw)
  have memory := MemorySnapshotRealization.memory_eq_of_realizes target.sail.memorySnapshot last.sail realized (by
    intro address high
    rw [c.memory_outside valid steps cpu address high]
    exact (source.sail.memory.toSailMemory_get? (2 ^ 48) address).trans (ite_eq_right (by omega)))
  have pc := (execution.target_state fit raw).2
  have nextPc := c.nextPC valid steps cpu
  have retired := c.retirement valid steps cpu
  have platform := c.platform valid steps cpu
  apply SailSnapshot.realize_eq_of_observations boundary.frame memory realized.1 (pc.trans boundary.pc_present.symm)
  · rw [nextPc, pc, dynamic.nextPC]
  · exact retired.2.trans dynamic.retired.symm
  · exact retired.1.trans dynamic.increment.symm
  · exact platform.1.trans dynamic.interrupts.symm
  · exact platform.2.trans dynamic.eventIndex.symm
  · intro reg frozen
    obtain ⟨p, n, m, i, irq, event, gprs⟩ := SailSnapshot.fixed_register frozen
    exact c.other_registers valid steps cpu reg p n m i irq event gprs
  · exact c.runtime valid steps cpu

end SP1Clean.Export.WriteObservationAssembly
