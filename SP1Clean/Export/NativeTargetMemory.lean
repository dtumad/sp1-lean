module

public import SP1Clean.Export.NativeEndpointMemory
public import SP1Clean.Soundness.HostFinalMemoryExecution
import SP1Clean.Export.WriteObservationByte

/-! # The supplied target's complete bounded register and RAM values -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness HostHintReadCPU WriteSourceRegistry
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

private theorem channel_ne {a b : RawChannel SP1Field} (different : (a.name == b.name) = false) : a ≠ b := by
  rintro rfl
  simp at different

private theorem native_memory_private (w : EnsembleWitness (native image source target))
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) (ch : RawChannel SP1Field)
    (m : ch ∈ HostFinalMemory.privateChannels target.sail.memorySnapshot) :
    (HostObserved.baseWitness (supervisor (observed w))).BalancedChannel ch := by
  let endQueue := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) target.host.io.hints
  have registered := HostFinalMemory.private_registered image source target endQueue m
  have outer : ch ∈ (base image source target endQueue).channels := List.mem_append_left _ registered
  have lift (internal : ch ≠ CommitmentDeclaration.channel.toRaw) (receipt : ch ≠ InstructionReceipt.channel.toRaw) (observation : ch ≠ SP1Clean.OrdinaryObservation.stateChannel.toRaw)
      (read : ch ≠ WriteProbe.readbackChannel.toRaw)
      (endpoint : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name,(WriteEffects.closeChannel (p := SP1Prime)).name])
      (silent : ch.name ∉ (tables source target).flatMap (fun component => component.circuit.channels.map RawChannel.name)) :
      (HostObserved.baseWitness (supervisor (observed w))).BalancedChannel ch := by
    change BalancedInteractions ((HostObserved.baseWitness (supervisor (observed w))).interactionsWith ch)
    exact Eq.mpr (congrArg BalancedInteractions (HostObserved.baseWitness_interactions (supervisor (observed w)) ch registered receipt observation))
      (supervisor_balance_of_silence w fit raw ch outer read endpoint silent internal)
  simp only [HostFinalMemory.privateChannels, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  all_goals apply lift
  all_goals first | exact channel_ne rfl | exact of_decide_eq_true rfl

private theorem memory_byte (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    ∀ t ∈ (HostObserved.baseWitness (supervisor (observed w))).tables, t.ChannelGuarantees byteChannel.toRaw := by
  let old := supervisor (observed w)
  let endQueue := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) target.host.io.hints
  have registered : byteChannel.toRaw ∈ (HostFinalMemory.Installed image source target endQueue).channels := by
    apply List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    simp [HostLocalCore.baseEnsemble, HostLocalCore.registry, LocalCore.baseEnsemble, sp1Ensemble_channels]
  intro t belongs
  rw [t.channelGuarantees_iff_forall]
  intro i paid
  have original : i ∈ (HostObserved.baseWitness old).interactionsWith byteChannel.toRaw :=
    EnsembleWitness.mem_interactionsWith.mpr (Or.inr ⟨t,belongs,paid⟩)
  rw [HostObserved.baseWitness_interactions old _ registered (by simp [byteChannel, InstructionReceipt.channel, Channel.toRaw])
    (by simp [byteChannel, SP1Clean.OrdinaryObservation.stateChannel, Channel.toRaw])] at original
  exact supervisor_byte_interaction (observed w) ((observed_constraints w).mp checked) (observed_byte_balance w fit raw) i original _

/-- The native installation funds all five outgoing Memory comparison protocols and the inherited
Byte lookup on their actual tables. The checked finalizers are the original CPU inventory. -/
theorem native_target_memory_check (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    source.sail.memorySnapshot.checkFinal target.sail.memorySnapshot (finalMemoryValues (cpuBoundary w)) = true := by
  let memory := HostObserved.baseWitness (supervisor (observed w))
  have compared := HostFinalMemory.checkFinal_of_channels memory (HostFinalMemory.source_privacy _ _)
    (HostObserved.baseWitness_constraints _ (native_replay_inputs w checked fit raw).checked) (memory_byte w checked fit raw)
    (native_memory_private w fit raw)
  rw [HostFinalMemory.finalRecords_eq_core] at compared
  exact compared

/-- The replay's final native register and RAM words agree with the supplied target at every
bounded location, including every cell omitted from the physical finalizer inventory. -/
theorem NativeRealizedExecution.target_words {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)}
    {paths : MemoryPaths} {last : ExecutionState} (execution : NativeRealizedExecution w valid c paths last)
    (replay : RealizedMemoryReplay w paths) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (loc : MemLoc) (small : loc.busAddress < 2^48) : locContent last.sail loc = some (target.sail.memorySnapshot.read loc) := by
  have checkedMemory := native_target_memory_check w checked fit raw
  have values := MemorySnapshot.read_of_checkFinal checkedMemory loc small
  simp only [finalMemoryValues, List.filter_map, Function.comp_def, List.head?_map, Option.map_map] at values
  change ((LocalCore.memoryFinalFrontier (cpuCore w) loc).map (fun msg => msg.value.toBitVec64)).getD _ = _ at values
  have sourceValue := (LocalCore.public_contract_of_byte (cpuCore w) (native_replay_inputs w checked fit raw).cpu.sourceChecks
    (native_replay_inputs w checked fit raw).cpu.verifierByte).2.1.memory.locContent_of_address_lt loc small
  rw [execution.final_memory replay loc small, sourceValue, ← values]
  cases LocalCore.memoryFinalFrontier (cpuCore w) loc <;> rfl

end SP1Clean.Export.WriteObservationAssembly
