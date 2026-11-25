import SP1Clean.Export.NativeSailEndpoint
import SP1Clean.Soundness.HostBankCPUReplay

/-! # Authentic outgoing committed and deferred word banks on the complete mixed trace -/

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore HostHintReadCPU
  HostHintReadLocal WriteSourceRegistry HostBankCPUReplay
private abbrev F := ZMod SP1Prime
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

private theorem bank_paid (w : EnsembleWitness (native image source target)) (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w)
    (d : Bool) : (cpuBoundary w).BalancedChannel (HostCommitChip.stateChannel d).toRaw := by
  let old := supervisor (observed w)
  let ch := (HostCommitChip.stateChannel (p := SP1Prime) d).toRaw
  have reg : ch ∈ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw ::
      HostFinalMemory.sourceChannels (p := SP1Prime) target.sail.memorySnapshot) := by
    cases d <;> simp [ch, HostLocalCore.registry, HostFinalMemory.sourceChannels]
  have ledger : (cpuBoundary w).interactionsWith ch = old.interactionsWith ch := bank_boundary_ledger old d
  change BalancedInteractions ((cpuBoundary w).interactionsWith ch)
  rw [ledger]
  apply supervisor_balance_of_silence w fit raw ch (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ reg)))) (internal := by apply ne_of_apply_ne RawChannel.name; cases d <;> decide)
  · apply ne_of_apply_ne RawChannel.name
    cases d <;> decide
  · cases d <;> exact of_decide_eq_true rfl
  · cases d <;> exact of_decide_eq_true rfl

/-- Every bank handler and its original clock is matched against the actual CPU event before
folding the physical transitions. WRITEs can occur anywhere between repeated slot updates. -/
theorem NativeRealizedExecution.target_bank {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)}
    {paths : MemoryPaths} {last : ExecutionState} {store : Store} (execution : NativeRealizedExecution w valid c paths last)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w) (stored : PersistentQueue w store)
    (deferred : Bool) : last.host.bank deferred = target.host.bank deferred := by
  let cut := cpuBoundary w
  have inputs := native_replay_inputs w checked fit raw
  have validRows := HostFinalMemory.baseWitness_constraints _ (HostObserved.baseWitness_constraints _ inputs.checked)
  have bytes := native_host_bytes w checked fit raw
  let policy := FormalModel.Shard.policy SP1Prime image
  let context := HostReadContext.ofSail source.sail.realize
  obtain ⟨calls,allCalls,inOrder,executed⟩ := HostHintReadBanks.ordered_calls_of_channels deferred cut validRows bytes
    (bank_paid w fit raw deferred) policy rfl context
  have projected := cpu_projection_of_channels deferred cut validRows bytes inputs.cpu (native_host_queue_specs checked fit raw stored)
    (native_nonwrite_projection w checked fit raw (stamped deferred) (fun call yes => by
      have code := of_decide_eq_true yes
      change call.code.toBitVec64 = SyscallKind.write.code at code
      cases deferred <;> simp [stamped,bankCall?,bankKind,code,SyscallKind.code]))
    c.exhaustive c.cpuWalk allCalls inOrder
  exact bank_of_replay deferred cut.data projected policy context (image.toGuestProgram valid) last executed execution.path.replay

end SP1Clean.Export.WriteObservationAssembly
