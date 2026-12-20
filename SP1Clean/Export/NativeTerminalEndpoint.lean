module

public import SP1Clean.Export.NativeBankEndpoint
import SP1Clean.Soundness.HostHintReadTerminalAgreement
import SP1Clean.Export.NativeWriteCallCoverage

/-! # The exact optional terminal status on the native eight-handler replay -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore HostHintReadCPU
  HostHintReadLocal WriteSourceRegistry HostBankCPUReplay

variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

private theorem terminal_paid (w : EnsembleWitness (native image source target)) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    (cpuBoundary w).BalancedChannel HostExitBoundary.channel.toRaw := by
  let old := supervisor (observed w)
  let ch := HostExitBoundary.channel (p := SP1Prime) |>.toRaw
  have reg : ch ∈ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw ::
      HostFinalMemory.sourceChannels (p := SP1Prime) target.sail.memorySnapshot) := by
    simp [ch, HostLocalCore.registry, HostFinalMemory.sourceChannels]
  have ledger : (cpuBoundary w).interactionsWith ch = old.interactionsWith ch := host_boundary_ledger old ch reg (of_decide_eq_true rfl)
  change BalancedInteractions ((cpuBoundary w).interactionsWith ch)
  rw [ledger]
  apply supervisor_balance_of_silence w fit raw ch (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ reg))))
  · exact ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl)
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl

/-- A running source terminates exactly at the physically selected HALT. A source halted
before this segment retains the optional exit code authenticated by the original boundary. -/
theorem NativeRealizedExecution.target_exit {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)}
    {paths : MemoryPaths} {last : ExecutionState} {store : Store} (execution : NativeRealizedExecution w valid c paths last)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) (stored : PersistentQueue w store) :
    last.host.exitCode = target.host.exitCode := by
  have inputs := native_replay_inputs w checked fit raw
  have validRows := HostFinalMemory.baseWitness_constraints _ (HostObserved.baseWitness_constraints _ inputs.checked)
  have projection := native_nonwrite_projection w checked fit raw HostTerminalLedger.receipt? (fun call yes => by
    have code := of_decide_eq_true yes
    change call.code.toBitVec64 = SyscallKind.write.code at code
    simp [HostTerminalLedger.receipt?,code,SyscallKind.code])
  have paid := HostTerminalLedger.receipts_of_channels (cpuBoundary w) validRows (native_host_bytes w checked fit raw)
    (native_host_queue_specs checked fit raw stored) (terminal_paid w fit raw)
  apply c.final_terminal_of_receipts valid (c.terminal_receipts_of_projection validRows projection) paid _ execution.path
  have controls := native_host_boundary w fit raw
  unfold ClosedVerifier.Checks ClosedVerifier.operations at controls
  rw [HostBoundary.closed_main] at controls
  exact (HostBoundary.constraints_spec _ _ _ _ _ _ _ _ controls).2

end SP1Clean.Export.WriteObservationAssembly
