module

public import SP1Clean.Export.NativeWriteGrounding
public import SP1Clean.Export.NativeHostReadContracts
import SP1Clean.Soundness.HostHintReadLocalPermissions
import SP1Clean.Soundness.HostLocalCoreRom
import SP1Clean.Soundness.HostQueueCurrent

/-! # Authentic write permission for original CPU rows in the complete native ensemble -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore HostHintReadCPU WriteSourceRegistry
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- The full native assembly balances both original physical permission channels. -/
theorem native_permission_balance (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (ch : RawChannel SP1Field) (which : ch = WritePermissionProvider.channel.toRaw ∨ ch = image.writePermissionTable.channel.toRaw) :
    (nativeHost w).BalancedChannel ch := by
  let old := supervisor (observed w)
  have reg : ch ∈ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw ::
      HostFinalMemory.sourceChannels (p := SP1Prime) target.sail.memorySnapshot) := by
    rcases which with rfl | rfl <;> simp [HostLocalCore.registry]
  have apart : ch.name ∉ projectionChannels.map RawChannel.name := by
    rcases which with rfl | rfl
    · decide
    · unfold ProgramImage.writePermissionTable; exact of_decide_eq_true rfl
  have prior : old.BalancedChannel ch := by
    apply supervisor_balance_of_silence w fit raw _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ reg)))) (internal := ?_)
    all_goals rcases which with rfl | rfl
    all_goals try unfold ProgramImage.writePermissionTable
    all_goals first | exact ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl) | exact of_decide_eq_true rfl
  exact Eq.mpr (congrArg BalancedInteractions (host_channel_ledger old ch reg apart)) prior

/-- The native permission and fixed-membership tokens fund the physical store guard on
each active instruction. Its write set belongs to the committed image's writable intervals. -/
theorem native_instruction_authorization (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {row : DecodedInstructionRow SP1Prime} (live : ExecutionRow.instruction row ∈ LocalCore.executionRows (cpuCore w)) :
    Soundness.RowWriteAuthorized image (row.toChipRow (cpuBoundary w).data).view := by
  let host := nativeHost w
  have seen := supervisor_constraints _ ((observed_constraints w).mp checked)
  have localOK := HostHintQueueBoundary.projected_constraints _ (HostFinalMemory.baseWitness_constraints _
    (HostObserved.baseWitness_constraints _ seen))
  have active : row ∈ LocalCore.instructionRows (HostLocalCore.localWitness host) ∧
      (row.toChipRow (HostLocalCore.localWitness host).data).is_real = 1 := by
    change ExecutionRow.instruction row ∈ LocalCore.executionRows (HostLocalCore.localWitness host) at live
    simpa [LocalCore.executionRows,LocalCore.activeInstructionRows] using live
  have permission := HostLocalCore.instructionRows_write_authorized host
    (HostHintReadLocal.auxiliary_permission_pulls (HostQueueCurrent.source_permission_pulls source))
    (HostHintReadLocal.auxiliary_membership_silent (HostQueueCurrent.source_membership_silent image source)) localOK
    (native_permission_balance fit raw _ (Or.inl rfl)) (native_permission_balance fit raw _ (Or.inr rfl)) active.1 active.2
  rw [row.toChipRow_setData (HostLocalCore.localWitness host).data (cpuBoundary w).data] at permission
  exact permission

end SP1Clean.Export.WriteObservationAssembly
