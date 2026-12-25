module

public import SP1Clean.Soundness.HostHintReadBanks
import SP1Clean.Soundness.HostQueueCPUReplay

/-! # Legacy padding has no event in the installed CPU inventory

The strengthened physical component projects to the original execution carrier without losing
its zero-selector assertion. Thus every HALT event in the mixed assembly comes from the full
syscall wrapper and participates in HostCall accounting.
-/

public section

open Clean

namespace SP1Clean.Soundness.HostHintReadTerminal

open Circuit Air.Flat Channels Semantics NativeCore HostHintReadLocal

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]
variable {extra : List (Component (ZMod p))}
variable {image : ProgramImage} {source : ExecutionSnapshot} {final : HostHintQueue.State (ZMod p)}
  {bankFinal : HostState} {channels : List (RawChannel (ZMod p))}

variable [sourceRegistration : HostFinalMemory.Registration image source extra HostCallReceivers.available
    (HostHintReadLocal.sourceResources source.host.io.hints) channels]
  {sourceNames : HostFinalMemory.UniqueNames image source extra HostCallReceivers.available
    (HostHintReadLocal.sourceResources source.host.io.hints)}

/-- The original carrier contains no active legacy HALT row. -/
theorem legacy_rows_nil
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames)
    (constraints : witness.Constraints) :
    activeSystemRows (LocalCore.systemTable
      (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)) 2)
      (haltRow (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).data) (·.is_real) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro row member
  obtain ⟨physical, physicalMem, rfl, real⟩ := activeSystemRows_member _ _ _ member
  change physical ∈ ((HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).tables[57]'_).table at physicalMem
  rw [HostLocalCore.localWitness_table _ ⟨57, by decide⟩ (by decide)] at physicalMem
  have inactive := HaltPadding.projected_inactive witness constraints physical physicalMem
    (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).data
  exact zero_ne_one (inactive.symm.trans real)

end SP1Clean.Soundness.HostHintReadTerminal
