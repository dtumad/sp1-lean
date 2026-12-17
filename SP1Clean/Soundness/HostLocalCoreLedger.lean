module

public import SP1Clean.Soundness.HostLocalCore
import SP1Clean.Soundness.LocalCoreChannels

/-! # New private protocols on the complete host-enabled local ledger

The public boundary verifier and 62 non-wrapper components are silent on each new registered
private protocol. Source assertions use a channel fresh for the complete host inventory.
Their silence follows from the local channel inventory and the protected store projections.
Only the physical syscall wrapper and appended auxiliary tables can contribute. This exact
ledger split preserves padding and the original characteristic count bound.
-/

public section

namespace SP1Clean.Soundness.HostLocalCore

open Circuit Air.Flat Channels Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

variable {image : ProgramImage} {source : ExecutionSnapshot}
  {auxiliary : List (Component (ZMod p))} {channels : List (RawChannel (ZMod p))}
    {names : ((tables image source auxiliary).map (·.circuit.name)).Nodup}
  {channelNames : ((registry (p := p) image source channels).map (·.name)).Nodup}
  {tableChannels : ∀ component ∈ auxiliary, component.circuit.channels ⊆ registry image source channels}

private theorem retained_before (image : ProgramImage) (source : ExecutionSnapshot)
    (auxiliary : List (Component (ZMod p))) (i : ℕ)
    (early : i < (ProtectedLocalCore.tables (p := p) image source).length)
    (other : i ≠ (syscallSlot (p := p) image source).index.val) :
    (tables image source auxiliary)[i]'(by rw [tables_length]; rw [ProtectedLocalCore.tables_length] at early; omega) =
      (ProtectedLocalCore.tables image source)[i] := by
  simp only [syscallSlot] at other
  simp only [tables]
  rw [List.getElem_append_left (by rw [List.length_set]; exact early),
    List.getElem_set_ne (Ne.symm other)]

/-- A fresh protocol's complete ledger comes only from the installed wrapper and actual auxiliaries. -/
theorem interactions_split_new (witness : EnsembleWitness (ensemble image source auxiliary channels names channelNames tableChannels))
    (channel : RawChannel (ZMod p)) (registered : channel ∈ (baseEnsemble image source auxiliary channels names channelNames tableChannels).channels)
    (fresh : channel ∉ (LocalCore.baseEnsemble (p := p) image source).channels)
    (permission : channel ≠ WritePermissionProvider.channel.toRaw)
    (notMembership : channel ≠ image.writePermissionTable.channel.toRaw) :
    witness.interactionsWith channel = (hostCallTable witness).interactionsWith channel ++
      (auxiliaryTables witness).flatMap (·.interactionsWith channel) := by
  have verifierSilent : witness.verifierInteractionsWith channel = [] := by
    change ((LocalSourceBoundary.checker image source).install
      (baseEnsemble image source auxiliary channels names channelNames tableChannels)).verifierOperations.interactionValuesWith
        channel witness.data.publicEnvironment = []
    rw [PublicVerifier.install_verifier_interactions_of_mem _ _ _ _ registered]
    exact LocalCore.boundaryVerifier_silent image source channel fresh _
  rw [auxiliaryTables_eq]
  refine installedHostSlot.prefix_ledger witness channel
    (ProtectedLocalCore.tables (p := p) image source).length ?_ verifierSilent ?_
  · exact (syscallSlot (p := p) image source).index.isLt
  intro j early other
  simp only [installedHostSlot, hostCallSlot, TableSlot.appendLeft, TableSlot.setSelf] at other
  refine (congrArg (fun c => channel ∉ c.circuit.channels)
    (retained_before image source auxiliary j.val early other)).mpr ?_
  intro used
  have support := ProtectedLocalCore.component_channels_subset image source _ (List.getElem_mem _) used
  simp only [List.mem_cons] at support
  rcases support with same | same | core
  · exact permission same
  · exact notMembership same
  · exact fresh core

/-- HostCall is a fresh private channel of the native extension. -/
theorem hostCall_fresh :
    HostCallChip.channel.toRaw ∉ (LocalCore.baseEnsemble (p := p) image source).channels :=
  LocalCore.not_mem_baseEnsemble_channels (by
    simp [LocalCore.baseChannelNames, HostCallChip.channel, Channel.toRaw])

/-- The whole HostCall ledger, including the unique physical producer position. -/
theorem hostCall_interactions (witness : EnsembleWitness (ensemble image source auxiliary channels names channelNames tableChannels)) :
    witness.interactionsWith HostCallChip.channel.toRaw =
      (hostCallTable witness).interactionsWith HostCallChip.channel.toRaw ++
        (auxiliaryTables witness).flatMap (·.interactionsWith HostCallChip.channel.toRaw) :=
  interactions_split_new witness HostCallChip.channel.toRaw (List.mem_cons_self ..) hostCall_fresh
    (by simp [HostCallChip.channel, WritePermissionProvider.channel, Channel.toRaw])
    (by simp [HostCallChip.channel, StaticTable.channel, ProgramImage.writePermissionTable, StaticTable.ofRows, Channel.toRaw])

end SP1Clean.Soundness.HostLocalCore
