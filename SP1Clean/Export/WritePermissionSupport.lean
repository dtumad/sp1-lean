module

public import SP1Clean.Export.WritePermissionInstallation
import SP1Clean.Soundness.HostFinalMemoryDeclarations

/-! # Physical support of the native write-permission channel -/

public section

open Clean

namespace SP1Clean.Export.WriteMixedPermissionLedger
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WritePermissionProvider WriteSourceRegistry WriteProbe.AccessInventory
/-- Channel carrying the supervisor's dynamic WRITE permission requests. -/
abbrev permissionChannel := (WritePermissionProvider.channel (p := SP1Prime)).toRaw

private theorem outsideCore (image : ProgramImage) (source : ExecutionSnapshot) :
    permissionChannel ∉ (LocalCore.baseEnsemble (p := SP1Prime) image source).channels := by
  simp [LocalCore.baseEnsemble,sp1Ensemble_channels,OrderedBoundary.channel,SnapshotMemoryEnsemble.channelName,
    OrderedFinalProvider.channelName,channel,circuit_norm]

variable {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State SP1Field}

/-- The public State, Sail, Memory and host endpoint checks all leave the original permission
ledger on its physical tables. -/
theorem verifier_silent (w : EnsembleWitness (base image source target finish)) :
    w.verifierInteractionsWith permissionChannel = [] := by
  have registered : permissionChannel ∈ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw ::
      HostFinalMemory.sourceChannels (p := SP1Prime) target.sail.memorySnapshot) := by simp [HostLocalCore.registry]
  let original := HostFinalMemory.Installed (p := SP1Prime) image source target finish
  have known : permissionChannel ∈ original.channels := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ registered))
  change (HostObserved.ensemble image source target finish).verifierOperations.interactionValuesWith permissionChannel _ = []
  rw [HostObserved.verifier_interactions,ite_eq_right (by apply ne_of_apply_ne RawChannel.name; decide),List.append_nil]
  change ((SailBoundary.checker source target).install original).verifierOperations.interactionValuesWith permissionChannel _ = []
  rw [PublicVerifier.install_verifier_interactions_of_mem _ _ _ _ known]
  apply HostFinalMemory.verifier_silent registered (outsideCore image source) _ (by apply ne_of_apply_ne RawChannel.name; decide)
  apply HostHintQueueBoundary.boundary_silent
  all_goals apply ne_of_apply_ne RawChannel.name; decide

private def quiet (c : Component SP1Field) := !(c.circuit.channels.map RawChannel.name).contains permissionChannel.name

private theorem quiet_sound {c : Component SP1Field} (checked : quiet c = true) : permissionChannel ∉ c.circuit.channels := by
  intro member
  change (!(c.circuit.channels.map RawChannel.name).contains permissionChannel.name) = true at checked
  rw [List.contains_iff_mem.mpr (List.mem_map_of_mem member)] at checked
  cases checked

private theorem hostSilent (source : ExecutionSnapshot) :
    let hosts := HostTableRegistry.auxiliary (p := SP1Prime) source.host.io.hints []
    ((hosts.take 21 ++ hosts.drop 23).all quiet) = true := by rfl

private theorem original_ordinary_silent (id : InstructionChipId)
    (other : position (.ordinary id) ∉ [25,26,27,28]) : permissionChannel ∉ (original (.ordinary id)).circuit.channels := by
  cases id <;> first | (exact False.elim (other (by decide))) | (exact quiet_sound (of_decide_eq_true rfl))

/-- Physical positions of the four STORE tables, permission guard and both HINT_READ word tables. -/
@[expose] def permissionPositions : List Nat := [25,26,27,28,61,84,85]

attribute [local irreducible] base HostLocalCore.tables LocalCore.tables

/-- Every other physical component of the original verifier is silent on byte permissions. -/
theorem table_silent {c : Component SP1Field} {i : ℕ} (location : (base image source target finish).tables[i]? = some c)
    (absent : i ∉ permissionPositions) : permissionChannel ∉ c.circuit.channels := by
  simp only [permissionPositions,List.mem_cons,List.not_mem_nil,or_false,not_or] at absent
  by_cases early : i < 61
  · rcases local_slot_cases image source target finish early location with
      ⟨id, pos, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | old
    · exact original_ordinary_silent id (by
        rw [pos]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨absent.1, absent.2.1, absent.2.2.1, absent.2.2.2.1⟩)
    · exact quiet_sound (of_decide_eq_true rfl)
    · exact quiet_sound (of_decide_eq_true rfl)
    · exact quiet_sound (of_decide_eq_true rfl)
    · exact quiet_sound (of_decide_eq_true rfl)
    · exact fun member => outsideCore image source
        ((LocalCore.baseEnsemble (p := SP1Prime) image source).tables_channels c
          (List.mem_of_getElem? old) member)
  by_cases fixed : i = 62
  · subst i
    rw [show (base image source target finish).tables[62]? = _ from WriteMixedFixedResources.registered_at image source target finish (.permission true)] at location
    cases Option.some.inj location
    apply quiet_sound
    simp only [WriteMixedFixedResources.component,↓reduceIte,WritePermissionProvider.membershipComponent,ProgramImage.writePermissionTable]
    rfl
  by_cases host : i < 94
  · rw [host_at _ _ _ _ i (by omega) host] at location
    let hosts := HostTableRegistry.auxiliary (p := SP1Prime) source.host.io.hints []
    have mem : c ∈ hosts.take 21 ++ hosts.drop 23 := by
      by_cases early : i-63 < 21
      · exact List.mem_append_left _ (List.mem_of_getElem? (by rw [List.getElem?_take,ite_eq_left early,location]))
      · apply List.mem_append_right
        apply List.mem_of_getElem? (i := i-86)
        rwa [List.getElem?_drop,show 23+(i-86) = i-63 by omega]
    exact quiet_sound (List.all_eq_true.mp (hostSilent source) c mem)
  have mem := target_check_member image source target finish location (by omega)
  have checked : (FinalMemoryChecks.checkTables (p := SP1Prime) target.sail.memorySnapshot).all quiet = true := by rfl
  exact quiet_sound (List.all_eq_true.mp checked c mem)

end SP1Clean.Export.WriteMixedPermissionLedger
