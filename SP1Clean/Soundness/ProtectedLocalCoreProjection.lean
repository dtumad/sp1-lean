module

public import SP1Clean.Soundness.ProtectedLocalCore
public import SP1Clean.Soundness.LocalCoreLookups
import ToClean.Air.ComponentReplacement

/-! # Component layout of the protected local tables

The first 61 protected tables are the local core's components, with the four store chips replaced
by their permission wrappers; the permission request and fixed membership tables follow. The host
assembly reads its original components through `decoration`, and the
two permission channels are fresh for every local-core channel.
-/

public section

namespace SP1Clean.Soundness.ProtectedLocalCore

open Circuit Air.Flat SP1Clean.Semantics SP1Clean.Channels

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-- Resolve a protected component without unfolding the complete physical inventory. -/
theorem tables_getElem (image : ProgramImage) (source : ExecutionSnapshot)
    (index : ℕ) (bound : index < 61) :
    (tables (p := p) image source)[index]'(by rw [tables_length]; omega) =
      if 28 = index then { circuit := ProtectedStore.double, Assumptions := (ProtectedStore.double).Assumptions, generation := StoreDoubleChip.generation } else
      if 27 = index then { circuit := ProtectedStore.word, Assumptions := (ProtectedStore.word).Assumptions, generation := StoreWordChip.generation } else
      if 26 = index then { circuit := ProtectedStore.half, Assumptions := (ProtectedStore.half).Assumptions, generation := StoreHalfChip.generation } else
      if 25 = index then { circuit := ProtectedStore.byte, Assumptions := (ProtectedStore.byte).Assumptions, generation := StoreByteChip.generation } else
      (LocalCore.tables image source)[index]'(by rw [LocalCore.tables_length]; exact bound) := by
  simp only [tables]
  rw [List.getElem_append_left (by
    simpa only [List.length_set, LocalCore.tables_length] using bound)]
  simp only [List.getElem_set]

/-- All four permission wrappers are row-preserving decorations. In particular,
the name, fixed-row contract and all old interaction occurrences survive together. -/
theorem decoration (image : ProgramImage) (source : ExecutionSnapshot) (index : Fin 61) :
    Component.SameRows (fun ch => ch ≠ WritePermissionProvider.channel.toRaw)
      ((LocalCore.tables (p := p) image source)[index.val]'(by rw [LocalCore.tables_length]; exact index.isLt))
      ((tables image source)[index.val]'(by rw [tables_length]; omega)) := by
  rw [tables_getElem image source index.val index.isLt]
  rcases index with ⟨index, bound⟩
  dsimp only
  apply Component.SameRows.symm
  split_ifs with double word half byte
  · subst index
    exact ⟨rfl, ProtectedStore.double_width, rfl, ProtectedStore.double_constraints,
      ProtectedStore.double_lookups, ProtectedStore.double_interactions⟩
  · subst index
    exact ⟨rfl, ProtectedStore.word_width, rfl, ProtectedStore.word_constraints,
      ProtectedStore.word_lookups, ProtectedStore.word_interactions⟩
  · subst index
    exact ⟨rfl, ProtectedStore.half_width, rfl, ProtectedStore.half_constraints,
      ProtectedStore.half_lookups, ProtectedStore.half_interactions⟩
  · subst index
    exact ⟨rfl, ProtectedStore.byte_width, rfl, ProtectedStore.byte_constraints,
      ProtectedStore.byte_lookups, ProtectedStore.byte_interactions⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- The store replacements preserve the local prefix and its previous channels. -/
theorem localExtension (image : ProgramImage) (source : ExecutionSnapshot) :
    TableExtension (fun ch => ch ≠ WritePermissionProvider.channel.toRaw)
      (LocalCore.tables (p := p) image source) (tables image source) := by
  refine ⟨by rw [LocalCore.tables_length, tables_length]; decide, ?_⟩
  intro i
  have bound : i.val < 61 := by simpa only [LocalCore.tables_length] using i.isLt
  exact (decoration image source ⟨i.val, bound⟩).strengthening
    (LocalCore.tables_lookupFree image source _ (List.getElem_mem i.isLt))

/-- The added permission provider and fixed membership also use no lookups. -/
theorem tables_lookupFree (image : ProgramImage) (source : ExecutionSnapshot) :
    LookupFree (tables (p := p) image source) := by
  intro component member
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  have bound : i < 63 := by simpa only [tables_length] using hi
  by_cases core : i < 61
  · rw [← (decoration (p := p) image source ⟨i, core⟩).lookups]
    exact LocalCore.tables_lookupFree image source _ (List.getElem_mem _)
  rcases (show i = 61 ∨ i = 62 by omega) with rfl | rfl
  · change (WritePermissionProvider.component (p := p) image).operations.lookups = []
    rw [Component.lookups_eq]
    exact WritePermissionProvider.circuit_lookups _ _ _
  · change (WritePermissionProvider.membershipComponent (p := p) image).operations.lookups = []
    simp [WritePermissionProvider.membershipComponent, StaticTable.component, StaticTable.provider,
      Component.lookups_eq, Component.rowOperations, circuit_norm]

theorem old_channel_ne_permission {image : ProgramImage} {source : ExecutionSnapshot}
    (channel : RawChannel (ZMod p)) (member : channel ∈ (LocalCore.ensemble image source).channels) :
    channel ≠ WritePermissionProvider.channel.toRaw := by
  change channel ∈ (LocalCore.baseEnsemble image source).channels ++ [LocalCore.sourceChannel image source] at member
  rcases List.mem_append.mp member with member | member
  · rintro rfl
    exact LocalCore.not_mem_baseEnsemble_channels
      (by simp [LocalCore.baseChannelNames, WritePermissionProvider.channel, Channel.toRaw]) member
  · obtain rfl := List.mem_singleton.mp member
    exact VerifierChannel.channel_ne_of_not_prefix "sp1.local.source" _ (by
      simp only [WritePermissionProvider.channel, Channel.toRaw]; decide)

/-- The interval-membership channel is fresh for every registered local-core channel. -/
theorem old_channel_ne_membership {image : ProgramImage} {source : ExecutionSnapshot}
    (channel : RawChannel (ZMod p)) (member : channel ∈ (LocalCore.ensemble image source).channels) :
    channel ≠ image.writePermissionTable.channel.toRaw := by
  change channel ∈ (LocalCore.baseEnsemble image source).channels ++ [LocalCore.sourceChannel image source] at member
  rcases List.mem_append.mp member with member | member
  · rintro rfl
    exact LocalCore.not_mem_baseEnsemble_channels (by
      simp [LocalCore.baseChannelNames, StaticTable.channel, ProgramImage.writePermissionTable,
        StaticTable.ofRows, Channel.toRaw]) member
  · obtain rfl := List.mem_singleton.mp member
    exact VerifierChannel.channel_ne_of_not_prefix "sp1.local.source" _ (by
      simp only [StaticTable.channel, ProgramImage.writePermissionTable, StaticTable.ofRows, Channel.toRaw]
      decide)

end SP1Clean.Soundness.ProtectedLocalCore
