import SP1Clean.Export.SpatialReadCompleteness

/-! # Channel registrations of the cumulative spatial shard

The count includes the verifier's registered channels as well as the channels shared
by physical tables. It measures the length of the installed raw-channel list.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat

/-- The complete 123-table spatial shard has 62 raw-channel registrations. -/
theorem withCumulativeResources_channelCount (ctx : InstalledAssembly.Context) :
    (withCumulativeResources ctx).channels.length = 62 := by
  rfl

/-- The construction pays thirty named protocols on its single final witness. -/
theorem fundedChannels_length (ctx : InstalledAssembly.Context) : (fundedChannels ctx).length = 30 := rfl

/-- Physical registry positions in the same order as the compiler's public channel list. -/
private def fundedSlots : List (Fin 62) :=
  RetainedProtocol.all.map (fun k => ⟨5 + k.observerIndex, by cases k <;> decide⟩) ++
    [34,33,52,36,9,10,7,8,6,5,3,24,4,2,1,0]

/-- Every obligation in the compiler's public theorem belongs to the installed verifier. -/
theorem fundedChannels_registered (ctx : InstalledAssembly.Context) :
    fundedChannels ctx ⊆ (withCumulativeResources ctx).channels := by
  let registry := (withCumulativeResources ctx).channels
  let atSlot := registry.get ∘ Fin.cast (withCumulativeResources_channelCount ctx).symm
  have same : fundedChannels ctx = fundedSlots.map atSlot := rfl
  intro ch used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (same ▸ used)
  exact List.get_mem ..

/-- All funded names occupy different slots of the actual channel registry. -/
theorem fundedChannels_unique_names (ctx : InstalledAssembly.Context) :
    ((fundedChannels ctx).map RawChannel.name).Nodup := by
  let ens := withCumulativeResources ctx
  let names := ens.channels.map RawChannel.name
  have count : names.length = 62 := (List.length_map ..).trans (withCumulativeResources_channelCount ctx)
  let nameAt := names.get ∘ Fin.cast count.symm
  have same : (fundedChannels ctx).map RawChannel.name = fundedSlots.map nameAt := rfl
  rw [same]
  exact List.Nodup.map ((List.nodup_iff_injective_get.mp ens.unique_channel_names).comp
    (Fin.cast_injective count.symm)) (by decide : fundedSlots.Nodup)

open scoped Classical in
/-- The registered protocols outside the constructive funding theorem form a set of size 32. -/
theorem remainingChannels_card (ctx : InstalledAssembly.Context) :
    ((withCumulativeResources ctx).channels.toFinset \ (fundedChannels ctx).toFinset).card = 32 := by
  have inside : (fundedChannels ctx).toFinset ⊆ (withCumulativeResources ctx).channels.toFinset :=
    fun _ used => List.mem_toFinset.mpr (fundedChannels_registered ctx (List.mem_toFinset.mp used))
  rw [Finset.card_sdiff_of_subset inside,
    List.toFinset_card_of_nodup (List.Nodup.of_map RawChannel.name (withCumulativeResources ctx).unique_channel_names),
    List.toFinset_card_of_nodup (List.Nodup.of_map RawChannel.name (fundedChannels_unique_names ctx)),
    withCumulativeResources_channelCount,fundedChannels_length]

end SP1Clean.Export.NativeShard.SpatialReads
