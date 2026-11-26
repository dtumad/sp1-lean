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

/-- The construction pays sixteen named protocols on its single final witness. -/
theorem fundedChannels_length (ctx : InstalledAssembly.Context) : (fundedChannels ctx).length = 16 := rfl

/-- Every obligation in the compiler's public theorem belongs to the installed verifier. -/
theorem fundedChannels_registered (ctx : InstalledAssembly.Context) :
    fundedChannels ctx ⊆ (withCumulativeResources ctx).channels := by
  have event {ch} (old : ch ∈ (withEventCounter ctx).channels) : ch ∈ (withCumulativeResources ctx).channels :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)
  have spatial {ch} (old : ch ∈ (assembly ctx).channels) : ch ∈ (withCumulativeResources ctx).channels :=
    event (List.mem_cons_of_mem _ old)
  have native {ch} (old : ch ∈ (NativeShard.assembly ctx).channels) : ch ∈ (withCumulativeResources ctx).channels :=
    spatial (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old))
  intro ch listed
  rcases List.mem_cons.mp listed with rfl | listed
  · exact spatial (spatial_program_registered ctx)
  rcases List.mem_cons.mp listed with rfl | listed
  · exact spatial (spatial_byte_registered ctx)
  rcases List.mem_cons.mp listed with rfl | listed
  · exact native (List.mem_append_left _ (List.mem_append_left _ (declarations_registered ctx)))
  rcases List.mem_cons.mp listed with rfl | listed
  · exact native (exit_registered ctx)
  have effect (k : BufferEffect) := spatial (observer_protocol_registered ctx k.channel
    (by cases k <;> simp [BufferEffect.channel,WriteObservationAssembly.channels]))
  rcases List.mem_cons.mp listed with rfl | listed
  · exact effect .header
  rcases List.mem_cons.mp listed with rfl | listed
  · exact effect .word
  rcases List.mem_append.mp listed with protocol | other
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp protocol
    exact spatial (registered ctx k)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at other
  rcases other with rfl | rfl | rfl | rfl | rfl | rfl
  · exact spatial List.mem_cons_self
  · exact spatial (readback_registered ctx)
  · exact spatial (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact event List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_self

/-- The sixteen funded names occupy different slots of the actual channel registry. -/
theorem fundedChannels_unique_names (ctx : InstalledAssembly.Context) :
    ((fundedChannels ctx).map RawChannel.name).Nodup := by
  let ens := withCumulativeResources ctx
  let names := ens.channels.map RawChannel.name
  have count : names.length = 62 := (List.length_map ..).trans (withCumulativeResources_channelCount ctx)
  let slots : List (Fin 62) := [34,33,52,36,9,10,7,8,6,5,3,24,4,2,1,0]
  let nameAt := names.get ∘ Fin.cast count.symm
  have same : (fundedChannels ctx).map RawChannel.name = slots.map nameAt := rfl
  rw [same]
  exact List.Nodup.map ((List.nodup_iff_injective_get.mp ens.unique_channel_names).comp
    (Fin.cast_injective count.symm)) (by decide : slots.Nodup)

open scoped Classical in
/-- The registered protocols outside the constructive funding theorem form a set of size 46. -/
theorem remainingChannels_card (ctx : InstalledAssembly.Context) :
    ((withCumulativeResources ctx).channels.toFinset \ (fundedChannels ctx).toFinset).card = 46 := by
  have inside : (fundedChannels ctx).toFinset ⊆ (withCumulativeResources ctx).channels.toFinset :=
    fun _ used => List.mem_toFinset.mpr (fundedChannels_registered ctx (List.mem_toFinset.mp used))
  rw [Finset.card_sdiff_of_subset inside,
    List.toFinset_card_of_nodup (List.Nodup.of_map RawChannel.name (withCumulativeResources ctx).unique_channel_names),
    List.toFinset_card_of_nodup (List.Nodup.of_map RawChannel.name (fundedChannels_unique_names ctx)),
    withCumulativeResources_channelCount,fundedChannels_length]

end SP1Clean.Export.NativeShard.SpatialReads
