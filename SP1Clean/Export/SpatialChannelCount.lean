module

public import SP1Clean.Export.SpatialReadCompleteness

/-! # Channel registrations of the cumulative spatial shard

The count includes the verifier's registered channels as well as the channels shared
by physical tables. It measures the length of the installed raw-channel list.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat

/-- The complete 123-table spatial shard has 62 raw-channel registrations. -/
theorem withCumulativeResources_channelCount (ctx : InstalledAssembly.Context) :
    (withCumulativeResources ctx).channels.length = 62 := by
  rfl

/-- The construction pays every registered protocol on its single final witness. -/
theorem fundedChannels_length (ctx : InstalledAssembly.Context) : (fundedChannels ctx).length = 62 := rfl

/-- Physical registry positions in the same order as the compiler's public channel list. -/
private def fundedSlots : List (Fin 62) :=
  59 :: 60 :: 61 :: ExecutionBoundaryCheck.source.index :: ExecutionBoundaryCheck.sail.index ::
    ClosedBoundaryCheck.host.index :: ClosedBoundaryCheck.memory.index :: RetainedProtocol.all.map (fun k => ⟨5 + k.observerIndex, by
    cases k <;> first | decide | rename_i deferred; cases deferred <;> decide⟩) ++
    [53,54,14,16,20,46,35,28,29,30,31,50,51,47,48,49,34,33,52,36,25,37,38,32,27,9,10,7,8,6,5,3,24,4,2,1,0]

private def channelAt (ctx : InstalledAssembly.Context) : Fin 62 → RawChannel (ZMod SP1Prime) :=
  (withCumulativeResources ctx).channels.get ∘ Fin.cast (withCumulativeResources_channelCount ctx).symm

private theorem channelAt_of_registry (ctx : InstalledAssembly.Context) {i : Fin 62} {ch : RawChannel (ZMod SP1Prime)}
    (physical : (withCumulativeResources ctx).channels[i.val]? = some ch) : channelAt ctx i = ch := by
  have inside : i.val < (withCumulativeResources ctx).channels.length := by rw [withCumulativeResources_channelCount]; exact i.isLt
  have located := List.getElem?_eq_getElem (l := (withCumulativeResources ctx).channels) inside
  exact Option.some.inj (located.symm.trans physical)

private theorem funded_eq_slots (ctx : InstalledAssembly.Context) :
    fundedChannels ctx = fundedSlots.map (channelAt ctx) := by
  simp only [fundedChannels,fundedSlots,List.cons_append,List.map_cons]
  rw [channelAt_of_registry ctx (i := 59) (streamCheck_registered ctx),
    channelAt_of_registry ctx (i := 60) (StatementCheck.registry ctx .commitment),
    channelAt_of_registry ctx (i := 61) (StatementCheck.registry ctx .resources),
    channelAt_of_registry ctx (ExecutionBoundaryCheck.registry ctx .source),
    channelAt_of_registry ctx (ExecutionBoundaryCheck.registry ctx .sail),
    channelAt_of_registry ctx (ClosedBoundaryCheck.registry ctx .host),
    channelAt_of_registry ctx (ClosedBoundaryCheck.registry ctx .memory)]
  rfl

/-- Every obligation in the compiler's public theorem belongs to the installed verifier. -/
theorem fundedChannels_registered (ctx : InstalledAssembly.Context) :
    fundedChannels ctx ⊆ (withCumulativeResources ctx).channels := by
  intro ch used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (funded_eq_slots ctx ▸ used)
  exact List.get_mem ..

/-- All funded names occupy different slots of the actual channel registry. -/
theorem fundedChannels_unique_names (ctx : InstalledAssembly.Context) :
    ((fundedChannels ctx).map RawChannel.name).Nodup := by
  let ens := withCumulativeResources ctx
  have allNames := ens.unique_channel_names
  have allChannels := List.Nodup.of_map RawChannel.name allNames
  have distinct : (fundedChannels ctx).Nodup := by
    rw [funded_eq_slots]
    exact List.Nodup.map ((List.nodup_iff_injective_get.mp allChannels).comp
      (Fin.cast_injective (withCumulativeResources_channelCount ctx).symm)) (by decide : fundedSlots.Nodup)
  exact distinct.map_on fun _ hx _ hy => List.inj_on_of_nodup_map allNames
    (fundedChannels_registered ctx hx) (fundedChannels_registered ctx hy)

open scoped Classical in
/-- The registered protocols outside the constructive funding theorem form the empty set. -/
theorem remainingChannels_card (ctx : InstalledAssembly.Context) :
    ((withCumulativeResources ctx).channels.toFinset \ (fundedChannels ctx).toFinset).card = 0 := by
  have inside : (fundedChannels ctx).toFinset ⊆ (withCumulativeResources ctx).channels.toFinset :=
    fun _ used => List.mem_toFinset.mpr (fundedChannels_registered ctx (List.mem_toFinset.mp used))
  rw [Finset.card_sdiff_of_subset inside,
    List.toFinset_card_of_nodup (List.Nodup.of_map RawChannel.name (withCumulativeResources ctx).unique_channel_names),
    List.toFinset_card_of_nodup (List.Nodup.of_map RawChannel.name (fundedChannels_unique_names ctx)),
    withCumulativeResources_channelCount,fundedChannels_length]

/-- Every registered channel is paid on the single constructed witness. -/
theorem registered_funded (ctx : InstalledAssembly.Context) : (withCumulativeResources ctx).channels ⊆ fundedChannels ctx := by
  classical
  have empty := Finset.card_eq_zero.mp (remainingChannels_card ctx)
  intro ch used
  by_contra missing
  have bad := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr used,fun h => missing (List.mem_toFinset.mp h)⟩
  rw [empty] at bad
  exact Finset.notMem_empty _ bad

end SP1Clean.Export.NativeShard.SpatialReads
