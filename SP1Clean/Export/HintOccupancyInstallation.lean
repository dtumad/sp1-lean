import SP1Clean.Export.HintOccupancyRegistry
import ToClean.Air.AppendedBuild

/-! # The native shard verifier with both live hint peaks

The allocator at slot 114 publishes mandatory tickets, the first appended table
publishes fixed incoming suffix totals, and the second checks every newly allocated
suffix. All three use the same complete immutable node identities.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
open Circuit Air.Flat Semantics HintNodeOccupancy

private abbrev F := ZMod SP1Prime
variable (ctx : InstalledAssembly.Context)

/-- Register the ticket and parent lookup while retaining every existing physical role. -/
def registered : Ensemble F SP1PublicIO :=
  { prior ctx with
    channels := nodeTicket.toRaw :: channel.toRaw :: (prior ctx).channels
    unique_channel_names := List.nodup_cons.mpr ⟨(by
      change (nodeTicket (p := SP1Prime)).name ∉ (channel (p := SP1Prime)).name :: (prior ctx).channels.map (·.name)
      rw [List.mem_cons,not_or]
      exact ⟨by decide,(channel_names_fresh ctx).1⟩),
      List.nodup_cons.mpr ⟨(channel_names_fresh ctx).2,(prior ctx).unique_channel_names⟩⟩
    verifier_channels := fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((prior ctx).verifier_channels m))
    tables_channels := fun t m _ used => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((prior ctx).tables_channels t m used)) }

/-- Keep the original allocator's witness columns while issuing each new ticket in its own row. -/
def marked : Ensemble F SP1PublicIO :=
  (registered ctx).replaceComponent (allocator ctx) AllocationSource.component rfl (by
    intro ch used
    rw [AllocationSource.channels] at used
    rcases List.mem_append.mp used with old | added
    · apply List.mem_cons_of_mem _ (List.mem_cons_of_mem _ _)
      apply (prior ctx).tables_channels _ (List.getElem_mem (allocator ctx).index.isLt)
      rwa [(allocator ctx).component_eq]
    · obtain rfl := List.mem_singleton.mp added
      exact List.mem_cons_self)

/-- Issuing allocation tickets preserves the entire preceding table-name registry. -/
theorem marked_names : (marked ctx).tables.map (·.circuit.name) = (prior ctx).tables.map (·.circuit.name) := by
  let slot := allocator ctx
  change ((prior ctx).tables.set slot.index.val AllocationSource.component).map _ = _
  rw [List.map_set]
  have same : (AllocationSource.component (p := SP1Prime)).circuit.name = (prior ctx).tables[slot.index.val].circuit.name := by
    rw [slot.component_eq]; rfl
  rw [same,← List.getElem_map (f := fun t : Component F => t.circuit.name),List.set_getElem_self]
  simp

/-- The fixed public suffixes and the independently padded fresh allocations. -/
def extra : List (Component F) := [source ctx.source.host.io.hints,stepComponent ctx.limits]

/-- The installed 125-table verifier. -/
def assembly : Ensemble F SP1PublicIO :=
  let old := marked ctx
  { old with
    tables := old.tables ++ extra ctx
    unique_names := by
      rw [List.map_append,List.nodup_append]
      refine ⟨old.unique_names,?_,?_⟩
      · change ["sp1.native.hint_suffix_occupancy.source","sp1.native.hint_suffix_step"].Nodup
        decide
      intro a present b added equal
      subst b
      change a ∈ (marked ctx).tables.map _ at present
      rw [marked_names] at present
      rcases List.mem_cons.mp added with rfl | last
      · exact (table_names_fresh ctx).1 present
      · obtain rfl := List.mem_singleton.mp last
        exact (table_names_fresh ctx).2 present
    tables_channels := by
      intro t mem
      rcases List.mem_append.mp mem with existing | added
      · exact old.tables_channels t existing
      rcases List.mem_cons.mp added with rfl | last
      · intro ch used
        change ch ∈ [(channel (p := SP1Prime)).toRaw] at used
        obtain rfl := List.mem_singleton.mp used
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp last
        intro ch used
        change ch ∈ [nodeTicket.toRaw,channel.toRaw] ++ [nodeTicket.toRaw,channel.toRaw] at used
        change ch ∈ nodeTicket.toRaw :: channel.toRaw :: (prior ctx).channels
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at used ⊢
        tauto }

attribute [local irreducible] registered marked HintNodeOccupancy.source HintNodeOccupancy.stepComponent

/-- Every earlier row survives in original order. -/
theorem appended : Ensemble.AppendedTables (marked ctx) (assembly ctx) (extra ctx) := ⟨rfl,rfl⟩

theorem table_count : (assembly ctx).tables.length = 125 := by
  rw [(appended ctx).tables,List.length_append]
  have old : (marked ctx).tables.length = (prior ctx).tables.length := by
    unfold marked registered
    exact List.length_set ..
  rw [old,HostResources.allocation_table_count]
  rfl

theorem channel_count : (assembly ctx).channels.length = 64 := by
  unfold assembly marked registered prior
  rfl

end SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
