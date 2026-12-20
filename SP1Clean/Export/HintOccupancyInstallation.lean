module

public import SP1Clean.Export.HintOccupancyRegistry
public import SP1Clean.Machine.Assembly.Extension
import ToClean.Air.AppendedBuild

/-! # The native shard verifier with both live hint peaks

The allocator at slot 114 publishes mandatory tickets, the first appended table
publishes fixed incoming suffix totals, and the second checks every newly allocated
suffix. All three use the same complete immutable node identities.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
open Circuit Air.Flat Semantics HintNodeOccupancy

variable (ctx : InstalledAssembly.Context)

/-- Register the ticket and parent lookup while retaining every existing physical role. -/
@[expose] def registered : Ensemble SP1Field SP1PublicIO :=
  Machine.registerChannels (prior ctx) [nodeTicket.toRaw, channel.toRaw] (by decide) (by
    intro name member
    rcases List.mem_cons.mp member with rfl | last
    · exact (channel_names_fresh ctx).1
    · obtain rfl := List.mem_singleton.mp last
      exact (channel_names_fresh ctx).2)

/-- Keep the original allocator's witness columns while issuing each new ticket in its own row. -/
@[expose] def marked : Ensemble SP1Field SP1PublicIO :=
  (registered ctx).replaceComponent (allocator ctx) AllocationSource.component AllocationSource.sameRows.name (by
    intro ch used
    rw [AllocationSource.channels] at used
    rcases List.mem_append.mp used with old | added
    · apply List.mem_cons_of_mem _ (List.mem_cons_of_mem _ _)
      apply (prior ctx).tables_channels _ (List.getElem_mem (allocator ctx).index.isLt)
      rwa [(allocator ctx).component_eq]
    · obtain rfl := List.mem_singleton.mp added
      exact List.mem_cons_self)

/-- Issuing allocation tickets preserves the entire preceding table-name registry. -/
theorem marked_names : (marked ctx).tables.map (·.circuit.name) = (prior ctx).tables.map (·.circuit.name) :=
  (allocator ctx).set_names AllocationSource.component AllocationSource.sameRows.name

/-- The fixed public suffixes and the independently padded fresh allocations. -/
@[expose] def extra : List (Component SP1Field) := [source ctx.source.host.io.hints,stepComponent ctx.limits]

/-- The installed 125-table verifier. -/
@[expose] def assembly : Ensemble SP1Field SP1PublicIO :=
  Machine.appendTables (marked ctx) (extra ctx) (by
    change ["sp1.native.hint_suffix_occupancy.source","sp1.native.hint_suffix_step"].Nodup
    decide) (by
      intro a added present
      change a ∈ (marked ctx).tables.map _ at present
      rw [marked_names] at present
      rcases List.mem_cons.mp added with rfl | last
      · exact (table_names_fresh ctx).1 present
      · obtain rfl := List.mem_singleton.mp last
        exact (table_names_fresh ctx).2 present) (by
      intro t added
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
        tauto)

/-- Every earlier row survives in original order. -/
theorem appended : Ensemble.AppendedTables (marked ctx) (assembly ctx) (extra ctx) := by
  constructor <;> simp only [assembly, Machine.appendTables]

/-- Adding the occupancy check leaves all earlier roles except the allocator intact. -/
theorem retains_prior {i : ℕ} (inside : i < 123) (other : i ≠ 114) :
    (assembly ctx).tables[i]? = (prior ctx).tables[i]? := by
  let old := TableSlot.ofIndex (prior ctx).tables ⟨i, by rwa [HostResources.allocation_table_count]⟩
  let kept := old.setOther (allocator ctx).index.val AllocationSource.component other.symm
  exact ((appended ctx).prefixSlot kept).lookup.trans old.lookup.symm

/-- Every unmodified slot of the host-resource installation keeps its physical component. -/
theorem retains_host {i : ℕ} (inside : i < 123) (otherSeal : i ≠ 109) (alloc : i ≠ 114) :
    (assembly ctx).tables[i]? = (HostResources.assembly ctx).tables[i]? :=
  (retains_prior ctx inside alloc).trans (HostResources.allocation_retains ctx otherSeal)

attribute [local irreducible] registered marked HintNodeOccupancy.source HintNodeOccupancy.stepComponent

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
