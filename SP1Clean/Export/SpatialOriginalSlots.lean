module

public import SP1Clean.Export.SpatialByteCapacity
public import SP1Clean.Export.CumulativeCompilation
import ToClean.Air.TableEvaluation

/-! # Original supervisor tables on the spatial resource witness

After both counter installations, an original row array at a retained index still evaluates
the same complete ledger on every channel preserved by the WRITE readback decoration.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteSourceRegistry
variable (ctx : InstalledAssembly.Context)

/-- Read an original supervisor position on the final 123-table witness. -/
@[expose] def originalTable (w : EnsembleWitness (withCumulativeResources ctx)) (i : Fin 98) : Table SP1Field :=
  w.tables[i.val]'(by rw [← w.same_length,withCumulativeResources_count]; omega)

/-- A retained physical row array has the height of the table that generated it. -/
theorem original_height_of_cells {ctx : InstalledAssembly.Context} {w : EnsembleWitness (withCumulativeResources ctx)} {i : Fin 98} {t : Table SP1Field}
    (cells : (w.tables.map Table.table)[i.val]? = some t.table) : (originalTable ctx w i).length = t.length := by
  have inside : i.val < w.tables.length := by rw [← w.same_length,withCumulativeResources_count]; omega
  rw [List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some] at cells
  exact congrArg List.length (Option.some.inj cells)

private theorem publisher_position (id : WriteProbe.AccessInventory.Source) :
    3 ≤ position id ∧ position id ≠ 6 ∧ position id < 98 := by
  have bounds : ∀ n ∈ WriteProbe.AccessInventory.sources.map position, 3 ≤ n ∧ n ≠ 6 ∧ n < 98 := by decide
  exact bounds (position id) (List.mem_map_of_mem (WriteProbe.AccessInventory.sources_complete id))

/-- Physical index of any of the 31 original Memory publishers, including ECALL and both HINT_READ transfers. -/
@[expose] def publisherIndex (id : WriteProbe.AccessInventory.Source) : Fin 98 := ⟨position id,by exact (publisher_position id).2.2⟩

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  withEventCounter withCumulativeResources WriteSourceRegistry.base WriteSourceRegistry.withSources

/-- Entries above the boundary and before the packet window retain their original supervisor component. -/
theorem spatial_component_at (i : Fin 98) (afterBoundary : 3 ≤ i.val) :
    (assembly ctx).tables[i.val]? =
      (withSources ctx.image ctx.source ctx.target ctx.rebasedHintQueue).tables[i.val]? := by
  let src := withSources ctx.image ctx.source ctx.target ctx.rebasedHintQueue
  have count : src.tables.length = 98 :=
    (WriteSourceRegistry.sameRows ctx.image ctx.source ctx.target ctx.rebasedHintQueue).length.symm.trans (base_length ..)
  rw [retained_at ctx afterBoundary (by omega),original_components]
  change ((src.tables ++ _) ++ _)[i.val]? = src.tables[i.val]?
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),List.getElem?_append_left (by omega)]

/-- The counters preserve every original post-boundary component except the metered ROM. -/
theorem original_component_at (i : Fin 98) (afterBoundary : 3 ≤ i.val) (rom : i.val ≠ 6) :
    (withCumulativeResources ctx).tables[i.val]? =
      (withSources ctx.image ctx.source ctx.target ctx.rebasedHintQueue).tables[i.val]? :=
  (resource_component_at ctx i.val (by omega) rom (by omega)).trans (spatial_component_at ctx i afterBoundary)

private theorem same_operations {a b : Ensemble SP1Field SP1PublicIO} {keep : RawChannel SP1Field → Prop} (same : Ensemble.SameRows keep a b)
    {i : ℕ} {old new : Component SP1Field} (source : a.tables[i]? = some old) (dest : b.tables[i]? = some new)
    (ch : RawChannel SP1Field) (retained : keep ch) : new.operations.interactionsWith ch = old.operations.interactionsWith ch := by
  have bound := (List.getElem?_eq_some_iff.mp source).1
  have oldEq := Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans source)
  have newEq := Option.some.inj ((List.getElem?_eq_getElem (same.length ▸ bound)).symm.trans dest)
  rw [← oldEq,← newEq]
  exact ((same.slot ⟨i,bound⟩).interactions ch retained).symm

/-- Before counter installation, every physical table retained from the original supervisor
evaluates its original ledger when its row arrays agree, including the fixed ROM itself. -/
theorem spatial_original_ledger (i : Fin 98) (afterBoundary : 3 ≤ i.val) (placed generated : Table SP1Field)
    (atSlot : (assembly ctx).tables[i.val]? = some placed.component)
    (registered : (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).tables[i.val]? = some generated.component)
    (cells : placed.table = generated.table)
    (ch : RawChannel SP1Field) (keep : ch ≠ WriteProbe.readbackChannel.toRaw) :
    placed.interactionsWith ch = generated.interactionsWith ch := by
  apply Table.interactionsWith_eq_of_rows _ _ _ cells
  exact same_operations (WriteSourceRegistry.sameRows ctx.image ctx.source ctx.target ctx.rebasedHintQueue) registered
    ((spatial_component_at ctx i afterBoundary).symm.trans atSlot) ch keep

/-- A retained original supervisor position has exactly its original symbolic sites on every
channel other than the added readback publication. -/
theorem original_table_operations (w : EnsembleWitness (withCumulativeResources ctx)) (i : Fin 98)
    (later : 3 ≤ i.val) (rom : i.val ≠ 6) (c : Component SP1Field)
    (registered : (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).tables[i.val]? = some c)
    (ch : RawChannel SP1Field) (keep : ch ≠ WriteProbe.readbackChannel.toRaw) :
    (originalTable ctx w i).component.operations.interactionsWith ch = c.operations.interactionsWith ch := by
  have size : i.val < w.tables.length := by rw [← w.same_length,withCumulativeResources_count]; omega
  have found : w.tables[i.val]? = some (originalTable ctx w i) := List.getElem?_eq_getElem size
  have who : (withCumulativeResources ctx).tables[i.val]? = some (originalTable ctx w i).component := by
    rw [← w.tables_map_component,List.getElem?_map,found,Option.map_some]
  apply same_operations (WriteSourceRegistry.sameRows ctx.image ctx.source ctx.target ctx.rebasedHintQueue) registered _ ch keep
  exact (original_component_at ctx i later rom).symm.trans who

/-- A retained original array evaluates its original signed ledger in the final data store.
Readback publication is the sole additional channel on the original source rows. -/
theorem original_table_ledger (w : EnsembleWitness (withCumulativeResources ctx)) (i : Fin 98)
    (afterBoundary : 3 ≤ i.val) (rom : i.val ≠ 6) (generated : Table SP1Field)
    (registered : (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).tables[i.val]? = some generated.component)
    (cells : (w.tables.map Table.table)[i.val]? = some generated.table)
    (ch : RawChannel SP1Field) (keep : ch ≠ WriteProbe.readbackChannel.toRaw) :
    (originalTable ctx w i).interactionsWith ch = generated.interactionsWith ch := by
  have size : i.val < w.tables.length := by rw [← w.same_length,withCumulativeResources_count]; omega
  have found : w.tables[i.val]? = some (originalTable ctx w i) := List.getElem?_eq_getElem size
  rw [List.getElem?_map,found,Option.map_some] at cells
  exact Table.interactionsWith_eq_of_rows _ _ _ (Option.some.inj cells)
    (original_table_operations ctx w i afterBoundary rom generated.component registered ch keep)

/-- Every unchanged channel sees the signed occurrences of the original publisher on these exact cells. -/
theorem publisher_ledger (w : EnsembleWitness (withCumulativeResources ctx)) (id : WriteProbe.AccessInventory.Source)
    (generated : Table SP1Field) (registered : generated.component = WriteProbe.AccessInventory.original id)
    (cells : (w.tables.map Table.table)[position id]? = some generated.table)
    (ch : RawChannel SP1Field) (keep : ch ≠ WriteProbe.readbackChannel.toRaw) :
    (originalTable ctx w (publisherIndex id)).interactionsWith ch = generated.interactionsWith ch := by
  apply original_table_ledger ctx w (publisherIndex id) (publisher_position id).1 (publisher_position id).2.1 _ _ cells ch keep
  exact (WriteSourceRegistry.original_at ctx.image ctx.source ctx.target ctx.rebasedHintQueue id).trans (congrArg some registered.symm)

/-- All original cells before the packet window survive replacement and event counting. -/
theorem event_original_cells (w : EnsembleWitness (OrderedGaps.assembly ctx)) (block added : List (Table SP1Field))
    (roles extra) (i : Fin 98) :
    let spatial := install ctx w block added roles extra
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    (full.tables.map Table.table)[i.val]? = (w.tables.map Table.table)[i.val]? := by
  intro spatial full
  have size : (spatial.tables.map Table.table).length = 120 := (List.length_map ..).trans (spatial.same_length.symm.trans (table_count ctx))
  rw [show full.tables.map Table.table = _ from ProgramCounterInstallation.compile_arrays ..,
    List.getElem?_append_left (by omega),install_original ctx w block added roles extra i.val i.isLt]

/-- Cumulative accounting preserves all original arrays of its event-counted input. -/
theorem cumulative_original_cells (w : EnsembleWitness (withEventCounter ctx)) (i : Fin 98) :
    let full := CumulativeInstallation.compile (withEventCounter ctx) (dispatchSlot ctx) w ctx.limits.readBytes
    (full.tables.map Table.table)[i.val]? = (w.tables.map Table.table)[i.val]? := by
  intro full
  have size : (w.tables.map Table.table).length = 121 := (List.length_map ..).trans (w.same_length.symm.trans (withEventCounter_count ctx))
  rw [show full.tables.map Table.table = _ from CumulativeInstallation.compile_arrays ..,List.getElem?_append_left (by omega)]

end SP1Clean.Export.NativeShard.SpatialReads
