module

public import SP1Clean.Export.OrderedMemoryGapInstallation
import SP1Clean.Export.NativeProgramCounter
import ToClean.Air.LookupFreeBuild
import SP1Clean.Soundness.OrderedMemoryGapErasure

/-! # Removing the spatial Memory count from the original shard

Only the first three incoming tables have a wider physical row. Each original role
recovers its own prefix at every row; the other 115 tables retain all physical arrays.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.OrderedGaps

open Circuit Air.Flat Semantics Soundness SnapshotMemoryEnsemble OrderedMemoryGapProviders

private abbrev role (i : Fin 3) : TableId := sourceIds[i.val]

variable (ctx : InstalledAssembly.Context)

private def countedSlot (i : Fin 3) :
    TableSlot (assembly ctx).tables (component (p := SP1Prime) ctx.source.sail.memorySnapshot (role i)) := by
  apply TableSlot.ofGetElem? (i := i.val)
  change ((sourceIds.map (component (p := SP1Prime) ctx.source.sail.memorySnapshot) ++ _)[i.val]?) = _
  rw [List.getElem?_append_left (by rw [List.length_map]; exact i.isLt),List.getElem?_map,
      List.getElem?_eq_getElem (show i.val < sourceIds.length from i.isLt)]
  rfl

attribute [local irreducible] NativeShard.assembly

private def originalTable (w : EnsembleWitness (assembly ctx)) (i : Fin 3) : Table SP1Field :=
  eraseCount _ (role i) ((countedSlot ctx i).table w) ((countedSlot ctx i).table_component w)

private theorem firstThree (w : EnsembleWitness (assembly ctx)) :
    List.ofFn (fun i => (countedSlot ctx i).table w) = w.tables.take 3 := by
  have size : w.tables.length = 118 := w.same_length.symm.trans (table_count ctx)
  apply List.ext_getElem
  · simp [size]
  intro i h _
  simp only [List.getElem_ofFn,List.getElem_take]
  rfl

/-- Read the narrower incoming tables and recommit the resulting 118-table row inventory. -/
def erase (w : EnsembleWitness (assembly ctx)) : EnsembleWitness (NativeShard.assembly ctx) :=
  EnsembleWitness.ofTables _ (List.ofFn (originalTable ctx w) ++ w.tables.drop 3) w.publicInput (by
    rw [List.map_append,List.map_drop,w.tables_map_component,List.map_ofFn]
    have orig : List.ofFn (fun i : Fin 3 => (originalTable ctx w i).component) =
        (NativeShard.assembly ctx).tables.take 3 := by rw [original_prefix]; rfl
    rw [show List.ofFn (_ ∘ _) = _ from orig]
    have later : (assembly ctx).tables.drop 3 = (NativeShard.assembly ctx).tables.drop 3 := by
      change (_ ++ (NativeShard.assembly ctx).tables.drop 3).drop 3 = _
      exact List.drop_left' (by rfl)
    rw [later,List.take_append_drop])

/-- Each incoming boundary table in the reconstructed endpoint consists of the same
physical rows with the appended count cell removed. -/
theorem erase_source_rows (w : EnsembleWitness (assembly ctx)) (i : Fin 3) :
    ((erase ctx w).tables.map Table.table)[i.val]? =
      ((w.tables.map Table.table)[i.val]?).map (List.map
        (fun row => row.extract 0 (viewFor (p := SP1Prime) ctx.source.sail.memorySnapshot sourceIds[i.val]).component.width)) := by
  have len : i.val < w.tables.length := by
    rw [← w.same_length,table_count]
    omega
  rw [erase,EnsembleWitness.ofTables_tables,withDerivedData_map_table,List.map_append,List.getElem?_append_left
    (by simp only [List.length_map,List.length_ofFn]; exact i.isLt),List.map_ofFn,List.getElem?_ofFn,
    dite_eq_left i.isLt,List.getElem?_map,List.getElem?_eq_getElem len,Option.map_some,Option.map_some]
  rfl

/-- Every array after the three widened source tables is preserved in its original
position by erasure and reconstruction at the derived data. -/
theorem erase_retained_arrays (w : EnsembleWitness (assembly ctx)) (i : ℕ) (afterSource : 3 ≤ i) :
    ((erase ctx w).tables.map Table.table)[i]? = (w.tables.map Table.table)[i]? := by
  rw [erase,EnsembleWitness.ofTables_tables,withDerivedData_map_table,List.map_append,
    List.getElem?_append_right (by simpa only [List.length_map,List.length_ofFn] using afterSource),
    List.length_map,List.length_ofFn,List.map_drop,List.getElem?_drop,Nat.add_sub_of_le afterSource]

theorem erase_header (w : EnsembleWitness (assembly ctx)) : (erase ctx w).publicInput = w.publicInput :=
  EnsembleWitness.ofTables_publicInput ..

/-- All original assertions hold in the reconstructed endpoint witness at its own canonical data. -/
theorem erase_constraints (w : EnsembleWitness (assembly ctx)) (checked : w.Constraints) : (erase ctx w).Constraints := by
  unfold erase
  apply EnsembleWitness.ofTables_constraints (NativeShard.endpoint_lookup_free ctx)
  intro t used
  rcases List.mem_append.mp used with head | tail
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp head
    exact eraseCount_constraints _ _ _ _ ((countedSlot ctx i).table_constraints w checked)
  · exact checked t (List.mem_of_mem_drop tail)

/-- Removing count cells leaves the public verifier input unchanged on every channel. -/
theorem erase_verifier (w : EnsembleWitness (assembly ctx)) (ch : RawChannel SP1Field) :
    (erase ctx w).verifierInteractionsWith ch = w.verifierInteractionsWith ch := by
  change (NativeShard.assembly ctx).verifierOperations.interactionValuesWith ch (erase ctx w).data.publicEnvironment =
    (NativeShard.assembly ctx).verifierOperations.interactionValuesWith ch w.data.publicEnvironment
  apply Operations.interactionValuesWith_congr
  rfl

/-- Every original raw channel keeps all of its ordered occurrences after the count cells are removed. -/
theorem erase_ledger (w : EnsembleWitness (assembly ctx)) (ch : RawChannel SP1Field) (other : ch ≠ OrderedMemoryGap.channel.toRaw) :
    (erase ctx w).interactionsWith ch = w.interactionsWith ch := by
  change (erase ctx w).verifierInteractionsWith ch ++ (erase ctx w).tables.flatMap _ = w.verifierInteractionsWith ch ++ w.tables.flatMap _
  rw [erase_verifier]
  apply congrArg (List.append _)
  simp only [erase,EnsembleWitness.ofTables_tables,withDerivedData_interactionsWith,List.flatMap_append]
  have head : (List.ofFn (originalTable ctx w)).flatMap (·.interactionsWith ch) = (w.tables.take 3).flatMap (·.interactionsWith ch) := by
    rw [← firstThree]
    simp only [List.flatMap_def,List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    exact eraseCount_ledger _ _ _ _ ch other
  rw [head,← List.flatMap_append,List.take_append_drop]

end SP1Clean.Export.NativeShard.OrderedGaps
