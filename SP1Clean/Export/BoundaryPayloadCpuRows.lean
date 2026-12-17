module

public import SP1Clean.Export.BoundaryPayloadSourceCells
import SP1Clean.Export.WriteSourceGrounding

/-! # CPU row occurrences decoded from the original supervisor arrays -/

public section

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Semantics Soundness NativeCore HostHintReadCPU WriteSourceRegistry
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}

private theorem decode_list (ids : List InstructionChipId) (ts : List (Table SP1Field)) :
    decodeInstructionTables (ids.map supportedChipFor) ts =
      (ids.zip (ts.map Table.table)).flatMap (fun (id,cells) => cells.map fun row => ⟨supportedChipFor id,row⟩) := by
  induction ids generalizing ts with
  | nil => rfl
  | cons id ids ih =>
    cases ts with
    | nil => rfl
    | cons t ts => simp only [List.map_cons,List.zip_cons_cons,List.flatMap_cons,decodeInstructionTables,ih]

/-- The ordinary decoder enumerates exactly the registered supervisor's cells,
including every physical padding occurrence prior to the activity test. -/
theorem instruction_rows_from_sources (w : EnsembleWitness (assembly image source target final)) :
    let old := supervisor (observed w)
    LocalCore.instructionRows (cpuCore w) =
      InstructionChipId.all.flatMap fun id => (raw old (.ordinary id)).table.map fun row => ⟨supportedChipFor id,row⟩ := by
  intro old
  let core := cpuCore w
  have align := (LocalCore.instructionTables_aligned core).length_eq
  have original : (LocalCore.instructionTables core).map Table.table =
      InstructionChipId.all.map (fun id => (raw old (.ordinary id)).table) := by
    apply List.ext_getElem
    · simpa only [List.length_map, supportedChips_length,InstructionChipId.all_length] using align.symm
    · intro i a b
      have bound : i < InstructionChipId.all.length := by simpa only [List.length_map] using b
      have small : i < 25 := bound
      have enough := old.same_length.symm.trans (base_length ..)
      have selected := HostObserved.core_rows_before_halt old ⟨7 + i,by omega⟩
        (by have positions := align.symm
            simp only [LocalCore.instructionTables,List.length_take,List.length_drop,supportedChips_length] at positions
            change 7 + i < core.tables.length; omega)
        (by change 7 + i < old.tables.length; omega)
      have idx : InstructionChipId.all.idxOf InstructionChipId.all[i] = i :=
        InstructionChipId.all_nodup.getElem_inj_iff.mp
          (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (InstructionChipId.mem_all _)))
      simp only [List.getElem_map, LocalCore.instructionTables, List.getElem_take,List.getElem_drop]
      change _ = (old.tables[7 + InstructionChipId.all.idxOf InstructionChipId.all[i]]'_).table
      simpa only [idx] using selected
  change decodeInstructionTables (InstructionChipId.all.map supportedChipFor) (LocalCore.instructionTables core) = _
  rw [decode_list, original]
  have pair := List.zip_map' (l := InstructionChipId.all) (f := id) (g := fun id => (raw old (.ordinary id)).table)
  rw [List.map_id] at pair
  rw [pair,List.flatMap_map]
  rfl

end SP1Clean.Export.WriteObservationAssembly
