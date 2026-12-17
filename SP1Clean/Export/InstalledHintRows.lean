module

public import SP1Clean.Export.WriteHintRecordOrigins
import SP1Clean.Export.WriteMixedControlTables
public import SP1Clean.Export.WriteObserverSlotLedger

/-! # Original immutable queue rows in the constructed observation witness

The supervisor projection erases the observer suffix and the readback interactions. Its host
tables still have exactly the physical cells generated before the shared data was computed.
-/

public section

namespace SP1Clean.Export.WriteObservationAssembly

open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteSourceRegistry

variable {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State SP1Field}
attribute [local irreducible] base withSources preprocessing

/-- Erasing the observation tables and receipts recovers every original supervisor array. -/
theorem supervisor_build_rows (w : EnsembleWitness (base image source target finish)) (suffix : List (Table SP1Field))
    (reg : suffix.map Table.component = tables source target) (i : Fin (base image source target finish).tables.length) :
    ((supervisor (build w suffix reg)).tables.map Table.table)[i.val]? = (w.tables.map Table.table)[i.val]? := by
  let pre := build w suffix reg
  let layout := appended image source target finish
  let same := sameRows image source target finish
  let j : Fin (withSources image source target finish).tables.length := ⟨i.val,same.length ▸ i.isLt⟩
  have projected := (same.rows (layout.project pre) i).trans (layout.rows pre j)
  refine Eq.trans ?_ (build_cells w suffix reg i)
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem (by rw [← EnsembleWitness.same_length]; exact i.isLt),
    List.getElem?_eq_getElem (by rw [← EnsembleWitness.same_length]; exact j.isLt.trans_le layout.prefix_length),
    Option.map_some,Option.map_some]
  exact congrArg some projected

/-- The projected host table at the given index retains its generated original row array. -/
theorem built_hint_host_rows (w : EnsembleWitness (base image source target finish)) (suffix : List (Table SP1Field))
    (reg : suffix.map Table.component = tables source target) (i : Fin 35) :
    (w.tables.map Table.table)[63 + i.val]? = some (hintHostTable (build w suffix reg) i).table := by
  let index : Fin (base image source target finish).tables.length := ⟨(63 : Nat) + i.val,by rw [base_length]; omega⟩
  exact (supervisor_build_rows w suffix reg index).symm.trans (hintHostTable_cells (build w suffix reg) i)

end SP1Clean.Export.WriteObservationAssembly
