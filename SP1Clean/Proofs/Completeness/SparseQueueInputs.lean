module

public import SP1Clean.Proofs.Completeness.SparseQueueRows
public import SP1Clean.Proofs.Completeness.WriteWitnessInputs

/-! # Grouping sparse HINT and WRITE inputs at their original positions

The WRITE observation and dispatch inputs preserve repeated packets in chronological order.
Every allocation opening can be read directly from the sparse row group before filling the
immutable reader counts, including the opening of a hook that returns no buffers.
-/

public section

namespace SP1Clean.TraceGen.SparseQueue
open Semantics Machine FormalModel.Shard HintQueue WriteEffects WriteAllocation

/-- One allocator header, exactly on an allocating guest or hook WRITE. -/
@[expose] def Rows.opening? (r : Rows) : Option (Open (ZMod SP1Prime)) :=
  r.write.bind Witness.Prepared.opening?

/-- Choosing the later immutable reader multiplicities preserves the same exact opening. -/
theorem Rows.opening?_eq (r : Rows) (readers : Readers) :
    r.opening? = ((r.write.map (·.entry readers)).bind Witness.Entry.allocation).map BatchRows.opening := by
  cases got : r.write with
  | none => simp [Rows.opening?,got]
  | some w => simp only [Rows.opening?,got,Option.bind_some,Option.map_some,w.opening?_eq readers]

/-- Filtering the compiler's chronological groups yields exactly the original complete HINT and
WRITE input tapes. Their mutable openings are independent of the three immutable reader counts. -/
theorem physical_inputs_of_rows {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {rows : List Rows}
    (len : rows.length = events.length)
    (atRows : ∀ i event, events[i]? = some event → ∃ row, rows[i]? = some row ∧ AtRow image source events i event row) (readers : Readers) :
    let entries := rows.filterMap fun r => r.write.map (·.entry readers)
    rows.filterMap Rows.hint = HintHandlers.history image source events ∧
      Witness.native? image source events readers = some entries ∧
      rows.filterMap Rows.opening? = (Witness.inputs entries).openings := by
  let row (i : Fin events.length) := rows[i.val]'(by rw [len]; exact i.isLt)
  have here (i : Fin events.length) : AtRow image source events i.val events[i.val] (row i) := by
    obtain ⟨r,hit,ok⟩ := atRows i.val _ (List.getElem?_eq_getElem i.isLt)
    have inside : i.val < rows.length := by rw [len]; exact i.isLt
    have eq : row i = r := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans hit)
    exact eq ▸ ok
  have spine : (List.finRange events.length).map row = rows := by
    apply List.ext_getElem
    · simpa using len.symm
    · intro i l h
      simp [row]
  have numbered : (List.finRange events.length).map (fun i => (events[i.val],i.val)) = events.zipIdx := by
    apply List.ext_getElem <;> simp
  obtain ⟨entries,reported,ordered,_⟩ := Witness.native_inputs run readers
  rw [← numbered,List.filterMap_map] at ordered
  have writes : rows.filterMap (fun r => r.write.map (·.entry readers)) = entries := by
    rw [← spine, List.filterMap_map, ordered]
    apply List.filterMap_congr rfl
    intro i _
    exact (here i).write readers
  dsimp only
  refine ⟨?_,writes ▸ reported,?_⟩
  · rw [← spine, List.filterMap_map]
    apply List.filterMap_congr rfl
    intro i _
    exact (here i).hint
  · simp only [Witness.inputs,List.map_filterMap,List.filterMap_filterMap]
    apply List.filterMap_congr rfl
    intro r _
    simpa only [Option.map_bind,Option.bind_map,Function.comp_def] using r.opening?_eq readers

/-- The standalone sparse queue traversal supplies the same physical projections. -/
theorem physical_inputs {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {rows out}
    (built : collect? image (Cursor.initial source) events = some (rows,out)) (readers : Readers) :
    let entries := rows.filterMap fun r => r.write.map (·.entry readers)
    rows.filterMap Rows.hint = HintHandlers.history image source events ∧
      Witness.native? image source events readers = some entries ∧
      rows.filterMap Rows.opening? = (Witness.inputs entries).openings := by
  obtain ⟨rs,c,actual,_,_,len,atRows⟩ := collect?_of_admissible run
  cases Option.some.inj (built.symm.trans actual)
  exact physical_inputs_of_rows run len atRows readers

end SP1Clean.TraceGen.SparseQueue
