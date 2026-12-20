module

public import SP1Clean.Proofs.Completeness.SparseRetirements
public import SP1Clean.Export.WriteMixedSourceRecords

/-! # The original Memory publisher tables from finite retirement groups

All 31 physical publishers use the same stable sequence of instruction, handler and
RAM inputs. Both finalizers use the complete chronological old/new Memory records
and the incoming sparse snapshot. Every table is built with its real Clean generator.
-/

public section

open Clean

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Machine FormalModel.Shard
open Export.WriteMixedSourceTables

/-- Retain the order of all three physical projections, with the exact padded word
inputs and all aliased or repeated Memory transfers at each event. -/
theorem physical_histories {image : ProgramImage} {source : ExecutionSnapshot} {events : List ExecutionEvent}
    {rows : List MixedCompiledRow} {groups : List Retirement} (length : groups.length = events.length)
    (count : rows.length = events.length)
    (entries : ∀ i event, events[i]? = some event → ∃ r, groups[i]? = some r ∧
      Retirement.At image source events rows i event r) :
    groups.map Retirement.instruction = rows ∧
      groups.flatMap Retirement.words = HintReadTransfers.history image source events ∧
      groups.flatMap Retirement.memory = MixedMemoryHistory.stream image source events rows := by
  have each (i : Nat) (inside : i < groups.length) :
      Retirement.At image source events rows i (events.get ⟨i,inside.trans_eq length⟩) (groups.get ⟨i,inside⟩) := by
    obtain ⟨r,found,checked⟩ := entries i _ (List.getElem?_eq_getElem (inside.trans_eq length))
    cases Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans found)
    exact checked
  have inst (i : Nat) (bound : i < groups.length) :
      (groups.get ⟨i,bound⟩).instruction = rows.get ⟨i,by omega⟩ :=
    Option.some.inj ((each i bound).instruction.symm.trans (List.getElem?_eq_getElem (by omega)))
  have words (i : Nat) (bound : i < groups.length) :=
    (each i bound).words
  refine ⟨List.ext_getElem (by simp [length,count]) (fun i l r => (List.getElem_map ..).trans (inst i (by simpa using l))),?_,?_⟩
  · have sources : groups.map Retirement.words = (List.finRange events.length).map
        (fun i => (HintReadTransfers.rowsAt? image source events i.val).getD []) := by
      apply List.ext_getElem (by simp [length])
      intro i l r
      have b : i < groups.length := by simpa using l
      simp only [List.getElem_map,List.getElem_finRange]
      change _ = (HintReadTransfers.rowsAt? image source events i).getD []
      rw [words i b]; rfl
    exact congrArg List.flatten sources
  · have sources : groups.map Retirement.memory = (List.finRange rows.length).map
        (MixedMemoryHistory.batch image source events rows) := by
      apply List.ext_getElem (by simp [length,count])
      intro i l r
      have b : i < groups.length := by simpa using l
      simp only [List.getElem_map,List.getElem_finRange,Retirement.memory,MixedMemoryHistory.batch]
      change MixedMemoryHistory.cpu (groups.get ⟨i,b⟩).instruction ++ _ = MixedMemoryHistory.cpu (rows.get ⟨i,by omega⟩) ++
        ((HintReadTransfers.rowsAt? image source events i).getD []).map _
      rw [words i b,inst i b]; rfl
    exact congrArg List.flatten sources

/-- The original instruction/ECALL, HINT_READ, refresh and finalizer tables, built from
the same sparse input pass at the two concrete memory boundaries. -/
@[expose] def memorySources? (source : ExecutionSnapshot) (rows : List Retirement) (requested : List Nat)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) :=
  sourceTables? source.sail.memorySnapshot (rows.map Retirement.instruction) (rows.flatMap Retirement.words)
    (rows.flatMap Retirement.memory) requested data hint

/-- Each released execution produces every original physical Memory source. The indexed
arrays are equal to the existing mixed witness for every requested set of opening addresses. -/
theorem memorySources?_of_release {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    (requested : List Nat) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    ∃ (rows : List MixedCompiledRow)
      (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows),
      ∃ groups out, retirements? image source events = some (groups,out) ∧
      memorySources? source groups requested data hint = some (sourcesForKeys run routed data hint requested) := by
  obtain ⟨rows,routed,count⟩ := admissibleExecution_routeMixedRows run.1
  obtain ⟨groups,out,compiled,_,length,entries⟩ := retirements?_of_admissible run.1 routed
  obtain ⟨instr,words,memory⟩ := physical_histories length count entries
  refine ⟨rows,routed,groups,out,compiled,?_⟩
  rw [memorySources?,instr,words,memory]
  exact sourceTables?_of_release run routed data hint requested

end SP1Clean.TraceGen.SparseTape
