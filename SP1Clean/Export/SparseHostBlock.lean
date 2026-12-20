module

public import SP1Clean.Export.SparseMemoryBlock
public import SP1Clean.Export.WriteMixedControlTables
public import SP1Clean.Proofs.Completeness.SparseQueueInputs

/-! # Commitment, observation and handler tables from the sparse retirement pass

The original Memory publishers, commitment banks, ordinary observations and control
tables use one chronological group per event. Immutable queue multiplicities may
be computed after this pass without changing any recorded host input.
-/

public section

open Clean

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Machine FormalModel.Shard Export
open WriteAllocation WriteEffects

/-- The complete HINT and WRITE projections of the same retirements as the Memory publishers. -/
theorem host_inputs {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow} {groups : List Retirement} (length : groups.length = events.length)
    (entries : ∀ i event, events[i]? = some event → ∃ r, groups[i]? = some r ∧
      Retirement.At image source events rows i event r) (readers : Readers) :
    let hosts := groups.map Retirement.host
    let writes := hosts.filterMap fun r => r.write.map (·.entry readers)
    hosts.filterMap SparseQueue.Rows.hint = HintHandlers.history image source events ∧
      Witness.native? image source events readers = some writes ∧
      hosts.filterMap SparseQueue.Rows.opening? = (Witness.inputs writes).openings := by
  apply SparseQueue.physical_inputs_of_rows run (by simpa using length)
  intro i event present
  obtain ⟨r,found,checked⟩ := entries i event present
  exact ⟨r.host,by simp [found],checked.host⟩

/-- Generate all 22 bank/observation and seven control/handler tables. -/
@[expose] def hostTables? (source target : ExecutionSnapshot) (events : List ExecutionEvent)
    (groups : List Retirement) (data : ProverData SP1Field) := do
  let instructions := groups.map Retirement.instruction
  let bank ← WriteMixedHostTables.tables? source target events
    (instructions.filterMap MixedCompiledRow.ordinaryObservation?) data
  let control ← WriteMixedControlTables.tables? source target events instructions
    ((groups.map Retirement.host).filterMap SparseQueue.Rows.hint) data
  return (bank,control)

/-- A single traversal produces the 31 Memory sources and 29 other original supervisor
tables, with exactly the semantic compiler's arrays at both authenticated endpoints. -/
theorem originalTables?_of_release {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    (requested : List Nat) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    ∃ (rows : List MixedCompiledRow)
      (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows),
      ∃ groups out, retirements? image source events = some (groups,out) ∧
      memorySources? source groups requested data hint = some (WriteMixedSourceTables.sourcesForKeys run routed data hint requested) ∧
      hostTables? source target events groups data = some (WriteMixedHostTables.table run.1 data,WriteMixedControlTables.table run routed data) := by
  obtain ⟨rows,routed,count⟩ := admissibleExecution_routeMixedRows run.1
  obtain ⟨groups,out,compiled,_,length,entries⟩ := retirements?_of_admissible run.1 routed
  obtain ⟨inst,words,memory⟩ := physical_histories length count entries
  have hints := (host_inputs run.1 length entries ⟨fun _ => 0,fun _ => 0,fun _ => 0⟩).1
  refine ⟨rows,routed,groups,out,compiled,?_,?_⟩
  · rw [memorySources?,inst,words,memory]
    exact WriteMixedSourceTables.sourceTables?_of_release run routed data hint requested
  · have obs := WriteMixedHostTables.tables?_of_execution run.1 data
        (ordinary := rows.filterMap MixedCompiledRow.ordinaryObservation?) (by rw [routeObservations?,routed,Option.map_some])
    simp only [hostTables?,inst,hints,obs,WriteMixedControlTables.tables?_of_execution run routed data,
      Bind.bind,Option.bind_some,Option.pure_def]

end SP1Clean.TraceGen.SparseTape
