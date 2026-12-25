module

public import SP1Clean.Export.SparseFixedBlock
public import SP1Clean.Export.WriteGeneratedByteClients

/-! # The 75 original nonprovider tables on one sparse execution

The six ordered boundary slots use the same terminal inventory as the fixed membership
counts. Their two finalizer slots reuse the generated Memory source arrays. The
remaining tables are selected by the original verifier's typed position inventory.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard Export
open WriteProbe.SparseBoundary WriteProbe.AccessInventory WriteSourceRegistry WriteGeneratedByteClients

/-- Build the original six slots from their ordered terminals, sharing both generated finalizers. -/
@[expose] def boundaryTables? (snapshot : MemorySnapshot) (ends : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (memory : Source → Table SP1Field) : Option (Fin 6 → Table SP1Field) :=
  if fits : ∀ ram : Bool, WitnessGeneration.demandHeight (ends.filter (fun r => r.ram == ram)).length ≤ UInt64.size then
    let initial := fun ram => initialTable snapshot ram ends data (fits ram)
    let six := [initial false,initial true,terminalTable SnapshotMemoryEnsemble.channelName (by decide) ends data,
      memory (.finalizer false),memory (.finalizer true),terminalTable OrderedFinalProvider.channelName (by decide) ends data]
    some fun i => six[i.val]'i.isLt
  else none

/-- Compile every nonprovider before any of the original 23 Byte and Range providers is filled. -/
@[expose] def clientFamily? (image : ProgramImage) (source target : ExecutionSnapshot) (events : List ExecutionEvent)
    (groups : List Retirement) (out : SparseQueue.Cursor) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    Option (Origin → Table SP1Field) := do
  let keys := WriteBoundaryBuild.demandKeys events (observedPackets groups)
  let memory ← memorySources? source groups keys data hint
  let host ← hostTables? source target events groups data
  let fixed ← fixedTables? image source target events groups out data hint
  let ends := terminals source.sail.memorySnapshot (groups.flatMap Retirement.memory) keys data hint
  let head ← boundaryTables? source.sail.memorySnapshot ends data memory
  return fromFamilies head memory host.1 fixed host.2

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field)

private theorem boundaryTables?_of_execution (keys : List Nat) :
    let stream := MixedMemoryHistory.stream image source events rows
    let canon := MixedMemoryHistory.canonical run.1 routed
    boundaryTables? source.sail.memorySnapshot (terminals source.sail.memorySnapshot stream keys data hint) data
      (WriteMixedSourceTables.sourcesForKeys run routed data hint keys) = some
        (fun i : Fin 6 => (WriteBoundaryBuild.boundaryTables source.sail.memorySnapshot stream keys canon data hint)[i.val]'i.isLt) := by
  intro stream canon
  rw [boundaryTables?,dite_eq_left (fun ram => terminal_count_fit ram _ _ _ canon data hint)]
  rfl

/-- Every real sparse cut gives the original five table families, including all six ordered boundaries. -/
theorem clientFamily?_of_cuts {groups : List Retirement} {out : SparseQueue.Cursor × AccessFrontier}
    (ending : AtCut image source events events.length out) (len : groups.length = events.length) (count : rows.length = events.length)
    (atRows : ∀ i event, events[i]? = some event → ∃ r, groups[i]? = some r ∧ Retirement.At image source events rows i event r) :
    clientFamily? image source target events groups out.1 data hint = some (reference run routed data hint (observedPackets groups)) := by
  let packets := observedPackets groups
  let keys := WriteBoundaryBuild.demandKeys events packets
  obtain ⟨inst,words,memory⟩ := physical_histories len count atRows
  have mem := WriteMixedSourceTables.sourceTables?_of_release run routed data hint keys
  have hints := (host_inputs run.1 len atRows ⟨fun _ => 0,fun _ => 0,fun _ => 0⟩).1
  have obs := WriteMixedHostTables.tables?_of_execution run.1 data
      (ordinary := rows.filterMap MixedCompiledRow.ordinaryObservation?) (by rw [routeObservations?,routed,Option.map_some])
  have hosts : hostTables? source target events groups data =
      some (WriteMixedHostTables.table run.1 data,WriteMixedControlTables.table run routed data) := by
    simp only [hostTables?,inst,hints,obs,WriteMixedControlTables.tables?_of_execution run routed data,
      Bind.bind,Option.bind_some,Option.pure_def]
  have mems : memorySources? source groups keys data hint = some (WriteMixedSourceTables.sourcesForKeys run routed data hint keys) := by
    rw [memorySources?,inst,words,memory]
    exact mem
  have head := boundaryTables?_of_execution run routed data hint keys
  dsimp only [keys,packets] at mems head
  simp only [clientFamily?,mems,hosts,fixedTables?_of_cuts run routed data hint ending len count atRows,
    memory,head,Bind.bind,Option.bind_some,Option.pure_def]
  rfl

end SP1Clean.TraceGen.SparseTape
