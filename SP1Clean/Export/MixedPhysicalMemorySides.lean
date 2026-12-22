module

public import SP1Clean.Export.OrdinaryMemoryBuckets
public import SP1Clean.Export.WriteMixedSourceRecords
import SP1Clean.Export.WriteRefreshTables
public import SP1Clean.Proofs.Completeness.MixedSyscallMemoryLedger
import SP1Clean.Proofs.Completeness.MixedHintMemoryMessages
import SP1Clean.Proofs.Completeness.MixedMemoryHandoffLedger

/-! # Complete interior of the physical SP1Memory ledger

The two unit-message lists of the original 29 generating tables are precisely the
record stream of the mixed execution. A register refresh, a HINT_READ word and each
of the three ECALL references retain their separate chronology and multiplicities.
-/

public section

namespace SP1Clean.Export.MixedPhysicalMemory
open Clean.Air.Flat (typedTableInteractionsWith)
open Channels Semantics Soundness Machine TraceGen FormalModel.Shard
open WriteProbe.AccessInventory OrdinaryMemoryTransfers MixedMemoryHistory

/-- The original instruction and refresh sources, grouped in the order of the mixed stream partition. -/
@[expose] def interior : List Source :=
  [.refresh] ++ (InstructionChipId.all.map .ordinary ++ [.host .ecall]) ++ [.host (.word false), .host (.word true)]

private theorem ecall_partition (rows : List MixedCompiledRow) :
    (rows.flatMap instruction).Perm (rows.flatMap ordinaryAccesses ++ rows.flatMap syscallAccesses) := by
  apply List.Perm.trans _ (List.flatMap_append_perm rows ordinaryAccesses syscallAccesses).symm
  apply List.Perm.flatMap_left
  intro r _
  cases r <;> simp [ordinaryAccesses, syscallAccesses]

private theorem partition (image : ProgramImage) (source : ExecutionSnapshot) (events : List ExecutionEvent)
    (rows : List MixedCompiledRow) (length : rows.length = events.length) :
    (stream image source events rows).Perm
      (((MixedBumpInput.memoryRows (rows.map MixedCompiledRow.bumpInput)).map MemoryHistoryAccess.ofMemoryBump ++
        (rows.flatMap ordinaryAccesses ++ rows.flatMap syscallAccesses)) ++
        (HintReadTransfers.history image source events).map (fun e => MixedMemoryHistory.hint e.2)) := by
  apply (stream_partition image source events rows length).trans
  apply List.Perm.append_right
  exact (cpu_partition rows).trans ((ecall_partition rows).append_left _)

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (requested : List ℕ) (data : ProverData SP1Field) (hint : ProverHint SP1Field)

/-- The actual unit pushes or pulls of the constructed interior tables, retaining every occurrence. -/
theorem interior_side (post : Bool) :
    let tables := WriteMixedSourceTables.sourcesForKeys run routed data hint requested
    (interior.flatMap (fun id => OrdinaryMemory.side post (typedTableInteractionsWith (tables id) memoryChannel))).Perm
      ((stream image source events rows).map (message post)) := by
  intro tables
  let ledger (id) := typedTableInteractionsWith (tables id) memoryChannel
  let regs := MixedBumpInput.memoryRows (rows.map MixedCompiledRow.bumpInput)
  let tape := HintReadTransfers.history image source events
  let fit := WriteMixedSourceTables.heights run routed
  obtain ⟨inputs, bumped, _, _, _, regValid, _⟩ := admissibleExecution_mixedBumpInventory run.1
  rw [routeBumpInputs?, routed, Option.map_some] at bumped
  cases Option.some.inj bumped
  have bumps := InstalledAssembly.bumpTables_registerMemory regs (MixedBumpInput.stateRows (rows.map MixedCompiledRow.bumpInput))
    data fit.memory fit.state regValid
  have calls := syscall_table_sides run.1 routed data hint fit.ecall
  have words := hint_ledgers run.1 data fit.hint
  have one : (OrdinaryMemory.side post (ledger .refresh)).Perm ((regs.map MemoryHistoryAccess.ofMemoryBump).map (message post)) := by
    rw [List.map_map]
    cases post <;> apply List.Perm.of_eq <;> first | exact bumps.1 | exact bumps.2
  have two : (InstructionChipId.all.flatMap (fun id => OrdinaryMemory.side post (ledger (.ordinary id)))).Perm
      ((rows.flatMap ordinaryAccesses).map (message post)) := OrdinaryMemoryTransfers.tables run routed post (fun _ => data) hint fit.ordinary
  have three : (OrdinaryMemory.side post (ledger (.host .ecall))).Perm ((rows.flatMap syscallAccesses).map (message post)) := by
    cases post <;> first | exact calls.1 | exact calls.2
  have four : ((OrdinaryMemory.side post (ledger (.host (.word false)))) ++ OrdinaryMemory.side post (ledger (.host (.word true)))).Perm
      ((tape.map (fun e => MixedMemoryHistory.hint e.2)).map (message post)) := by
    rw [List.map_map]
    cases post <;> first | exact words.1 | exact words.2
  obtain ⟨_, atRows, size⟩ := admissibleExecution_routeMixedRows run.1
  have length : rows.length = events.length := Option.some.inj (routed.symm.trans atRows) ▸ size
  apply List.Perm.trans _ ((partition image source events rows length).map (message post)).symm
  simpa only [interior, List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append, Function.comp_def] using (one.append (two.append three)).append four

end SP1Clean.Export.MixedPhysicalMemory
