module

public import SP1Clean.Proofs.Completeness.MutableHintQueue
public import SP1Clean.Proofs.Completeness.HintHandlerLedger
public import SP1Clean.Proofs.Completeness.WriteWitnessInputs
public import SP1Clean.Proofs.Completeness.WriteAllocationCursorTables
import SP1Clean.Proofs.Completeness.HintSnapshotLedger
import SP1Clean.Proofs.Operations.QueueAllocationEdges
import SP1Clean.Soundness.HostQueueOrder

/-! # Mutable queue entries on the generated hint and allocation tables

The four demand-padded tables retain the pull and push of every disabled row.
Active row inputs split the single chronological sequence into their registered table families.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.MutableHintQueue
open Circuit Air.Flat WitnessGeneration Semantics Machine FormalModel.Shard Soundness HostHintQueue WriteEffects WriteAllocation

/-- Physical pulls and pushes of the given gated transition, including a zero-weight row. -/
@[expose] def pair {I : Type} (edge : I → State SP1Field × State SP1Field) (r : I × SP1Field) : List (Interaction SP1Field) :=
  [stateChannel.pulledIfValue r.2 (edge r.1).1,stateChannel.pushedIfValue r.2 (edge r.1).2]

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
  (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (data : ProverData SP1Field)

/-- Both queue sites of the generated HINT_READ table in physical order. -/
theorem read_ledger :
    (HintHandlers.readTable run data).interactionsWith stateChannel.toRaw =
      (guardedRows (HintHandlers.readRows (HintHandlers.history image source events))).flatMap
        (pair (fun (r : HostHintReadChip.Inputs SP1Field) => (r.previous,r.next))) := by
  apply Table.ofInputs_ledger
  case bound =>
    have height := HintHandlers.tables_heights run data
    exact (guardedRows_length _).trans_le (height.1.symm.le.trans (height.2.1.trans (by decide)))
  case demand => intro _; trivial
  intro env
  have law := (HostQueueOrder.readView (p := SP1Prime)).interactions env
  change _ = [stateChannel.pulledIfValue (env HostHintReadCoverage.activity) _,stateChannel.pushedIfValue (env HostHintReadCoverage.activity) _] at law
  rw [HostHintReadCoverage.decoded_activity] at law
  exact law

/-- Both signed sites of either HINT_LEN table, retaining every padding row. -/
theorem length_ledger (empty : Bool) :
    (HintHandlers.lengthTable run empty data).interactionsWith stateChannel.toRaw =
      (guardedRows (HintHandlers.lengthRows empty (HintHandlers.history image source events))).flatMap
        (pair (fun (r : HostHintLengthChip.Inputs SP1Field) => (r.previous,r.next))) := by
  apply Table.ofInputs_ledger
  case bound =>
    have height := (HintHandlers.tables_heights run data).2.2.1 empty
    exact (guardedRows_length _).trans_le (height.1.symm.le.trans (height.2.trans (by decide)))
  case demand => intro _; trivial
  intro env
  have law := (HostQueueOrder.lengthView empty (p := SP1Prime)).interactions env
  change _ = [stateChannel.pulledIfValue (env (varFromOffset HostHintLengthChip.RowInput 0).2)
    (valueFromOffset HostHintLengthChip.Inputs 0 env).previous,stateChannel.pushedIfValue (env (varFromOffset HostHintLengthChip.RowInput 0).2)
    (valueFromOffset HostHintLengthChip.Inputs 0 env).next] at law
  rw [Guarded.eval_activity,eval_varFromOffset_valueFromOffset,← HostQueueOrder.length_input] at law
  exact law

/-- Both signed sites of the allocator opening table, including a zero-buffer hook. -/
theorem opening_ledger (rows : List (Open SP1Field)) (fit) :
    (openTable rows data fit).interactionsWith stateChannel.toRaw =
      (guardedRows rows).flatMap (pair (fun (r : Open SP1Field) => (r.previous,r.outgoing))) :=
  Table.ofInputs_ledger openComponent (guardedRows rows) data ((guardedRows_length _).trans_le fit)
    (fun _ => trivial) _ _ openInput_queue

private theorem split_hints (rows : List HintHandlers.Row) :
    ((HintHandlers.readRows rows).map (fun r => (r.previous,r.next)) ++
      (HintHandlers.lengthRows false rows).map (fun r => (r.previous,r.next)) ++
      (HintHandlers.lengthRows true rows).map (fun r => (r.previous,r.next))).Perm (rows.map hintEdge) := by
  induction rows with
  | nil => exact .nil
  | cons row rest ih =>
    cases row with
    | read r => exact ih.cons (r.previous,r.next)
    | length tag r =>
      cases tag with
      | false => exact (List.perm_middle.append_right _).trans (ih.cons (r.previous,r.next))
      | true => exact List.perm_middle.trans (ih.cons (r.previous,r.next))

include run in
/-- The physical table-family order permutes exactly the queue edges at the original event cuts. -/
theorem generated_edges (readers : Readers) {entries : List Witness.Entry}
    (built : Witness.native? image source events readers = some entries) :
    let hs := HintHandlers.history image source events
    let opens := (Witness.inputs entries).openings
    (((HintHandlers.readRows hs).map (fun r => (r.previous,r.next)) ++
      (HintHandlers.lengthRows false hs).map (fun r => (r.previous,r.next)) ++
      (HintHandlers.lengthRows true hs).map (fun r => (r.previous,r.next))) ++
      opens.map (fun r => (r.previous,r.outgoing))).Perm (events.zipIdx.flatMap (atCut image source events readers)) := by
  obtain ⟨es,collected,classified,_⟩ := Witness.native_inputs run readers
  cases Option.some.inj (built.symm.trans collected)
  let hs := HintHandlers.history image source events
  let h (x : ExecutionEvent × Nat) := HintHandlers.at? image source events x.2
  have indices : events.zipIdx.map Prod.snd = (List.finRange events.length).map Fin.val := by
    apply List.ext_getElem <;> simp
  have headers : events.zipIdx.filterMap h = hs := by
    change _ = (List.finRange events.length).filterMap (fun i => HintHandlers.at? image source events i.val)
    have projected := congrArg (List.filterMap (HintHandlers.at? image source events)) indices
    simpa only [List.filterMap_map,Function.comp_def,h] using projected
  dsimp only
  apply ((split_hints hs).append_right _).trans
  rw [← headers,classified]
  simp only [Witness.inputs,List.filterMap_eq_flatMap_toList,List.map_flatMap,List.flatMap_assoc]
  apply List.Perm.trans (List.flatMap_append_perm _ _ _)
  apply List.Perm.of_eq
  apply List.flatMap_congr
  intro x _
  unfold atCut edges
  change _ ++ _ = (h x).toList.map hintEdge ++ _
  apply congrArg ((h x).toList.map hintEdge ++ ·)
  cases pos : Witness.position image source events readers x.1 x.2 with
  | none => rfl
  | some e => cases alloc : e.allocation <;> simp [alloc]

end SP1Clean.TraceGen.MutableHintQueue
