module

public import SP1Clean.Proofs.Completeness.SparseRetirements
public import SP1Clean.Proofs.Completeness.MixedProgramFetches
public import SP1Clean.Proofs.Completeness.HintQueueFixedReaders
public import ToClean.Air.ComputedReadCounts

/-! # Fixed instruction and immutable HINT payloads from sparse retirements

Fetches select eligible committed ROM rows at the actual compiled PCs. Every metadata and
word read, including the closing snapshot, is counted against its incoming provider.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen
open Circuit Air.Flat Semantics Machine FormalModel.Shard

namespace MixedProgramFetches
open FixedProgramProvider.Preprocessed

/-- Fetch and validate every real ROM request before assigning its physical multiplicity. -/
@[expose] def table? (image : ProgramImage) (tape : List MixedCompiledRow) (data : ProverData SP1Field) : Option (Table SP1Field) :=
  let ids := do
    let ms ← tape.mapM (fetch? image)
    ms.mapM fun m =>
      let i := (rows image).idxOf m
      if h : i < (rows image).length then some (⟨i,h.trans_le (length_le_height (p := SP1Prime) image)⟩ : Fin (height (p := SP1Prime) image)) else none
  ids.map fun hits => countedTable image hits data

/-- Canonical fetch routing selects precisely the semantic compiler's fixed ROM table. -/
theorem table?_of_execution {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {tape : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some tape)
    (data : ProverData SP1Field) : table? image tape data = some (table run routed data) := by
  have ready (r : MixedCompiledRow) (m : r ∈ tape) : (fetch? image r).isSome := by
    obtain ⟨_,found,_⟩ := row_fetch run routed r m
    exact Option.isSome_iff_exists.mpr ⟨_,found⟩
  have fetched : tape.mapM (fetch? image) = some (messages run routed) := List.mapM_option_eq_attach_map _ _ ready
  let pick (m : Channels.ProgramMsg SP1Field) :=
    let i := (rows image).idxOf m
    if h : i < (rows image).length then some (⟨i,h.trans_le (length_le_height (p := SP1Prime) image)⟩ : Fin (height (p := SP1Prime) image)) else none
  have fits (m : Channels.ProgramMsg SP1Field) (used : m ∈ messages run routed) :
      (rows image).idxOf m < (rows image).length :=
    List.idxOf_lt_length_iff.mpr ((rows_of_valid (p := SP1Prime) image run.1.1.1.1).symm ▸ messages_covered run routed m used)
  have ok (m : Channels.ProgramMsg SP1Field) (used : m ∈ messages run routed) : (pick m).isSome := by simp [pick,fits m used]
  have chosen : (messages run routed).mapM pick = some (fetchIndices image run.1.1.1.1 _ (messages_covered run routed)) := by
    rw [List.mapM_option_eq_attach_map pick _ ok]
    apply congrArg some
    apply List.map_congr_left
    intro m _
    apply Fin.ext
    simp only [pick,dite_eq_left (fits m.val m.property),Option.get_some]
    rfl
  change ((tape.mapM (fetch? image)).bind fun ms => ms.mapM pick).map _ = _
  simp only [fetched,Option.bind_some,chosen,Option.map_some,table]

end MixedProgramFetches

namespace SparseTape
open Semantics.HintQueue HintQueueReaders

/-- All chronological handler reads together with the outgoing snapshot walk, before splitting by pointer. -/
@[expose] def queueDemand (target : ExecutionSnapshot) (groups : List Retirement) (cursor : SparseQueue.Cursor) : Demand :=
  collect (groups.map Retirement.hintDemand) (snapshot cursor.store.1 cursor.store.2 target.host.io.hints)

/-- Count the actual reads of incoming nodes and words over all retirement cuts and the closing queue. -/
@[expose] def incoming (source target : ExecutionSnapshot) (groups : List Retirement) (cursor : SparseQueue.Cursor) : Demand :=
  (queueDemand target groups cursor).select (fun ptr => ptr ≤ source.host.io.hints.length)

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow} {groups : List Retirement} {out : SparseQueue.Cursor × AccessFrontier}
    (ending : AtCut image source events events.length out) (len : groups.length = events.length)
    (atRows : ∀ i event, events[i]? = some event → ∃ r, groups[i]? = some r ∧ Retirement.At image source events rows i event r)

include ending len atRows in
/-- The whole observed demand agrees with the canonical per-cut history and closing store. -/
theorem queueDemand_of_cuts : queueDemand target groups out.1 =
    collect (history image source events) (snapshot (finalCursor run).1 (finalCursor run).2 target.host.io.hints) := by
  let row (i : Fin events.length) := groups[i.val]'(by rw [len]; exact i.isLt)
  have spine : (List.finRange events.length).map row = groups := by
    apply List.ext_getElem
    · simpa using len.symm
    · intro i l h; simp [row]
  have each (i : Fin events.length) : at? image source events i.val = some (row i).hintDemand := by
    obtain ⟨r,found,atRow⟩ := atRows i.val _ (List.getElem?_eq_getElem i.isLt)
    have hit : row i = r := Option.some.inj ((List.getElem?_eq_getElem (i.isLt.trans_eq len.symm)).symm.trans found)
    exact hit ▸ atRow.hintDemand
  have demands : history image source events = groups.map Retirement.hintDemand := by
    rw [← spine,List.map_map,history]
    exact List.filterMap_eq_map_iff_forall_eq_some.mpr fun i _ => each i
  have final := ending.1.stored
  rw [List.take_length,finalCursor_done run] at final
  simp only [queueDemand,demands,Option.some.inj final]

include ending len atRows in
/-- The finite incoming-reader tape coincides with the complete semantic reader inventory. -/
theorem incoming_of_cuts : incoming source target groups out.1 = incomingDemand run := by
  rw [incoming,queueDemand_of_cuts run ending len atRows]
  rfl

/-- The two fixed immutable HINT providers use just the initial inventory and actual incoming reads. -/
@[expose] def fixedHintTables? (hints : List Bytes) (reads : Demand) (data : ProverData SP1Field) : Option (Table SP1Field × Table SP1Field) := do
  let ns ← (sourceTable hints).countedPayload? HostHintQueue.nodeChannel (fun r good _ => (sourceTable_sound hints r good).1)
    (HostHintQueue.source_height_lt_uint64 hints) reads.nodes data
  let ws ← (HostHintQueue.sourceWordInventory hints).countedPayload? HostHintQueue.wordChannel
    (fun r good _ => (sourceWordTable_sound hints r (HostHintQueue.sourceWordInventory_spec hints r good)).1)
    (HostHintQueue.sourceWord_height_lt_uint64 hints) reads.words data
  return (ns,ws)

/-- All active requests are covered by genuine incoming immutable cells. -/
theorem fixedHintTables?_of_execution {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (data : ProverData SP1Field) :
    fixedHintTables? source.host.io.hints (incomingDemand run) data = some (fixedNodes run data,fixedWords run data) := by
  obtain ⟨cursor,done,valid,ext⟩ := native_demand run
  cases Option.some.inj (done.symm.trans (finalCursor_done run))
  have ⟨nodes,words⟩ := incoming_covered ext valid (run.2.2.2.1 .liveHints) (run.2.2.2.1 .liveHintBytes)
  change ∀ r ∈ (incomingDemand run).nodes, (sourceTable source.host.io.hints).Spec r at nodes
  change ∀ r ∈ (incomingDemand run).words, (HostHintQueue.sourceWordInventory source.host.io.hints).Spec r at words
  let hints := source.host.io.hints
  have ns := (sourceTable hints).countedPayload?_of_covered HostHintQueue.nodeChannel
    (fun r good _ => (sourceTable_sound hints r good).1) (HostHintQueue.source_height_lt_uint64 hints) _ nodes data
  have ws := (HostHintQueue.sourceWordInventory hints).countedPayload?_of_covered HostHintQueue.wordChannel
    (fun r good _ => (sourceWordTable_sound hints r (HostHintQueue.sourceWordInventory_spec hints r good)).1)
    (HostHintQueue.sourceWord_height_lt_uint64 hints) _ words data
  dsimp only [hints] at ns ws
  unfold fixedHintTables?
  rw [ns,ws]
  rfl

end SparseTape
end SP1Clean.TraceGen
