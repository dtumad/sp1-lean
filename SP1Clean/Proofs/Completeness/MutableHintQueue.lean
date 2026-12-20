module

public import SP1Clean.Proofs.Completeness.HintHandlerHistory
public import SP1Clean.Proofs.Completeness.WriteWitnessPosition
import SP1Clean.Semantics.Host.QueueReplay

/-! # The mutable hint queue at successive original tape cuts

A HINT_LEN preserves the live head, HINT_READ consumes its actual node, and an allocating
WRITE prepends precisely its batch. The queue clock advances even for empty hook replies.
-/

public section

namespace SP1Clean.TraceGen.MutableHintQueue
open Semantics Machine FormalModel.Shard WriteEffects WriteAllocation HintQueue HostHintQueue

/-- Physical queue states before and after a HINT handler. -/
@[expose] def hintEdge : HintHandlers.Row → State SP1Field × State SP1Field
  | .length _ r => (r.previous,r.next)
  | .read r => (r.previous,r.next)

/-- All physical queue operations at a position. An opening exists for a hook with zero returned buffers. -/
@[expose] def edges (hint : Option HintHandlers.Row) (opening : Option (Open SP1Field)) : List (State SP1Field × State SP1Field) :=
  hint.toList.map hintEdge ++ opening.toList.map fun o => (o.previous,o.outgoing)

/-- State carried on the mutable queue channel after the indicated tape prefix. -/
@[expose] def stateAt (events : List ExecutionEvent) (cut : Nat) (store : Store × Nat) : State SP1Field :=
  State.encode ((events.take cut).foldl advanceQueueClock 0) store.2 store.1.size

private theorem unchanged {current next : ExecutionState} {program : Semantics.GuestProgram} {host : HostPolicy}
    {call : CoreSyscallEvent} (step : ExecutionStep host program current (.syscall call) next)
    (noWrite : call.rawCode ≠ SyscallKind.write.code) (noRead : call.rawCode ≠ SyscallKind.hintRead.code)
    (cursor : Store × Nat) : advance? current.host next.host cursor (.syscall call) = some cursor := by
  have same := replayStep?_hints_unchanged (fun _ h => by cases h; exact ⟨noWrite,noRead⟩) step.replay
  cases step with
  | syscall success =>
    obtain ⟨pc,exec,_,_,_,_,_,eq⟩ := HostState.step_observations success
    have decode := (SyscallKind.decode?_eq_some_iff call.rawCode exec.kind).mpr (by rw [eq]; rfl)
    have noPop : exec.kind ≠ .hintRead := fun h => noRead (eq ▸ congrArg SyscallKind.code h)
    dsimp only at same
    simp [advance?,decode,HostState.hintUpdate,noPop,same,HintQueue.Update.apply?,HintQueue.prepend]

private theorem written {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (readers : Readers)
    {cut : Nat} {call : CoreSyscallEvent} (present : events[cut]? = some (.syscall call)) (write : call.rawCode = SyscallKind.write.code)
    {before after : Store × Nat}
    (pre : storeAfter? (policy SP1Prime image) image.program source.realize (events.take cut) (ofList source.host.io.hints) = some before)
    (post : storeAfter? (policy SP1Prime image) image.program source.realize (events.take (cut+1)) (ofList source.host.io.hints) = some after) :
    let h := HintHandlers.at? image source events cut
    let w := (Witness.position image source events readers (.syscall call) cut).bind Witness.Entry.allocation
    let es := edges h (w.map BatchRows.opening)
    stateAt events cut before :: es.map Prod.snd =
      es.map Prod.fst ++ [stateAt events (cut+1) after] := by
  obtain ⟨current,_,cursor,advanced,len,buffer,entry,atCut,_,stored,final,read,emitted,_,_,_,alloc,allowed⟩ :=
    Witness.native_position run readers present write
  cases Option.some.inj (pre.symm.trans stored)
  cases Option.some.inj (post.symm.trans final)
  obtain ⟨inside,label⟩ := List.getElem?_eq_some_iff.mp present
  have takeEq := (List.take_succ_eq_append_getElem inside).trans (congrArg (fun e => events.take cut ++ [e]) label)
  obtain ⟨s,_,reached,step⟩ := run.1.2.step_at present
  cases Option.some.inj (reached.symm.trans atCut)
  have clock : call.clock = current.clock := step.startsAt
  let route := WriteRoute.ofDescriptor call.arg1
  let bytes := WriteObservations.payload buffer call.arg2.toNat len.toNat
  let earlier := WriteStreams.fromEndpoints source.host current.host
  let batch := batchFor route earlier current.host bytes
  have absent : HintHandlers.at? image source events cut = none := by
    simp [HintHandlers.at?,present,atCut,pre,HintHandlers.fromCall?,write,SyscallKind.code]
  change entry.allocation = batch.map _ at alloc
  dsimp only
  rw [absent,emitted,Option.bind_some,alloc]
  cases enabled : batch with
  | none =>
    obtain ⟨s,_,length,words,c,a,reached,_,obs,initial,finish,_,_,result,_⟩ := native_store_at run present write
    cases Option.some.inj (reached.symm.trans atCut)
    cases Option.some.inj (obs.symm.trans read)
    cases Option.some.inj (pre.symm.trans initial)
    cases Option.some.inj (post.symm.trans finish)
    have noWork : route.allocations current.host bytes = [] ∧ usesQueue call = false := by
      cases routing : route <;> simp [batch,batchFor,batchAt,routing] at enabled <;>
        simp_all [usesQueue,SyscallKind.code,show WriteRoute.ofDescriptor call.arg1 = route from rfl,WriteRoute.allocations]
    change after = prepend before.1 before.2 (route.allocations current.host bytes) at result
    simp [edges,stateAt,takeEq,advanceQueueClock,noWork.2,result,noWork.1,prepend]
  | some b =>
    have valid := allowed b enabled
    have used : usesQueue call = true := by
      cases routing : route <;> simp [batch,batchFor,batchAt,routing] at enabled <;>
        simp_all [usesQueue,SyscallKind.code,show WriteRoute.ofDescriptor call.arg1 = route from rfl]
    simp only [edges,Option.map_some,Option.toList_none,Option.toList_some,List.map_nil,List.nil_append,
      List.map_cons,List.cons_append,Batch.rows]
    rw [valid.outgoing]
    simp [stateAt,takeEq,advanceQueueClock,used,clock,Batch.openRow]

/-- The chronological mutable queue accesses of one original event. -/
@[expose] noncomputable def atCut (image : ProgramImage) (source : ExecutionSnapshot) (events : List ExecutionEvent)
    (readers : Readers) (e : ExecutionEvent × Nat) : List (State SP1Field × State SP1Field) :=
  edges (HintHandlers.at? image source events e.2)
    (((Witness.position image source events readers e.1 e.2).bind Witness.Entry.allocation).map BatchRows.opening)

private theorem cut_link {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (readers : Readers)
    {event : ExecutionEvent} {cut : Nat} (present : events[cut]? = some event) {before after : Store × Nat}
    (pre : storeAfter? (policy SP1Prime image) image.program source.realize (events.take cut) (ofList source.host.io.hints) = some before)
    (post : storeAfter? (policy SP1Prime image) image.program source.realize (events.take (cut+1)) (ofList source.host.io.hints) = some after) :
    let es := atCut image source events readers (event,cut)
    stateAt events cut before :: es.map Prod.snd = es.map Prod.fst ++ [stateAt events (cut+1) after] := by
  by_cases yes : WriteObservations.isWriteCall event
  · cases event with
    | ordinary => contradiction
    | syscall call => exact written run readers present (of_decide_eq_true yes) pre post
  have absent : Witness.position image source events readers event cut = none := by
    have active := (Witness.native_position_active run readers present).1
    simpa [yes] using active
  obtain ⟨current, next, reached, step⟩ := run.1.2.step_at present
  obtain ⟨s, earlier, _⟩ := run.1.2.split cut
  cases Option.some.inj (earlier.replay.symm.trans reached)
  obtain ⟨inside,label⟩ := List.getElem?_eq_some_iff.mp present
  have takeEq := (List.take_succ_eq_append_getElem inside).trans (congrArg (fun e => events.take cut ++ [e]) label)
  have advanced : advance? current.host next.host before event = some after := by
    rw [takeEq,storeAfter_append earlier,pre,Option.bind_some] at post
    cases got : advance? current.host next.host before event with
    | none => simp [storeAfter?,step.replay,got] at post
    | some q => simpa [storeAfter?,step.replay,got] using post
  dsimp only
  simp only [atCut,absent,Option.bind_none,Option.map_none,edges,Option.toList_none,List.map_nil,List.append_nil]
  cases event with
  | ordinary =>
    cases Option.some.inj advanced
    simp [HintHandlers.at?,present,stateAt,takeEq,advanceQueueClock]
  | syscall call =>
    have noWrite : call.rawCode ≠ SyscallKind.write.code := by simpa [WriteObservations.isWriteCall] using yes
    have safe (noRead : call.rawCode ≠ SyscallKind.hintRead.code) := unchanged step noWrite noRead before
    cases step with
    | syscall success =>
      obtain ⟨pc,ex,_,_,executed,_,_,eventEq⟩ := HostState.step_observations success
      simp only [HintHandlers.at?,present,reached,pre,Option.bind_eq_bind,Option.bind_some]
      by_cases read : call.rawCode = SyscallKind.hintRead.code
      · have decoded := (SyscallKind.decode?_eq_some_iff call.rawCode .hintRead).mpr read.symm
        cases found : node? before.1 before.2 with
        | none => simp [advance?,decoded,HostState.hintUpdate,Update.apply?,pop?,found] at advanced
        | some node =>
          simp only [advance?,decoded,HostState.hintUpdate,ite_true,Update.apply?,pop?,found,Option.map_some,
            Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at advanced
          cases advanced
          simp [HintHandlers.fromCall?,read,executed,hintEdge,HostHintReadChip.populate,HostHintReadChip.Inputs.next,
            HostControl.message,NodeRecord.encode,found,stateAt,takeEq,advanceQueueClock,usesQueue,State.encode]
      · cases Option.some.inj (advanced.symm.trans (safe read))
        by_cases len : call.rawCode = SyscallKind.hintLength.code
        · simp only [HintHandlers.fromCall?,ite_eq_right read,ite_eq_left len,executed,Option.map_some]
          simp [len,hintEdge,HostHintLengthChip.populate,HostHintLengthChip.Inputs.next,
            HostControl.message,stateAt,takeEq,advanceQueueClock,usesQueue,State.encode]
        · simp [HintHandlers.fromCall?,read,len,noWrite,stateAt,takeEq,advanceQueueClock,usesQueue]

/-- All original HINT and allocating WRITE headers telescope from the incoming source to the
actual final clock, live head and historical frontier. This also covers a stationary empty tape. -/
theorem ordered {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (readers : Readers)
    {final : Store × Nat}
    (finish : storeAfter? (policy SP1Prime image) image.program source.realize events (ofList source.host.io.hints) = some final) :
    let initial := stateAt events 0 (ofList source.host.io.hints)
    let es := events.zipIdx.flatMap (atCut image source events readers)
    initial :: es.map Prod.snd = es.map Prod.fst ++ [stateAt events events.length final] := by
  let initial := stateAt events 0 (ofList source.host.io.hints)
  let emit := atCut image source events readers
  have earlier (i : Nat) (bound : i ≤ events.length) (q : Store × Nat)
      (pre : storeAfter? (policy SP1Prime image) image.program source.realize (events.take i) (ofList source.host.io.hints) = some q) :
      let es := (events.zipIdx.take i).flatMap emit
      initial :: es.map Prod.snd = es.map Prod.fst ++ [stateAt events i q] := by
    induction i generalizing q with
    | zero => cases Option.some.inj pre; rfl
    | succ i ih =>
      have inside : i < events.length := by omega
      obtain ⟨_,b,_,_,stored,_⟩ := admissibleExecution_hintInventory run i
      have prior := ih (by omega) b stored
      have linked := cut_link run readers (List.getElem?_eq_getElem inside) stored pre
      have found : events.zipIdx[i]? = some (events[i],i) := by simp [List.getElem?_zipIdx,List.getElem?_eq_getElem inside]
      obtain ⟨here,index⟩ := List.getElem?_eq_some_iff.mp found
      dsimp only at prior linked ⊢
      rw [List.take_succ_eq_append_getElem here,index,List.flatMap_append]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append]
      rw [← List.cons_append,prior,List.append_assoc,List.singleton_append,List.append_assoc]
      exact congrArg (_ ++ ·) linked
  have all := earlier events.length (le_refl _) final (by simpa only [List.take_length] using finish)
  simpa only [List.take_of_length_le (show events.zipIdx.length ≤ events.length by simp)] using all

end SP1Clean.TraceGen.MutableHintQueue
