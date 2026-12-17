module

public import SP1Clean.Proofs.Completeness.WriteDispatchReplay
import SP1ToMathlib.MultisetWalk.Indexed
import SP1Clean.Proofs.Completeness.WriteStreamExecution

/-! # Stream cursor continuity on the constructed WRITE rows

At each instruction cut the four counters are the actual stream deltas from the
incoming host. Only a WRITE changes the clock recorded on the stream cursor.
-/

public section

namespace SP1Clean.WriteEffects
open Semantics Machine FormalModel.Shard TraceGen Soundness

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
private noncomputable def cutCursor (image : ProgramImage) (source : ExecutionSnapshot) (events : List ExecutionEvent)
    (i : Nat) : StreamCursor SP1Field :=
  let state := ((executionTrajectory (policy SP1Prime image) image.program source.realize events i).getD source.realize)
  finalCursor ((events.take i).foldl advanceWriteClock source.clock) (.fromEndpoints source.host state.host)

private theorem cursor_step (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    (readers : WriteAllocation.Readers) {i e} (found : events[i]? = some e) :
    let point := cutCursor image source events
    match (Witness.position image source events readers e i).map Witness.Entry.dispatch with
    | none => point i = point (i+1)
    | some r => (r.previous,r.next r.flags) = (point i,point (i+1)) := by
  intro point
  obtain ⟨current,next,atCut,step⟩ := run.1.2.step_at found
  have atNext := executionTrajectory_succ (policy SP1Prime image) image.program source.realize events found
  rw [atCut,Option.bind_some,step.replay] at atNext
  obtain ⟨inside,entryAt⟩ := List.getElem?_eq_some_iff.mp found
  have through := List.take_succ_eq_append_getElem inside
  rw [entryAt] at through
  by_cases active : WriteObservations.isWriteCall e = true
  · cases e with
    | ordinary => contradiction
    | syscall call =>
      have write := of_decide_eq_true active
      obtain ⟨a,z,c,_,len,buf,entry,before,after,stored,_,read,emitted,_,packed,_⟩ :=
        Witness.native_position run readers found write
      cases Option.some.inj (before.symm.trans atCut)
      cases Option.some.inj (after.symm.trans atNext)
      obtain ⟨a,z,l,buf',c',before,after,otherRead,otherStore,_,ends⟩ := native_dispatch_at run found write
      cases Option.some.inj (atCut.symm.trans before)
      cases Option.some.inj (atNext.symm.trans after)
      cases Option.some.inj (stored.symm.trans otherStore)
      cases Option.some.inj (read.symm.trans otherRead)
      have clock : call.clock = current.clock := step.startsAt
      simp only [emitted,Option.map_some,packed,point,cutCursor,atCut,atNext,Option.getD_some,
        through,List.foldl_append,List.foldl_cons,List.foldl_nil,advanceWriteClock,ite_eq_left write,clock,ends]
      rfl
  · have off : Witness.position image source events readers e i = none := by
      apply Option.not_isSome_iff_eq_none.mp
      rwa [(Witness.native_position_active run readers found).1]
    have delta : ({} : WriteStreams).Binds current.host next.host := by
      cases e with
      | ordinary => cases step; constructor <;> simp
      | syscall call => exact nonwrite_streams step (fun w => active (decide_eq_true w))
    have prior := run.1.2.split i
    obtain ⟨a,left,_⟩ := prior
    cases Option.some.inj (atCut.symm.trans left.replay)
    have same : WriteStreams.fromEndpoints source.host next.host = (WriteStreams.fromEndpoints source.host current.host).append {} :=
      ((execution_streams left).append delta).unique
    have untouched (clk : Nat) : advanceWriteClock clk e = clk := by
      cases e with
      | ordinary => rfl
      | syscall call =>
        exact ite_eq_right (fun w => active (decide_eq_true w))
    simp only [off,Option.map_none,point,cutCursor,atCut,atNext,Option.getD_some,through,
      List.foldl_append,List.foldl_cons,List.foldl_nil,untouched,same]
    simp [WriteStreams.append]

/-- The constructed dispatch rows form one chronological walk, including an empty
dispatch list and a suffix of instructions after the last WRITE. -/
theorem dispatchInputs_walk (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) :
    Multiset.Walk.IsWalk (fun r : Dispatch SP1Field => (r.previous,r.next r.flags)) (initialCursor source.clock)
      (finalCursor (events.foldl advanceWriteClock source.clock) (.fromEndpoints source.host target.host))
      (dispatchInputs image source events) := by
  let readers : WriteAllocation.Readers := ⟨fun _ => 0,fun _ => 0,fun _ => 0⟩
  rw [(dispatchInputs_positions run readers).2,List.map_filterMap]
  have walk := Multiset.Walk.of_filterMap_zipIdx (fun r : Dispatch SP1Field => (r.previous,r.next r.flags))
    (fun x => (Witness.position image source events readers x.1 x.2).map Witness.Entry.dispatch)
    (cutCursor image source events) events 0 (fun i e found => by
      simp only [Nat.zero_add]
      have step := cursor_step run readers found
      dsimp only at step
      cases h : (Witness.position image source events readers e i).map Witness.Entry.dispatch <;> rwa [h] at step)
  have endCut : executionTrajectory (policy SP1Prime image) image.program source.realize events events.length = some target.realize := by
    rw [executionTrajectory,List.take_length]
    exact run.1.2.replay
  have start : cutCursor image source events 0 = initialCursor source.clock := by
    simp [cutCursor,executionTrajectory_zero,finalCursor,initialCursor,WriteStreams.fromEndpoints,ExecutionSnapshot.realize]
  have finish : cutCursor image source events events.length = finalCursor (events.foldl advanceWriteClock source.clock) (.fromEndpoints source.host target.host) := by
    simp only [cutCursor,endCut,Option.getD_some,List.take_length]
    rfl
  simpa only [Nat.zero_add,start,finish] using walk

end SP1Clean.WriteEffects
