module

import SP1Clean.Proofs.Completeness.WriteCursorWalk
public import SP1Clean.Proofs.Completeness.WriteStreamTerminal
public import SP1Clean.Proofs.Completeness.WriteEffectAssembly
import SP1Clean.Proofs.Operations.WriteChronologyRows
import ToClean.Air.WalkLedger
import ToClean.Air.GuardedLedger

/-! # Exact physical funding of the chronological WRITE cursor

The verifier opens the cursor once. Each padded dispatcher contributes a pull and
a push, and the fixed closing row consumes the latest clock with the four final counters.
-/

public section

open Clean hiding Table

namespace SP1Clean.WriteEffects
open Circuit Air.Flat Semantics Machine FormalModel.Shard TraceGen Soundness
variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}

private theorem close_pull (source target : ExecutionSnapshot) (events : List ExecutionEvent) (data : ProverData SP1Field) :
    (closeTable source target events data).interactionsWith cursorChannel.toRaw =
      [cursorChannel.pulledValue (finalCursor (events.foldl advanceWriteClock source.clock) (.fromEndpoints source.host target.host))] := by
  let c := closeComponent (p := SP1Prime) source target
  let input := closeInput source target events
  let own := c.inputData [input] data
  let stop := finalCursor (p := SP1Prime) target.clock (.fromEndpoints source.host target.host)
  unfold closeTable
  rw [Table.build_interactions]
  let env := Environment.fromArray (c.buildRow input own (.empty _)) own
  change (closeComponent source target).operations.interactionValuesWith cursorChannel.toRaw env ++ [] = _
  rw [List.append_nil,close_cursor_at]
  have decoded : valueFromOffset CloseInput 0 env = input := c.rowInput_buildRow input own own (.empty _)
  change [cursorChannel.pulledValue ((valueFromOffset CloseInput 0 env).source stop)] = _
  rw [decoded]
  rfl

/-- The generated dispatcher's two occurrences at every padded row together with the
public initial push and singleton terminal pull give a balanced physical ledger. -/
theorem compiled_cursor (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {readers : WriteAllocation.Readers} {entries : List Witness.Entry}
    (collected : Witness.native? image source events readers = some entries) (data : ProverData SP1Field) (fits) :
    let table := dispatchTable (Witness.inputs entries).dispatches data fits
    let xs := [cursorChannel.pushedValue (initialCursor source.clock)] ++ table.interactionsWith cursorChannel.toRaw ++
      (closeTable source target events data).interactionsWith cursorChannel.toRaw
    xs.length = 2 + 2 * WitnessGeneration.demandHeight (events.countP WriteObservations.isWriteCall) ∧
      xs.length < SP1Prime ∧ LogUpBalanced xs := by
  intro table xs
  let rows := (Witness.inputs entries).dispatches
  let start := initialCursor (p := SP1Prime) source.clock
  let last := finalCursor (p := SP1Prime) (events.foldl advanceWriteClock source.clock) (.fromEndpoints source.host target.host)
  let ch := cursorChannel (p := SP1Prime)
  let edge := fun r : Dispatch SP1Field => (r.previous,r.next r.flags)
  have generated : rows = dispatchInputs image source events := by
    have proj := Witness.dispatch_projection image source.host readers source.clock source.realize (HintQueue.ofList source.host.io.hints) events
    rw [← Witness.native?,collected,Option.map_some,native_dispatch_replay run] at proj
    exact (Option.some.inj proj).symm
  have length : rows.length = events.countP WriteObservations.isWriteCall := (congrArg List.length generated).trans (dispatchInputs_valid run).1
  have real : table.interactionsWith ch.toRaw = (WitnessGeneration.guardedRows rows).flatMap dispatchCursors := by
    apply Table.ofInputs_ledger dispatchComponent (WitnessGeneration.guardedRows rows) data
      ((WitnessGeneration.guardedRows_length rows).trans_le fits) (fun _ => trivial)
    exact dispatch_cursors_at
  have ledger : xs = [ch.pushedValue start] ++ (WitnessGeneration.guardedRows rows).flatMap dispatchCursors ++ [ch.pulledValue last] := by
    dsimp only [xs]
    rw [close_pull,real]
  have sizes (rs : List (Dispatch SP1Field × SP1Field)) : (rs.flatMap dispatchCursors).length = 2 * rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons]; change 2 + _ = _; omega
  have count : xs.length = 2 + 2 * WitnessGeneration.demandHeight (events.countP WriteObservations.isWriteCall) := by
    rw [ledger,List.length_append,List.length_append,sizes,WitnessGeneration.guardedRows_length,length]
    simp
    omega
  obtain ⟨packets,_,calls,bound,_⟩ := admissible_placement_heights run (.refl _)
  rw [calls] at bound
  refine ⟨count,?_,?_⟩
  · rw [count]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 bound) 2).trans_lt (by decide)
  have walk : Multiset.Walk.IsWalk edge start last rows := generated.symm ▸ dispatchInputs_walk run
  intro msg
  have padding := WitnessGeneration.guardedRows_balanceOf rows dispatchCursors msg (by
    simp only [dispatchCursors,balanceOf_cons]
    simp [Channel.pulledIfValue,Channel.pushedIfValue,Interaction.signedMult,balanceOf]
    exact ite_self 0)
  have joined := Multiset.Walk.transition_logUp ch edge walk msg
  change balanceOf ([ch.pushedValue start] ++ [ch.pulledValue last] ++ rows.flatMap (fun r => dispatchCursors (r,1))) msg = 0 at joined
  rw [ledger,balanceOf_append,balanceOf_append,padding,add_right_comm]
  simpa only [balanceOf_append,add_assoc] using joined

end SP1Clean.WriteEffects
