import SP1Clean.Proofs.Completeness.WriteCursorWalk
import SP1Clean.Proofs.Completeness.WriteStreamTerminal
import SP1Clean.Proofs.Completeness.WriteEffectAssembly
import SP1Clean.Proofs.Operations.WriteChronologyRows
import SP1Clean.Soundness.RankedGrounding

/-! # Exact physical funding of the chronological WRITE cursor

The verifier opens the cursor once. Each padded dispatcher contributes a pull and
a push, and the fixed closing row consumes the latest clock with the four final counters.
-/

namespace SP1Clean.WriteEffects
open Circuit Air.Flat Semantics Machine FormalModel.Shard TraceGen Soundness
private abbrev F := ZMod SP1Prime
variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}

private theorem close_pull (source target : ExecutionSnapshot) (events : List ExecutionEvent) (data : ProverData F) :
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
    (collected : Witness.native? image source events readers = some entries) (data : ProverData F) (fits) :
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
  let edge := fun r : Dispatch F => (r.previous,r.next r.flags)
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
  have sizes (rs : List (Dispatch F × F)) : (rs.flatMap dispatchCursors).length = 2 * rs.length := by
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
  have walk : Walk.IsWalk edge start last rows := generated.symm ▸ dispatchInputs_walk run
  have perm := RankedGrounding.endpointBalanced_of_isWalk edge walk
  have msgs : (start :: rows.map (fun r => (edge r).2)).Perm (last :: rows.map (fun r => (edge r).1)) := by
    simpa only [RankedGrounding.EndpointBalanced,Multiset.map_coe,Multiset.cons_coe,Multiset.coe_eq_coe] using perm
  have closed := (ch.transitionLedger_balanced_iff start last rows edge).mpr msgs
  have binary : ∀ i ∈ ch.transitionLedger start last rows edge, IsBool i.mult := by
    intro i used
    have actual := (ch.transitionLedger_perm start last rows edge).mem_iff.mp used
    rcases List.mem_append.mp actual with pos | neg
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp pos
      exact Or.inr rfl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp neg
      exact Or.inr rfl
  intro msg
  have padding := WitnessGeneration.guardedRows_balanceOf rows dispatchCursors msg (by
    simp only [dispatchCursors,balanceOf_cons]
    simp [Channel.pulledIfValue,Channel.pushedIfValue,Interaction.signedMult,balanceOf]
    exact ite_self 0)
  have joined := closed.logUp_of_isBool binary msg
  change balanceOf ([ch.pushedValue start] ++ [ch.pulledValue last] ++ rows.flatMap (fun r => dispatchCursors (r,1))) msg = 0 at joined
  rw [ledger,balanceOf_append,balanceOf_append,padding,add_right_comm]
  simpa only [balanceOf_append,add_assoc] using joined

end SP1Clean.WriteEffects
