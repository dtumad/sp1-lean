module

import ToClean.Air.WalkLedger
public import SP1Clean.Proofs.Completeness.WriteCollectedGroups
public import SP1Clean.Proofs.Completeness.WriteEffectAssembly
import SP1Clean.Proofs.Operations.WritePlacementEdges
import ToClean.Air.GuardedLedger

/-! # Funding all WRITE byte placements from the mixed execution

Each dispatcher opens and closes a position interval. Each grouped word advances it
by its occupied guest bytes. Empty windows and disabled physical rows still contribute
their two sites to the capacity calculation.
-/

public section

open Clean hiding Table

namespace SP1Clean.WriteEffects
open Circuit Air.Flat Semantics Machine FormalModel.Shard TraceGen Soundness Witness
private abbrev edge (g : Group SP1Field) := (g.previous,g.next)

private theorem disjointSums {A : Type*} (xs : List A) (left right : A → List (Interaction SP1Field))
    (paid : ∀ x ∈ xs, LogUpBalanced (left x ++ right x)) : LogUpBalanced (xs.flatMap left ++ xs.flatMap right) := by
  induction xs with
  | nil => intro msg; rfl
  | cons x rest ih =>
    intro msg
    have head := paid x List.mem_cons_self msg
    have tail := ih (fun y m => paid y (List.mem_cons_of_mem _ m)) msg
    simp only [List.flatMap_cons,balanceOf_append] at head tail ⊢
    linear_combination head + tail

private theorem placement_sum {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {readers : WriteAllocation.Readers}
    {entries : List Entry} (collected : native? image source events readers = some entries) :
    let full := WriteStreams.fromEndpoints source.host target.host
    LogUpBalanced (((inputs entries).dispatches.flatMap (fun d => dispatchPositions (d,1))) ++
      (entries.flatMap (Entry.placementGroups full)).flatMap (fun g => groupPositions (g,1))) := by
  intro full
  change LogUpBalanced ((entries.map Entry.dispatch).flatMap _ ++ _)
  rw [List.flatMap_map,List.flatMap_assoc]
  apply disjointSums
  intro e used
  let gs := e.placementGroups full
  have bit (g : Group SP1Field) (member : g ∈ gs) : IsBool g.plan.nonempty := by
    rcases List.mem_append.mp member with priv | pub
    · exact (native_direct_groups_valid run readers collected g (List.mem_flatMap.mpr ⟨e,used,priv⟩)).1.2.2.2.1
    · exact (native_public_groups run readers collected g (List.mem_flatMap.mpr ⟨e,used,pub⟩)).1.1.2.2.2.1
  have walk := native_entry_placement_walk run collected used
  have closed := Multiset.Walk.gatedTransition_logUp positionChannel edge (start := e.dispatch.start e.dispatch.flags)
    (finish := e.dispatch.finish e.dispatch.flags) (rows := gs) (fun g => g.plan.nonempty) bit (by
      apply Eq.mp _ walk
      apply congrArg (Multiset.Walk.IsWalk edge (e.dispatch.start e.dispatch.flags) (e.dispatch.finish e.dispatch.flags))
      apply List.filter_congr
      intro g _
      exact decide_eq_decide.mpr Iff.rfl)
  simpa only [Channel.gatedTransitionLedger,dispatchPositions,groupPositions,one_mul,Channel.pushedValue,Channel.pulledValue,
    Channel.pulledIfValue,Channel.pushedIfValue,edge,Function.comp_def,gs] using closed

/-- Exact physical match and count for the installed dispatch and grouped word tables. -/
theorem compiled_positions {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {readers : WriteAllocation.Readers}
    {entries : List Entry} (collected : native? image source events readers = some entries) (data : ProverData SP1Field) (dh gh) :
    let full := WriteStreams.fromEndpoints source.host target.host
    let ds := (inputs entries).dispatches
    let gs := entries.flatMap (Entry.placementGroups full)
    let ledger := (dispatchTable ds data dh).interactionsWith positionChannel.toRaw ++ (groupTable gs data gh).interactionsWith positionChannel.toRaw
    ledger.length = 2 * (WitnessGeneration.demandHeight ds.length + WitnessGeneration.demandHeight gs.length) ∧
      ledger.length < SP1Prime ∧ LogUpBalanced ledger := by
  intro full ds gs ledger
  have dispatch : (dispatchTable ds data dh).interactionsWith positionChannel.toRaw =
      (WitnessGeneration.guardedRows ds).flatMap dispatchPositions :=
    Table.ofInputs_ledger dispatchComponent (WitnessGeneration.guardedRows ds) data
      ((WitnessGeneration.guardedRows_length ds).trans_le dh) (fun _ => trivial) positionChannel.toRaw dispatchPositions dispatch_positions_at
  have group : (groupTable gs data gh).interactionsWith positionChannel.toRaw =
      (WitnessGeneration.guardedRows gs).flatMap groupPositions :=
    Table.ofInputs_ledger groupComponent (WitnessGeneration.guardedRows gs) data
      ((WitnessGeneration.guardedRows_length gs).trans_le gh) (fun _ => trivial) positionChannel.toRaw groupPositions group_positions_at
  have physical : ledger = (WitnessGeneration.guardedRows ds).flatMap dispatchPositions ++
      (WitnessGeneration.guardedRows gs).flatMap groupPositions := congrArg₂ List.append dispatch group
  rw [physical]
  have dc : ((WitnessGeneration.guardedRows ds).flatMap dispatchPositions).length =
      2 * WitnessGeneration.demandHeight ds.length := by
    simp [List.length_flatMap,dispatchPositions,List.map_const',WitnessGeneration.guardedRows_length,Nat.mul_comm]
  have gc : ((WitnessGeneration.guardedRows gs).flatMap groupPositions).length =
      2 * WitnessGeneration.demandHeight gs.length := by
    simp [List.length_flatMap,groupPositions,List.map_const',WitnessGeneration.guardedRows_length,Nat.mul_comm]
  have size : ((WitnessGeneration.guardedRows ds).flatMap dispatchPositions ++ (WitnessGeneration.guardedRows gs).flatMap groupPositions).length =
      2 * (WitnessGeneration.demandHeight ds.length + WitnessGeneration.demandHeight gs.length) := by
    rw [List.length_append,dc,gc,Nat.mul_add]
  refine ⟨size,?_,?_⟩
  · obtain ⟨actual,built,_,observed,_,dispatchCount,_⟩ := native_inputs run readers
    cases Option.some.inj (collected.symm.trans built)
    obtain ⟨pk,got,count,calls,words⟩ := admissible_placement_heights run (.refl _)
    cases Option.some.inj (observed.symm.trans got)
    rw [size,show gs.length = _ from placementGroups_length full entries,show ds.length = _ from dispatchCount,← count]
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add calls words)).trans_lt (by decide)
  · intro msg
    have first := WitnessGeneration.guardedRows_balanceOf ds dispatchPositions msg (by
      simp only [dispatchPositions,balanceOf_cons]; simp [Channel.pushedIfValue,Channel.pulledIfValue,Interaction.signedMult,balanceOf]; exact ite_self 0)
    have second := WitnessGeneration.guardedRows_balanceOf gs groupPositions msg (by
      simp only [groupPositions,balanceOf_cons]; simp [Channel.pushedIfValue,Channel.pulledIfValue,Interaction.signedMult,balanceOf])
    rw [balanceOf_append,first,second,← balanceOf_append]
    exact placement_sum run collected msg

end SP1Clean.WriteEffects
