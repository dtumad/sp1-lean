module

public import SP1Clean.Math.SP1Field
public import SP1Clean.Proofs.Completeness.WriteAllocationWordTables
public import ToClean.Circuit.EmittedInteraction
import SP1Clean.Native.Operations.AddressOperation

/-! # Signed block traffic of the grouped placement and allocation-word tables

Both placement pulls and the two independently gated allocation-word sites are present on every
physical row. The direct push uses the checked auxiliary cell for its multiplicity.
-/

public section

open Clean hiding Table

namespace SP1Clean.WriteEffects
open Circuit Air.Flat
open scoped Classical

/-- Two pull sites per grouped placement, including ignored streams and demand padding. -/
@[expose] def groupBlocks (r : Group SP1Field × SP1Field) : List (Interaction SP1Field) :=
  [blockChannel.pulledIfValue (r.2*r.1.leftGate) (r.1.block false),
   blockChannel.pulledIfValue (r.2*r.1.rightGate) (r.1.block true)]

private theorem group_values (r : Var Group SP1Field) (n : Nat) (env : Environment SP1Field) :
    ((groupMain r).operations n).interactionValuesWith blockChannel.toRaw env =
      [blockChannel.pulledIfValue (ProvableStruct.Clean.eval env r).leftGate ((ProvableStruct.Clean.eval env r).block false),
       blockChannel.pulledIfValue (ProvableStruct.Clean.eval env r).rightGate ((ProvableStruct.Clean.eval env r).block true)] := by
  have raw : ((groupMain r).operations n).interactionsWith blockChannel.toRaw =
      [(blockChannel.pulledIf r.leftGate (r.block false)).toRaw,(blockChannel.pulledIf r.rightGate (r.block true)).toRaw] := by
    rw [Operations.interactionsWith,group_ledger]
    simp [octetsChannel,sliceChannel,positionChannel,blockChannel,circuit_norm]
  rw [Operations.interactionValuesWith,raw]
  simp only [List.map_cons,List.map_nil,Channel.eval_pulledIf]
  rcases r with ⟨_,⟨_,_,_,_,_⟩,⟨_,_,_,_,_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩
  simp only [Group.leftGate,Group.rightGate,Group.block,circuit_norm]

/-- The complete two-site block ledger on any physical grouped placement, including padding. -/
theorem groupInput_blocks (env : Environment SP1Field) :
    (groupComponent (p := SP1Prime)).operations.interactionValuesWith blockChannel.toRaw env =
      groupBlocks (groupComponent.rowInput env) := by
  let I := ProvablePair Group field
  let input := varFromOffset I (F := SP1Field) 0
  rw [Operations.interactionValuesWith,Component.interactionsWith_eq]
  change ((Guarded.main groupCircuit groupGuardSupported input).operations (size I)).interactionValuesWith _ env =
    groupBlocks (valueFromOffset I 0 env)
  rw [Guarded.main_interactionValuesWith]
  change (((groupMain input.1).operations (size I)).interactionValuesWith _ env).map _ = _
  rw [group_values]
  have proj (i : Var (ProvablePair Group field) SP1Field) : ProvableStruct.Clean.eval env i.1 = (eval env i).1 := by simp only [circuit_norm]
  simp only [List.map_cons,List.map_nil,Channel.pulledIfValue,Guarded.eval_activity,proj,input,eval_varFromOffset_valueFromOffset,groupBlocks]

/-- The grouped placement table filled at Clean's demand-mode height. -/
@[expose] def groupTable (rows : List (Group SP1Field)) (data : ProverData SP1Field) (fit : WitnessGeneration.demandHeight rows.length ≤ UInt64.size) : Table SP1Field :=
  Table.ofInputs groupComponent (WitnessGeneration.guardedRows rows) data
    ((WitnessGeneration.guardedRows_length rows).trans_le fit) (fun _ => trivial)

/-- Physical grouped placements satisfy all constraints and guarantees for their generated windows. -/
theorem groupTable_valid (rows : List (Group SP1Field)) (honest : ∀ r ∈ rows, r.Valid ∧ r.HonestCoordinates)
    (data : ProverData SP1Field) (fit) : (groupTable rows data fit).Constraints ∧ (groupTable rows data fit).Guarantees := by
  apply Table.ofInputs_valid
  exact WitnessGeneration.guardedRows_all (fun r : Group SP1Field => r.Valid ∧ r.HonestCoordinates) honest

/-- Full signed block ledger, preserving left and right occurrences even at zero activity. -/
theorem groupTable_blocks (rows : List (Group SP1Field)) (data : ProverData SP1Field) (fit) :
    (groupTable rows data fit).interactionsWith blockChannel.toRaw = (WitnessGeneration.guardedRows rows).flatMap groupBlocks :=
  Table.ofInputs_ledger groupComponent (WitnessGeneration.guardedRows rows) data
    ((WitnessGeneration.guardedRows_length rows).trans_le fit) (fun _ => trivial) blockChannel.toRaw groupBlocks groupInput_blocks

end SP1Clean.WriteEffects

namespace SP1Clean.WriteAllocation.Words
open Circuit Air.Flat WriteEffects
open scoped Classical

/-- Both the returned-block pull and direct-block supply use the shared word bytes. -/
@[expose] def blockTraffic (r : Row SP1Field × SP1Field) : List (Interaction SP1Field) :=
  [blockChannel.pulledIfValue (r.2*r.1.hookGate) r.1.returned,
   blockChannel.pushedIfValue (r.2*(r.1.directGate*r.1.blockReads)) r.1.direct]

private theorem word_block_values (r : Var Row SP1Field) (n : Nat) (env : Environment SP1Field) :
    ((wordMain r).operations n).interactionValuesWith blockChannel.toRaw env =
      [blockChannel.pulledIfValue (ProvableStruct.Clean.eval env r).hookGate (ProvableStruct.Clean.eval env r).returned,
       blockChannel.pushedIfValue (env (var ⟨n⟩)) (ProvableStruct.Clean.eval env r).direct] := by
  have raw : ((wordMain r).operations n).interactionsWith blockChannel.toRaw =
      [(blockChannel.pulledIf r.hookGate r.returned).toRaw,(blockChannel.emitted (var ⟨n⟩) r.direct).toRaw] := by
    rw [Operations.interactionsWith,word_ledger]
    simp [cursorChannel,blockChannel,HostHintQueue.wordChannel,circuit_norm]
  rw [Operations.interactionValuesWith,raw]
  simp only [List.map_cons,List.map_nil,Channel.eval_pulledIf,Channel.eval_emitted]
  have z : Eval.eval env (0 : fields 3 (Expression SP1Field)) = (0 : fields 3 SP1Field) := by
    rw [← Address.zero_limbs, ← Address.zero_limbs]
    simp only [circuit_norm]
  rcases r with ⟨⟨⟨_,_,_,_,_⟩,_,_⟩,_,_,_,⟨_,_⟩,_,_⟩
  simp only [z,Row.hookGate,Row.returned,Row.direct,Payload.used,circuit_norm]

/-- The complete two-site block ledger on any constrained physical word environment. -/
theorem wordInput_blocks (env : Environment SP1Field) (valid : (wordComponent (p := SP1Prime)).operations.ConstraintsHold env)
    (binary : IsBool (wordComponent.rowInput env).2) :
    wordComponent.operations.interactionValuesWith blockChannel.toRaw env = blockTraffic (wordComponent.rowInput env) := by
  let I := ProvablePair Row field
  let input := varFromOffset I (F := SP1Field) 0
  have proj (i : Var (ProvablePair Row field) SP1Field) : ProvableStruct.Clean.eval env i.1 = (eval env i).1 := by simp only [circuit_norm]
  have flag : env input.2 = (wordComponent.rowInput env).2 := by
    simp only [input,Guarded.eval_activity,eval_varFromOffset_valueFromOffset,Component.rowInput]
    rfl
  have gate (x : Var Row SP1Field) : env (x.directGate*x.blockReads) =
      (ProvableStruct.Clean.eval env x).directGate*(ProvableStruct.Clean.eval env x).blockReads := by
    rcases x with ⟨⟨⟨_,_,_,_,_⟩,_,_⟩,_,_,_,⟨_,_⟩,_,_⟩
    simp only [Row.directGate,circuit_norm]
  have mult : env input.2 * env (var ⟨size I⟩) =
      env input.2 * ((ProvableStruct.Clean.eval env input.1).directGate*(ProvableStruct.Clean.eval env input.1).blockReads) := by
    rcases binary with off | on
    · simp [flag,off]
    · have raw := (wordComponent.constraintsHold_iff env).mp valid
      have active := Guarded.constraints_of_active wordCircuit wordSupported input (size I) env (flag.trans on) raw
      exact congrArg (env input.2 * ·) ((word_supply input.1 (size I) env active).trans (gate input.1))
  rw [Operations.interactionValuesWith,Component.interactionsWith_eq]
  change ((Guarded.main wordCircuit wordSupported input).operations (size I)).interactionValuesWith _ env =
    blockTraffic (valueFromOffset I 0 env)
  rw [Guarded.main_interactionValuesWith]
  change (((wordMain input.1).operations (size I)).interactionValuesWith _ env).map _ = _
  rw [word_block_values]
  simp only [Guarded.eval_activity,proj,input,eval_varFromOffset_valueFromOffset] at mult
  simp only [List.map_cons,List.map_nil,Channel.pulledIfValue,Channel.pushedIfValue,mult,
    Guarded.eval_activity,proj,input,eval_varFromOffset_valueFromOffset,blockTraffic]

/-- Both original block occurrences of every allocation word. The direct push weight is proved
from the generated auxiliary and the guarded constraints, including on inactive rows. -/
theorem wordTable_blocks (rows : List (Row SP1Field)) (honest : ∀ r ∈ rows, r.Valid) (data : ProverData SP1Field) (fit) :
    (wordTable rows data fit).interactionsWith blockChannel.toRaw = (WitnessGeneration.guardedRows rows).flatMap blockTraffic := by
  let inputs := WitnessGeneration.guardedRows (F := SP1Field) rows
  let c := wordComponent (p := SP1Prime)
  let actual := c.inputData inputs data
  have all := WitnessGeneration.guardedRows_all (F := SP1Field) Row.Valid honest
  unfold wordTable Table.ofInputs
  refine (Table.build_interactions c inputs actual (.empty _) _ _ _ blockChannel.toRaw).trans ?_
  apply List.flatMap_congr
  intro r member
  let env := Environment.fromArray (c.buildRow r actual (.empty _)) actual
  have checked := (c.buildRow_constraintsHold r actual (.empty _) (all r member)).1
  have value := c.rowInput_buildRow r actual actual (.empty _)
  change c.rowInput env = r at value
  have one := wordInput_blocks env checked (value ▸ (all r member).1)
  exact one.trans (congrArg blockTraffic value)

end SP1Clean.WriteAllocation.Words
