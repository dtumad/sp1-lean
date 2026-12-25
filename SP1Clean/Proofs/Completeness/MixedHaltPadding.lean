module

public import SP1Clean.Math.SP1Field
public import SP1Clean.Native.Chips.HaltPaddingChip
public import SP1Clean.FormalModel.Contracts.ShardHeader
public import SP1Clean.Semantics.Host.HostReplay
public import SP1Clean.Soundness.SystemDecode
public import ToClean.Air.GuardedDemandTable

/-! # Physical legacy Exit padding for arbitrary mixed local segments

The original syscall table owns a real HALT. The legacy padding component supplies a zero
receipt exactly when the segment has no new terminal event, including a parked empty segment.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.MixedHaltPadding
open Circuit Air.Flat Semantics Machine Channels Soundness

/-- The original scheduler input for a checkpoint. A real terminal segment has no legacy row. -/
@[expose] def inputs (source target : ExecutionSnapshot) : List (HaltChip.Inputs SP1Field) :=
  match SP1StateBoundary.haltCode source target with
  | none => [HaltChip.paddingInputs]
  | some _ => []

/-- Compile the original HALT padding component from the complete endpoints. -/
@[expose] def table (source target : ExecutionSnapshot) (data : ProverData SP1Field) : Table SP1Field :=
  Table.ofInputs HaltPaddingChip.component (inputs source target) data (by unfold inputs; split <;> decide) (fun _ => trivial)

/-- The legacy physical table has its designated inactive row or zero rows, according to the
actual source-to-target exit transition. Every generated row is locally checked. -/
theorem checked (source target : ExecutionSnapshot) (data : ProverData SP1Field) :
    let t := table source target data
    t.Constraints ∧ t.Guarantees ∧ t.length = (if (SP1StateBoundary.haltCode source target).isNone then 1 else 0) := by
  intro t
  have valid : t.Constraints ∧ t.Guarantees := by
    apply Table.ofInputs_valid
    intro i inside
    change HaltChip.Spec i ∧ i.is_real = 0
    unfold inputs at inside
    split at inside
    · cases List.mem_singleton.mp inside
      exact ⟨HaltChip.spec_paddingInputs,rfl⟩
    · contradiction
  refine ⟨valid.1,valid.2,?_⟩
  trans (inputs source target).length
  · exact Table.ofInputs_length HaltPaddingChip.component (inputs source target) data _ _
  unfold inputs
  cases SP1StateBoundary.haltCode source target <;> rfl

/-- The original legacy decoder recovers the literal disabled input at any evaluation data. -/
theorem all_inputs (source target : ExecutionSnapshot) (data evaluation : ProverData SP1Field) :
    (table source target data).table.map (haltRow evaluation) = inputs source target :=
  Table.build_inputs HaltPaddingChip.component (inputs source target) _ (.empty _) (by unfold inputs; split <;> decide) (by trivial)
    (HaltPaddingChip.component.inputData_consistent _ data) evaluation

/-- Both physical Exit gates in row order, including the zero-weight gate. -/
@[expose] def exitOutput (r : HaltChip.Inputs SP1Field) : List (Interaction SP1Field) :=
  [exitChannel.pushedIfValue r.is_real (HaltChip.exitMessage r),exitChannel.pushedIfValue (1-r.is_real) ⟨0⟩]

private theorem emitted (env : Environment SP1Field) : HaltPaddingChip.component.operations.interactionValuesWith exitChannel.toRaw env =
    exitOutput (HaltPaddingChip.component.rowInput env) := by
  rw [Operations.interactionValuesWith,HaltPaddingChip.interactions,Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval env) (((HaltChip.main (varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs SP1Field)).operations (size HaltChip.Inputs)).interactionsWith exitChannel.toRaw) = _
  rw [HaltChip.interactionsWith_exit_eq]
  simp only [exitOutput,List.map_cons,List.map_nil,Channel.eval_pushedIf]
  change _ = [exitChannel.pushedIfValue (valueFromOffset HaltChip.Inputs 0 env).is_real (HaltChip.exitMessage (valueFromOffset HaltChip.Inputs 0 env)),exitChannel.pushedIfValue (1-(valueFromOffset HaltChip.Inputs 0 env).is_real) ⟨0⟩]
  rw [← eval_varFromOffset_valueFromOffset HaltChip.Inputs]
  simp only [HaltChip.exitMessage,HaltChip.exitMsg,HaltChip.exitPaddingMsg,circuit_norm]

/-- All actual physical Exit occurrences on the original table, including its disabled push.
A real HALT with code zero takes the empty branch just like any other real HALT. -/
theorem ledger (source target : ExecutionSnapshot) (data : ProverData SP1Field) :
    (table source target data).interactionsWith exitChannel.toRaw =
      if (SP1StateBoundary.haltCode source target).isNone then
        [exitChannel.pushedIfValue 0 ⟨0⟩,exitChannel.pushedIfValue 1 ⟨0⟩] else [] := by
  trans (inputs source target).flatMap exitOutput
  · exact Table.ofInputs_ledger HaltPaddingChip.component (inputs source target) data _ _ _ exitOutput emitted
  unfold inputs
  cases SP1StateBoundary.haltCode source target
  · simp [exitOutput,HaltChip.paddingInputs,HaltChip.exitMessage]
  · rfl

private def fetch (row : HaltChip.Inputs SP1Field) : List (Interaction SP1Field) :=
  [programChannel.pulledIfValue row.is_real (HaltChip.programMessage row)]

private theorem program_emitted (env : Environment SP1Field) :
    HaltPaddingChip.component.operations.interactionValuesWith programChannel.toRaw env =
      fetch (HaltPaddingChip.component.rowInput env) := by
  rw [Operations.interactionValuesWith,HaltPaddingChip.interactions,Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval env) (((HaltChip.main
    (varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs SP1Field)).operations (size HaltChip.Inputs)).interactionsWith programChannel.toRaw) = _
  rw [HaltChip.interactionsWith_program_eq]
  simp only [fetch,List.map_cons,List.map_nil,Channel.eval_pulledIf]
  change _ = [programChannel.pulledIfValue (valueFromOffset HaltChip.Inputs 0 env).is_real
    (HaltChip.programMessage (valueFromOffset HaltChip.Inputs 0 env))]
  rw [← eval_varFromOffset_valueFromOffset HaltChip.Inputs]
  simp only [HaltChip.programMessage,HaltChip.programMsg,circuit_norm]

/-- The checkpoint has one disabled physical Program pull. A genuine HALT has no legacy row. -/
theorem program_ledger (source target : ExecutionSnapshot) (data : ProverData SP1Field) :
    (table source target data).interactionsWith programChannel.toRaw =
      if (SP1StateBoundary.haltCode source target).isNone then
        [programChannel.pulledIfValue 0 (HaltChip.programMessage HaltChip.paddingInputs)] else [] := by
  trans (inputs source target).flatMap fetch
  · exact Table.ofInputs_ledger HaltPaddingChip.component (inputs source target) data _ _ _ fetch program_emitted
  unfold inputs
  cases SP1StateBoundary.haltCode source target <;> rfl

/-- On the full execution tape the physical padding and the genuine HALT complement one
another, producing precisely the public header's exit code. -/
theorem receipt {policy : HostPolicy} {program : Semantics.GuestProgram} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (path : ExecutionPath policy program source.realize events target.realize) :
    (inputs source target).map (fun _ => (0 : BitVec 32)) ++ events.filterMap (hostExitAfter none) =
      [(SP1StateBoundary.haltCode source target).getD 0] := by
  have actual : events.filterMap (hostExitAfter none) = (SP1StateBoundary.haltCode source target).toList := by
    rw [path.exit_receipts]
    unfold SP1StateBoundary.haltCode
    change (if source.host.exitCode = none then target.host.exitCode.toList else []) = _
    split <;> rfl
  rw [actual]
  unfold inputs
  cases SP1StateBoundary.haltCode source target <;> rfl

end SP1Clean.TraceGen.MixedHaltPadding
