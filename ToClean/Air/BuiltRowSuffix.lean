module

public import ToClean.Air.TableBuild

/-! # Completeness on rows with additional witness columns

A bundled circuit's honest witnesses read only its input and earlier local cells. Placing
more cells after the complete generated row therefore retains its local witness equations.
The circuit's ordinary completeness theorem then gives constraints and guarantees directly
in the wider physical environment.
-/

@[expose] public section

open Clean

namespace Clean.ProverEnvironment
variable {F : Type} [FiniteField F]

/-- An environment agreeing through the entire witness region retains all honest local
assignments, by the circuit's existing computability proof. -/
theorem usesLocalWitnesses_of_agrees {offset : ℕ} {ops : Operations F} (env env' : ProverEnvironment F)
    (agree : env.AgreesBelow (offset + ops.localLength) env')
    (computable : ops.forAllFlat offset { witness n _ c := env.AgreesBelow n env' → c.eval env = c.eval env' })
    (honest : env.UsesLocalWitnesses offset ops) : env'.UsesLocalWitnesses offset ops := by
  rw [usesLocalWitnesses_iff_flat] at honest ⊢
  have computes : FlatOperation.forAll offset
      { witness n _ c := env.AgreesBelow n env' → c.eval env = c.eval env' } ops.toFlat := by
    rw [Operations.forAll_toFlat_iff]
    exact computable
  rw [← FlatOperation.localLength_toFlat] at agree
  generalize ops.toFlat = flat at agree computes honest ⊢
  clear computable ops
  induction flat using FlatOperation.induct generalizing offset with
  | empty => trivial
  | witness m c ops ih =>
    have atCell : env.AgreesBelow offset env' := agree.of_le (by simp only [FlatOperation.localLength]; omega)
    have later : env.AgreesBelow ((offset+m) + FlatOperation.localLength ops) env' := by
      simpa only [FlatOperation.localLength,Nat.add_assoc] using agree
    refine ⟨?_,ih later computes.2 honest.2⟩
    intro i
    calc
      env'.get (offset+i.val) = env.get (offset+i.val) :=
        (agree.get_eq (by have := i.isLt; simp only [FlatOperation.localLength]; omega)).symm
      _ = (c.eval env)[i.val] := honest.1 i
      _ = _ := congrArg (fun v => v[i.val]) (computes.1 atCell)
  | assert _ _ ih | lookup _ _ ih | interact _ _ ih =>
    exact ⟨trivial,ih agree computes.2 honest.2⟩

end Clean.ProverEnvironment

namespace Clean.Air.Flat.Component
open Circuit
variable {F : Type} [FiniteField F]

/-- A generated original row keeps its constraints and guarantees after one independent
field is appended. The full prover data and hint stay fixed throughout. -/
theorem buildRow_push_valid (c : Component F) (input : c.Input F) (data : ProverData F)
    (hint : ProverHint F) (suffix : F) (valid : c.circuit.ProverAssumptions input data hint) :
    let e := Environment.fromArray ((c.buildRow input data hint).push suffix) data
    c.operations.ConstraintsHold e ∧ c.operations.FullGuarantees e := by
  intro e
  let old := c.buildRow input data hint
  let env := ProverEnvironment.fromArray old data hint
  let env' := ProverEnvironment.fromArray (old.push suffix) data hint
  let iv : Var c.Input F := varFromOffset c.Input 0
  have comp (a b : ProverEnvironment F) :
      (c.circuit.main iv).ComputableWitnesses (size c.Input) a b :=
    FormalCircuitBase.computableWitnesses'_onlyAccessedBelow (circuit := c.circuit.base)
      (ProvableType.onlyAccessedBelow_varFromOffset_zero c.Input a b)
  have uses := Circuit.witgen_usesLocalWitnesses (c.circuit.main iv) data hint (toElements input).toArray
    (by simpa using comp)
  have honest : env.UsesLocalWitnesses (size c.Input) (c.rowOperations) := by
    simpa only [env,old,buildRow,iv,Component.rowOperations,Vector.size_toArray] using uses
  have span : size c.Input + c.rowOperations.localLength = old.size := by
    rw [show old.size = _ from c.size_buildRow input data hint]
    rw [Component.width,GeneralFormalCircuit.size_eq]
    exact congrArg (size c.Input + ·) (c.circuit.elaborated.localLength_eq iv (size c.Input))
  have agree : env.AgreesBelow (size c.Input + c.rowOperations.localLength) env' := by
    refine ⟨?_,rfl,rfl⟩
    intro i within
    rw [span] at within
    simp [env,env',ProverEnvironment.fromArray,Array.getElem?_push,ne_of_lt within]
  have uses' := env.usesLocalWitnesses_of_agrees env' agree (comp env env') honest
  have input' : Eval.eval env' iv = input := by
    rw [show iv = varFromOffset c.Input 0 from rfl,ProvableType.Clean.eval_varFromOffset_prover]
    trans c.rowInput env
    · apply ProvableType.valueFromOffset_congr
      intro i bound
      exact (agree.get_eq (by omega)).symm
    · exact c.rowInput_buildRow input data data hint
  have checks := c.circuit.constraintsHold_of_usesLocalWitnesses (size c.Input) env' iv uses' (by rw [input']; exact valid)
  exact ⟨(c.constraintsHold_iff _).mpr checks.1,(c.guarantees_iff _).mpr checks.2⟩

end Clean.Air.Flat.Component
