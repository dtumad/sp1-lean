module

import ToClean.Gadgets.Equality
public import SP1Clean.Proofs.Chips.AddChip.Formal

/-! # ADD routing and row projections

The circuit passes the CPU state and adapter through unchanged. Its routing assertion
pins the zero-register indicator. The shared R-type grounding proof supplies the full
Memory ledger, including both source register pulls.
-/

public section

open Clean

namespace SP1Clean.Soundness

open Air.Flat Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-- Project Add's routing assertion while the circuit input remains opaque.  Keeping this type
symbolic prevents component-level callers from normalizing the entire concrete row during defeq. -/
private theorem addInputOpA0_eq_zero_of_mainConstraints
    (input : Var AddChip.Inputs (ZMod p)) (offset : ℕ) (env : Environment (ZMod p))
    (constraints : Operations.ConstraintsHold env ((AddChip.main input).operations offset)) :
    Expression.eval env input.adapter.op_a_0 = 0 := by
  have flagConstraint : Expression.eval env (input.adapter.op_a_0 - 0) = 0 := by
    apply constraints.1
    simp only [AddChip.main, circuit_norm]
    right; right; right; right; left
    simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
      Operations.constraints_toFlat, Gadgets.Equality.circuit] using
      Gadgets.Equality.sub_mem_constraints input.adapter.op_a_0 0 _
  rw [eval_sub] at flagConstraint
  simpa only [Expression.eval] using sub_eq_zero.mp flagConstraint

/-- The native Add circuit passes its independent R-type adapter input through to the output row. -/
theorem AddChip.inputOutputAdapter (env : Environment (ZMod p)) :
    ((AddChip.component (p := p)).rowInput env).adapter =
      ((AddChip.component (p := p)).rowOutput env).adapter := by
  have inputEq : (Eval.eval env (varFromOffset AddChip.Inputs 0) : AddChip.Inputs (ZMod p)) =
      ((AddChip.component (p := p)).rowInput env) :=
    eval_varFromOffset_valueFromOffset AddChip.Inputs 0 env
  have outputEq : Eval.eval env
      ((AddChip.circuit (p := p)).output (varFromOffset AddChip.Inputs 0)
        (size AddChip.Inputs)) =
      ((AddChip.component (p := p)).rowOutput env) := rfl
  rw [← inputEq, ← outputEq]
  simp only [AddChip.circuit, circuit_norm]

/-- Add's physical assertion system pins the canonical zero-register indicator to the non-`x0`
routing branch.  This is read from the complete flattened constraint list, independently of the
chip's semantic `Spec` and of any Memory-channel guarantee. -/
theorem AddChip.outputOpA0_eq_zero_of_constraints (env : Environment (ZMod p))
    (constraints : (AddChip.component (p := p)).operations.ConstraintsHold env) :
    ((AddChip.component (p := p)).rowOutput env).adapter.op_a_0 = 0 := by
  rw [← AddChip.inputOutputAdapter env]
  let input : Var AddChip.Inputs (ZMod p) := varFromOffset AddChip.Inputs 0
  let offset := size AddChip.Inputs
  have rowConstraints : Operations.ConstraintsHold env ((AddChip.main input).operations offset) :=
    (Component.constraintsHold_iff env).mp constraints
  have flagConstraint : Expression.eval env input.adapter.op_a_0 = 0 :=
    addInputOpA0_eq_zero_of_mainConstraints input offset env rowConstraints
  have inputEq : Eval.eval env input =
      (AddChip.component (p := p)).rowInput env :=
    eval_varFromOffset_valueFromOffset AddChip.Inputs 0 env
  rw [← inputEq, AddChip.eval_inputs, Readers.RTypeReader.eval_opA0]
  exact flagConstraint

end SP1Clean.Soundness
