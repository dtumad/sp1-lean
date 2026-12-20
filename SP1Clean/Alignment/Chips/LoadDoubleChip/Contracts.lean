module

import ToClean.Gadgets.Equality
public import SP1Clean.Alignment.Chips.LoadDoubleChip.Bridge
import SP1Clean.Soundness.TypedMemory

/-! # LoadDouble — physical routing contract -/

public section

open Clean

namespace SP1Clean.Soundness

open Air.Flat Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

-- Runs at the plain default: the former 1000000 ceiling was ~25x over; measured floor <= 40000.
/-- Project LoadDouble's literal `op_a_0 === 0` assertion from the folded native `main`. -/
theorem LoadDoubleChip.eval_inputOpA0_eq_zero_of_mainConstraints
    (input : Var LoadDoubleChip.Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p))
    (constraints : Operations.ConstraintsHold env
      ((LoadDoubleChip.main input).operations offset)) :
    Expression.eval env input.adapter.op_a_0 = 0 := by
  have routeConstraint : Expression.eval env (input.adapter.op_a_0 - 0) = 0 := by
    apply constraints.1
    simp only [LoadDoubleChip.main, circuit_norm]
    right; right; right; right; right; left
    simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
      Operations.constraints_toFlat, Gadgets.Equality.circuit] using
      Gadgets.Equality.sub_mem_constraints input.adapter.op_a_0 0 _
  rw [eval_sub] at routeConstraint
  simpa only [Expression.eval] using sub_eq_zero.mp routeConstraint

end SP1Clean.Soundness
