module

public import SP1Clean.Proofs.Chips.UTypeChip.Formal
public import SP1Clean.Alignment.Chips.UTypeChip.Bridge
public import Clean.Air.FlatComponent
import ToClean.Gadgets.Equality
import ToClean.Circuit.SubcircuitProjection

/-! # The UType opcode on a physical row

The selector gate restricts the instruction to LUI or AUIPC.
-/

public section

open Clean

namespace SP1Clean.UTypeChip

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

open Air.Flat Circuit

/-- The `is_auipc` boolean gate is among the physical U-type circuit's deep constraints. -/
private theorem isAuipcGate_mem_constraints (input : Var Inputs (ZMod p)) (offset : ℕ) :
    input.is_auipc * (input.is_auipc - 1) - 0 ∈
      ((UTypeChip.main input).operations offset).constraints := by
  simp only [UTypeChip.main, circuit_norm]
  right; right; right; right; right; right; right; left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints (input.is_auipc * (input.is_auipc - 1)) (0 : Expression (ZMod p)) _

omit [Fact (2 ^ 17 < p)] in
/-- Evaluation of U-type's committed `is_auipc` selector, exposed without decomposing the row. -/
private theorem eval_isAuipc (env : Environment (ZMod p))
    (input : Inputs (Expression (ZMod p))) :
    (Eval.eval env input).is_auipc = Expression.eval env input.is_auipc := by
  simpa only [CircuitType.eval_expr] using
    congrArg (fun value : Inputs (ZMod p) => value.is_auipc) (UTypeChip.eval_inputs env input)

/-- The physical U-type constraints force the committed `is_auipc` selector binary. -/
theorem isAuipcBinary_of_mainConstraints (input : Var Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p))
    (constraints : ((UTypeChip.main input).operations offset).ConstraintsHold env) :
    Expression.eval env input.is_auipc = 0 ∨ Expression.eval env input.is_auipc = 1 := by
  have gate : Expression.eval env (input.is_auipc * (input.is_auipc - 1) - 0) = 0 :=
    constraints.1 _ (isAuipcGate_mem_constraints input offset)
  simp only [eval_sub, Expression.eval, sub_zero] at gate
  exact bool_of_mul_pred gate

/-- The completed U-type columns at one physical component row. -/
@[expose] noncomputable def physicalCols (env : Environment (ZMod p)) : Columns (ZMod p) :=
  (UTypeChip.component (p := p)).rowOutput env

/-- The completed U-type row view at one physical component row. -/
@[expose] noncomputable def physicalView (env : Environment (ZMod p)) : Trace.RowView (ZMod p) :=
  rowView ((UTypeChip.component (p := p)).rowInput env) (physicalCols env)

/-- A real physical U-type row's Program-bus opcode is never the `ECALL` discriminant `50`
(the committed-fragment re-base's per-chip strengthening fact). -/
theorem physicalViewOpcode_ne_ecall (env : Environment (ZMod p))
    (constraints :
      (UTypeChip.component (p := p)).operations.ConstraintsHold env)
    (_real : (physicalView env).is_real = 1) :
    (physicalView env).opcode ≠ (50 : ZMod p) := by
  let input : Var Inputs (ZMod p) := varFromOffset Inputs 0
  let offset := size Inputs
  have mainConstraints : ((UTypeChip.main input).operations offset).ConstraintsHold env :=
    (Component.constraintsHold_iff env).mp constraints
  have binary := isAuipcBinary_of_mainConstraints input offset env mainConstraints
  have inputEq : Eval.eval env input =
      (UTypeChip.component (p := p)).rowInput env :=
    eval_varFromOffset_valueFromOffset Inputs 0 env
  have viewOpcode : (physicalView env).opcode =
      (Eval.eval env input).is_auipc * 48 + (1 - (Eval.eval env input).is_auipc) * 49 := by
    simpa only [physicalView, rowView] using
      congrArg (fun value : Inputs (ZMod p) =>
        value.is_auipc * 48 + (1 - value.is_auipc) * 49) inputEq.symm
  rw [viewOpcode, eval_isAuipc env input]
  rcases binary with h0 | h1
  · rw [h0]
    simpa using Soundness.ProgramAccess.opcode_ne_ecall_of_lt (p := p) 49 (by decide)
  · rw [h1]
    simpa using Soundness.ProgramAccess.opcode_ne_ecall_of_lt (p := p) 48 (by decide)

end SP1Clean.UTypeChip
