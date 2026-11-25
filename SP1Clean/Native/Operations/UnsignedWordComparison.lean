import SP1Clean.Circuits.Gadgets.LtUnsigned

/-! # Unsigned word comparison with generated SP1 comparison columns

The circuit takes two canonical words and returns their strict unsigned comparison bit.
Its internal witness is the same limb scan used by the released instruction gadget.
-/

namespace SP1Clean.LtOperationUnsigned

open Circuit Witgen
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The eight unsigned-comparison cells, using the existing field-sorted limb scan. -/
def comparisonFE (left right : Word (FExpr (ZMod p))) :
    Circuits.Types.LtOperationUnsigned (FExpr (ZMod p)) :=
  ⟨⟨LtOperationUnsigned.compareBitF left right⟩,
    Vector.ofFn (LtOperationUnsigned.flagsF left right),
    LtOperationUnsigned.notEqInvF left right,
    Vector.ofFn (LtOperationUnsigned.comparisonLimbsF left right)⟩

omit [Fact (2 ^ 17 < p)] in
/-- Comparison witnesses evaluate to the native population function. -/
theorem comparisonFE_eval (ctx : Ctx (ZMod p)) (left right : Word (FExpr (ZMod p)))
    (a b : Word (ZMod p))
    (ha : ∀ (i : ℕ) (_ : i < 4), left[i].eval ctx = a[i])
    (hb : ∀ (i : ℕ) (_ : i < 4), right[i].eval ctx = b[i]) :
    Witgen.eval ctx (comparisonFE left right) = LtOperationUnsigned.populate a b := by
  have scan := LtOperationUnsigned.scanF_eval ctx left right a b ha hb
  rw [Witgen.StructEval.eval_eq_eval]
  simp only [comparisonFE, circuit_norm, ProvableStruct.toComponents,
    ProvableStruct.fromComponents, Witgen.eval_fields', Vector.map_ofFn]
  unfold LtOperationUnsigned.populate
  congr 1
  · exact congrArg Circuits.Types.U16CompareOperation.mk scan.2.2.2
  · ext i hi
    simpa only [Vector.getElem_ofFn, Function.comp_apply] using scan.2.1 ⟨i, hi⟩
  · exact scan.2.2.1
  · ext i hi
    simpa only [Vector.getElem_ofFn, Function.comp_apply] using scan.1 ⟨i, hi⟩

omit [Fact (2 ^ 17 < p)] in
/-- Comparison population depends only on the evaluated input limbs, without range premises. -/
@[computable_witnesses_law] theorem comparisonFE_congr (env env' : ProverEnvironment (ZMod p))
    (left right : Word (FExpr (ZMod p)))
    (hl : ∀ (i : ℕ) (_ : i < 4), left[i].eval {env} = left[i].eval {env := env'})
    (hr : ∀ (i : ℕ) (_ : i < 4), right[i].eval {env} = right[i].eval {env := env'}) :
    Witgen.eval {env} (comparisonFE left right) =
      Witgen.eval {env := env'} (comparisonFE left right) := by
  trans LtOperationUnsigned.populate (left.map (FExpr.eval {env})) (right.map (FExpr.eval {env}))
  · exact comparisonFE_eval _ _ _ _ _ (by intros; simp only [Vector.getElem_map])
      (by intros; simp only [Vector.getElem_map])
  · symm
    exact comparisonFE_eval _ _ _ _ _
      (by intro i hi; simpa only [Vector.getElem_map] using (hl i hi).symm)
      (by intro i hi; simpa only [Vector.getElem_map] using (hr i hi).symm)

/-- Compare the two operands with the SP1 gadget, synthesizing its auxiliary columns. -/
def compareMain (input : Var (ProvablePair Word Word) (ZMod p)) : Circuit (ZMod p) (Expression (ZMod p)) := do
  let cols ← witness (var := Var Circuits.Types.LtOperationUnsigned)
    (comparisonFE (input.1.map FExpr.expr) (input.2.map FExpr.expr))
  assertion circuit ⟨input.1,input.2,cols,1⟩
  return cols.u16_compare_operation.bit

instance compareElaborated : ElaboratedCircuit (ZMod p) (ProvablePair Word Word) field compareMain := by
  elaborate_circuit

/-- Both equality and strict inequalities are decided from the full 64-bit values. -/
def compareCircuit : FormalCircuit (ZMod p) (ProvablePair Word Word) field where
  main := compareMain
  elaborated := compareElaborated
  Assumptions input := Word.isU64 input.1 ∧ Word.isU64 input.2
  Spec input bit := bit = if Word.toNat input.1 < Word.toNat input.2 then 1 else 0
  soundness := by
    circuit_proof_start [compareMain]
    subst input
    exact (result_semantic (h_holds ⟨fun _ => h_assumptions, Or.inr rfl⟩) rfl).1
  completeness := by
    circuit_proof_start [compareMain]
    subst input
    have built := comparisonFE_eval {env := env} (input_var.1.map FExpr.expr) (input_var.2.map FExpr.expr)
      (Eval.eval env.toEnvironment input_var.1) (Eval.eval env.toEnvironment input_var.2)
      (by intros; simp only [Vector.getElem_map, FExpr.eval, ProvableType.getElem_eval_fields])
      (by intros; simp only [Vector.getElem_map, FExpr.eval, ProvableType.getElem_eval_fields])
    rw [h_env.trans built]
    exact ⟨⟨fun _ => h_assumptions, Or.inr rfl⟩,spec_populate h_assumptions.1 h_assumptions.2⟩

@[circuit_norm, explicit_circuit_norm] theorem compareCircuit_requirements :
    (compareCircuit (p := p)).channelsWithRequirements = [] := rfl

@[circuit_norm, explicit_circuit_norm] theorem compareCircuit_guarantees :
    (compareCircuit (p := p)).channelsWithGuarantees = [SP1Clean.Channels.byteChannel.toRaw] := rfl

end SP1Clean.LtOperationUnsigned
