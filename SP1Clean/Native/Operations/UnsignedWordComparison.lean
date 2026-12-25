module

public import SP1Clean.Circuits.Gadgets.LtUnsigned

/-! # Unsigned word comparison with generated SP1 comparison columns

The circuit takes two canonical words and returns their strict unsigned comparison bit.
Its internal witness is the same limb scan used by the released instruction gadget.
-/

public section

open Clean

namespace SP1Clean.LtOperationUnsigned

open Circuit Witgen
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The eight unsigned-comparison cells, using the existing field-sorted limb scan. -/
@[expose] def comparisonFE (left right : Word (FExpr (ZMod p))) :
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
    ProvableStruct.fromComponents, Clean.eval_fields', Vector.map_ofFn]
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
  trans LtOperationUnsigned.populate (left.map (FExprOver.eval {env})) (right.map (FExprOver.eval {env}))
  · exact comparisonFE_eval _ _ _ _ _ (by intros; simp only [Vector.getElem_map])
      (by intros; simp only [Vector.getElem_map])
  · symm
    exact comparisonFE_eval _ _ _ _ _
      (by intro i hi; simpa only [Vector.getElem_map] using (hl i hi).symm)
      (by intro i hi; simpa only [Vector.getElem_map] using (hr i hi).symm)

/-- Compare the two operands with the SP1 gadget, synthesizing its auxiliary columns. -/
@[expose] def compareMain (input : Var (ProvablePair Word Word) (ZMod p)) : Circuit (ZMod p) (Expression (ZMod p)) := do
  let cols ← witness (var := Var Circuits.Types.LtOperationUnsigned)
    (comparisonFE (input.1.map FExpr.expr) (input.2.map FExpr.expr))
  assertion circuit ⟨input.1,input.2,cols,1⟩
  return cols.u16_compare_operation.bit

instance compareElaborated : ElaboratedCircuit (ZMod p) (ProvablePair Word Word) field compareMain := by
  elaborate_circuit

/-- Both equality and strict inequalities are decided from the full 64-bit values. -/
@[expose] def compareCircuit : FormalCircuit (ZMod p) (ProvablePair Word Word) field where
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
      (by intros; simp only [Vector.getElem_map, FExprOver.eval, WitgenEnv.readVar_eq, ProvableType.Clean.getElem_eval_fields])
      (by intros; simp only [Vector.getElem_map, FExprOver.eval, WitgenEnv.readVar_eq, ProvableType.Clean.getElem_eval_fields])
    rw [h_env.trans built]
    exact ⟨⟨fun _ => h_assumptions, Or.inr rfl⟩,spec_populate h_assumptions.1 h_assumptions.2⟩

@[circuit_norm, explicit_circuit_norm] theorem compareCircuit_requirements :
    (compareCircuit (p := p)).channelsWithRequirements = [] := rfl

@[circuit_norm, explicit_circuit_norm] theorem compareCircuit_guarantees :
    (compareCircuit (p := p)).channelsWithGuarantees = [SP1Clean.Channels.byteChannel.toRaw] := rfl

/-- An order assertion over canonical words. Inclusive order checks the opposite strict bit. -/
@[expose] def orderMain (strict : Bool) (pair : Var (ProvablePair Word Word) (ZMod p)) : Circuit (ZMod p) Unit := do
  let bit ← compareCircuit (if strict then pair else (pair.2, pair.1))
  assertZero (bit - (if strict then 1 else 0))

instance orderElaborated (strict : Bool) :
    ElaboratedCircuit (ZMod p) (ProvablePair Word Word) unit (orderMain strict) := by
  unfold orderMain
  elaborate_circuit

/-- Check either strict or inclusive unsigned order with one comparison occurrence. -/
def orderCircuit (strict : Bool) : FormalAssertion (ZMod p) (ProvablePair Word Word) where
  main := orderMain strict
  elaborated := orderElaborated strict
  Assumptions pair := Word.isU64 pair.1 ∧ Word.isU64 pair.2
  Spec pair := if strict then Word.toNat pair.1 < Word.toNat pair.2 else Word.toNat pair.1 ≤ Word.toNat pair.2
  computableWitnesses := by cases strict <;> computable_witnesses [orderMain]
  soundness := by
    cases strict <;> circuit_proof_start [orderMain] <;> subst input
    · obtain ⟨bit,zero⟩ := h_holds
      have equal := bit h_assumptions.symm
      change _ = (if _ then (1 : ZMod p) else 0) at equal
      rw [sub_eq_zero.mp zero] at equal
      exact Nat.le_of_not_gt (fun below => zero_ne_one (equal.trans (ite_eq_left below)))
    · obtain ⟨bit,one⟩ := h_holds
      have equal := bit h_assumptions
      change _ = (if _ then (1 : ZMod p) else 0) at equal
      rw [sub_eq_zero.mp one] at equal
      by_contra outside
      exact one_ne_zero (equal.trans (ite_eq_right outside))
  completeness := by
    cases strict <;> circuit_proof_start [orderMain] <;> subst input
    · have equal := h_env h_assumptions.symm
      change _ = (if _ then (1 : ZMod p) else 0) at equal
      exact ⟨h_assumptions.symm, sub_eq_zero.mpr (equal.trans (ite_eq_right (Nat.not_lt.mpr h_spec)))⟩
    · have equal := h_env h_assumptions
      change _ = (if _ then (1 : ZMod p) else 0) at equal
      exact ⟨h_assumptions, sub_eq_zero.mpr (equal.trans (ite_eq_left h_spec))⟩

end SP1Clean.LtOperationUnsigned
