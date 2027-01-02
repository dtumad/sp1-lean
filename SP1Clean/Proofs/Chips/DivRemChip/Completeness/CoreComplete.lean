module

import SP1Clean.Circuits.Gadgets.DivRem.Selection
import SP1Clean.Proofs.Chips.DivRemChip.Extract
public import SP1Clean.Proofs.Chips.DivRemChip.Defs
public import Clean.Circuit.Extensions
import SP1Clean.Proofs.Chips.DivRemChip.Completeness.OwnComplete
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Bounds
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Glue
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Shapes
public import SP1Clean.Proofs.Chips.DivRemChip.Populate.Euclid
import SP1Clean.Proofs.Chips.DivRemChip.Soundness

/-! # `DivRemChip` — honest arithmetic-core completeness

This file keeps the generated forty-five-cell Mul witness blocks opaque while proving the
value-level contracts used by `DivRemCore.CoreSpec`.  A parent chip proof supplies only the flat
witness pins dumped by the populate closure; it never unfolds a generated Mul struct in a theorem
type.
-/

public section

open Clean

namespace SP1Clean.DivRemChip.CoreComplete

open Circuit

variable {p : ℕ} [Fact p.Prime]

/-- Clean evaluates the full typed multiplication witness at once. Fold this equality
before substituting the two concrete programs into the 246-column row. -/
theorem evaluatedMulBlock_eq {env : ProverEnvironment (ZMod p)} {off : ℕ}
    {program : Witgen.M (ZMod p) (Circuits.Types.MulOperation (FExpr (ZMod p)))}
    (stored : env.ExtendsVector ((Witgen.M.toIRLiteral program).eval env) off) :
    evaluatedMulBlock env.toEnvironment off = Witgen.M.eval env program := by
  rw [evaluatedMulBlock]
  exact (ProverEnvironment.extendsVector_toIRLiteral env program off).mp stored

variable [Fact (2 ^ 24 < p)]

/-- The honestly populated lower product supplies the arithmetic evidence for the Mul contract. -/
theorem mulLowerProductSpec (ir : ZMod p) (B C : Word (ZMod p)) {a : Word (ZMod p)} (f : Vector (ZMod p) 8)
    (hcU : C.isU64) (hbin : ir = 0 ∨ ir = 1) :
    MulOperation.ProductSpec
      ⟨populateQuotComp B C f, cComp C f, populateMulLower ir B C f,
        ir, ir, 0, 0, 0, 0, a⟩ := by
  have hsumArg : ir + 0 + 0 + 0 + 0 = 0 ∨ ir + 0 + 0 + 0 + 0 = 1 := by
    simpa only [add_zero] using hbin
  rcases hbin with h0 | h1
  · rw [populateMulLower, ite_eq_right (fun hx => absurd (h0.symm.trans hx) zero_ne_one)]
    exact MulOperation.productSpec_zero (populateQuotComp B C f) (cComp C f) a ir 0 0 0 0 h0
  · rw [populateMulLower, ite_eq_left h1]
    exact MulOperation.productSpec_populate (populateQuotComp_isU64 B C f) (cComp_isU64 hcU f)
      ir 0 0 0 0 ir (Or.inr h1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      hsumArg

/-- The honestly populated upper product supplies the high-half arithmetic evidence. The gate is one
exactly on real 64-bit variants and zero otherwise; the flag hypotheses are the chip's one-hot
prover contract. -/
theorem mulUpperProductSpec (ir : ZMod p) (B C : Word (ZMod p)) {a : Word (ZMod p)} (f : Vector (ZMod p) 8)
    (hcU : C.isU64) (hbin : ir = 0 ∨ ir = 1)
    (one : OneHot f) :
    MulOperation.ProductSpec
      ⟨populateQuotComp B C f, cComp C f, populateMulUpper ir B C f,
        ir * (1 - (f[4] + f[5] + f[6] + f[7])), 0,
        f[0] + f[2], f[1] + f[3], 0, 0, a⟩ := by
  have he2sum := one.word
  have hg64 := one.full
  have hd_r := one.signed64
  have hdu_r := one.unsigned64
  have hsumArg : (0 : ZMod p) + (f[0] + f[2]) + (f[1] + f[3]) + 0 + 0 = 0
      ∨ (0 : ZMod p) + (f[0] + f[2]) + (f[1] + f[3]) + 0 + 0 = 1 := by
    rcases hg64 with h0 | h1
    · left
      linear_combination h0
    · right
      linear_combination h1
  by_cases hcond : ir = 1 ∧ f[0] + f[1] + f[2] + f[3] = 1
  · have he2zero : f[4] + f[5] + f[6] + f[7] = 0 := by
      linear_combination one.field_sum - hcond.2
    have hgate : ir * (1 - (f[4] + f[5] + f[6] + f[7])) = 1 := by
      rw [hcond.1, he2zero]
      ring_nf
    rw [populateMulUpper, ite_eq_left hcond]
    exact MulOperation.productSpec_populate (populateQuotComp_isU64 B C f) (cComp_isU64 hcU f)
      0 (f[0] + f[2]) (f[1] + f[3]) 0 0
      (ir * (1 - (f[4] + f[5] + f[6] + f[7]))) (Or.inl rfl) hd_r hdu_r
      (Or.inl rfl) (Or.inl rfl) hsumArg
  · have hgate : ir * (1 - (f[4] + f[5] + f[6] + f[7])) = 0 := by
      rcases hbin with h0 | h1
      · rw [h0, zero_mul]
      · rcases he2sum with he20 | he21
        · exact absurd ⟨h1, by linear_combination one.field_sum - he20⟩ hcond
        · rw [h1, he21]
          ring_nf
    rw [populateMulUpper, ite_eq_right hcond]
    exact MulOperation.productSpec_zero (populateQuotComp B C f) (cComp C f) a
      0 (f[0] + f[2]) (f[1] + f[3]) 0 0 hgate

/-- The four low product limbs are glued to the honest `c_times_quotient` witness on both real and
canonical padding rows. -/
theorem lowerGlue (ir : ZMod p) (B C : Word (ZMod p)) (f : Vector (ZMod p) 8)
    (hcU : C.isU64) (hbin : ir = 0 ∨ ir = 1)
    (hpad : ir = 0 → B = #v[0, 0, 0, 0] ∧ C = #v[1, 0, 0, 0] ∧
      f = #v[0, 1, 0, 0, 0, 0, 0, 0]) :
    (populateCtq B C f)[0] = (populateMulLower ir B C f).product[0]
        + (populateMulLower ir B C f).product[1] * 256 ∧
    (populateCtq B C f)[1] = (populateMulLower ir B C f).product[2]
        + (populateMulLower ir B C f).product[3] * 256 ∧
    (populateCtq B C f)[2] = (populateMulLower ir B C f).product[4]
        + (populateMulLower ir B C f).product[5] * 256 ∧
    (populateCtq B C f)[3] = (populateMulLower ir B C f).product[6]
        + (populateMulLower ir B C f).product[7] * 256 := by
  have hzero := populateCtq_padding_of_template hpad
  have hone := populateMulLower_product_pair B C f ir hcU
  rcases hbin with h0 | h1
  · rw [hzero h0 0 (by norm_num), hzero h0 1 (by norm_num), hzero h0 2 (by norm_num),
      hzero h0 3 (by norm_num), populateMulLower,
      ite_eq_right (fun hx => absurd (h0.symm.trans hx) zero_ne_one)]
    simp [MulOperation.zeroCols]
  · exact ⟨hone h1 0 (by norm_num), hone h1 1 (by norm_num), hone h1 2 (by norm_num),
      hone h1 3 (by norm_num)⟩

/-- The four high product limbs are glued whenever the row selects a 64-bit variant. -/
theorem upperGlue (ir : ZMod p) (B C : Word (ZMod p)) (f : Vector (ZMod p) 8)
    (hcU : C.isU64) (hbin : ir = 0 ∨ ir = 1)
    (one : OneHot f)
    (hpad : ir = 0 → B = #v[0, 0, 0, 0] ∧ C = #v[1, 0, 0, 0] ∧
      f = #v[0, 1, 0, 0, 0, 0, 0, 0])
    (hg64 : f[0] + f[1] + f[2] + f[3] = 1) :
    (populateCtq B C f)[4] = (populateMulUpper ir B C f).product[8]
        + (populateMulUpper ir B C f).product[9] * 256 ∧
    (populateCtq B C f)[5] = (populateMulUpper ir B C f).product[10]
        + (populateMulUpper ir B C f).product[11] * 256 ∧
    (populateCtq B C f)[6] = (populateMulUpper ir B C f).product[12]
        + (populateMulUpper ir B C f).product[13] * 256 ∧
    (populateCtq B C f)[7] = (populateMulUpper ir B C f).product[14]
        + (populateMulUpper ir B C f).product[15] * 256 := by
  have hzero := populateCtq_padding_of_template hpad
  have hone := populateMulUpper_product_pair B C f ir hcU
    one
  rcases hbin with h0 | h1
  · rw [hzero h0 4 (by norm_num), hzero h0 5 (by norm_num), hzero h0 6 (by norm_num),
      hzero h0 7 (by norm_num), populateMulUpper,
      ite_eq_right (fun hx => absurd (h0.symm.trans hx.1) zero_ne_one)]
    simp [MulOperation.zeroCols]
  · exact ⟨hone h1 hg64 0 (by norm_num), hone h1 hg64 1 (by norm_num),
      hone h1 hg64 2 (by norm_num), hone h1 hg64 3 (by norm_num)⟩

/-- Flat witness pins imply the folded product cluster for the evaluated chip row.  This is the
parent-proof boundary: its result keeps `ProductSpec` opaque, and only this small theorem crosses
from explicit row offsets to semantic Mul/glue facts. -/
theorem evaluatedProductSpec (env : ProverEnvironment (ZMod p)) (input : Var Inputs (ZMod p))
    (off : ℕ) (ir : ZMod p) (B C : Word (ZMod p)) (f : Vector (ZMod p) 8)
    (hQC : (Vector.mapRange 4 fun i => env.get (off + 1 + i)) = populateQuotComp B C f)
    (hC : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + i)) = cComp C f)
    (hCtq : (Vector.mapRange 8 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + i)) = populateCtq B C f)
    (hMulLo : evaluatedMulBlock env.toEnvironment (off + 1 + 4 + 4 + 4 + 4) = populateMulLower ir B C f)
    (hMulUp : evaluatedMulBlock env.toEnvironment (off + 1 + 4 + 4 + 4 + 4 + 45) = populateMulUpper ir B C f)
    (hIR : Expression.eval env.toEnvironment input.is_real = ir)
    (hIRNW : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 4) =
      ir * (1 - (f[4] + f[5] + f[6] + f[7])))
    (hF0 : Expression.eval env.toEnvironment input.selectors[0] = f[0]) (hF1 : env.get off = f[1])
    (hF2 : Expression.eval env.toEnvironment input.selectors[1] = f[2]) (hF3 : Expression.eval env.toEnvironment input.selectors[2] = f[3])
    (hcU : C.isU64) (hbin : ir = 0 ∨ ir = 1)
    (one : OneHot f)
    (hpad : ir = 0 → B = #v[0, 0, 0, 0] ∧ C = #v[1, 0, 0, 0] ∧
      f = #v[0, 1, 0, 0, 0, 0, 0, 0]) :
    DivRemCore.ProductSpec (Eval.eval env (populatedRowAt input off)) := by
  have eQC : (Eval.eval env (populatedRowAt input off)).quotient_comp =
      populateQuotComp B C f := by
    rw [eval_divRemCols_quotientComp, populatedRowAt_quotientComp_eq]
    simpa +instances only [circuit_norm] using hQC
  have eC : (Eval.eval env (populatedRowAt input off)).c = cComp C f := by
    rw [eval_divRemCols_c, populatedRowAt_c_eq]
    simpa +instances only [circuit_norm] using hC
  have eCtq : (Eval.eval env (populatedRowAt input off)).c_times_quotient =
      populateCtq B C f := by
    rw [eval_divRemCols_ctq, populatedRowAt_ctq_eq]
    simpa +instances only [circuit_norm] using hCtq
  have eLo : (Eval.eval env (populatedRowAt input off)).c_times_quotient_lower =
      populateMulLower ir B C f :=
    (eval_populatedRowAt_mulLower env input off).trans hMulLo
  have eUp : (Eval.eval env (populatedRowAt input off)).c_times_quotient_upper =
      populateMulUpper ir B C f :=
    (eval_populatedRowAt_mulUpper env input off).trans hMulUp
  have eIR : (Eval.eval env (populatedRowAt input off)).is_real = ir :=
    (eval_populatedRowAt_isReal env input off).trans hIR
  have eIRNW : (Eval.eval env (populatedRowAt input off)).is_real_not_word =
      ir * (1 - (f[4] + f[5] + f[6] + f[7])) :=
    (eval_populatedRowAt_isRealNotWord env input off).trans hIRNW
  have eF0 : (Eval.eval env (populatedRowAt input off)).is_div = f[0] :=
    (eval_populatedRowAt_isDiv env input off).trans hF0
  have eF1 : (Eval.eval env (populatedRowAt input off)).is_divu = f[1] :=
    (eval_populatedRowAt_isDivu env input off).trans hF1
  have eF2 : (Eval.eval env (populatedRowAt input off)).is_rem = f[2] :=
    (eval_populatedRowAt_isRem env input off).trans hF2
  have eF3 : (Eval.eval env (populatedRowAt input off)).is_remu = f[3] :=
    (eval_populatedRowAt_isRemu env input off).trans hF3
  -- Keep the generated row and product vector opaque when rewriting their projections.
  generalize hrow : Eval.eval env (populatedRowAt input off) = row at eQC eC eCtq eLo eUp eIR eIRNW eF0 eF1 eF2 eF3 ⊢
  obtain ⟨ctq, hctq⟩ : ∃ ctq : Vector (ZMod p) 8, ctq = populateCtq B C f := ⟨_, rfl⟩
  have eCtq' := eCtq.trans hctq.symm
  unfold DivRemCore.ProductSpec
  rw [eQC, eC, eLo, eUp, eIR, eIRNW, eF0, eF1, eF2, eF3, eCtq']
  refine ⟨⟨mulLowerProductSpec ir B C f hcU hbin, ?_⟩,
    ⟨mulUpperProductSpec ir B C f hcU hbin one, ?_⟩⟩
  · intro _
    have hglue := lowerGlue ir B C f hcU hbin hpad
    rw [← hctq] at hglue
    obtain ⟨h0, h1, h2, h3⟩ := hglue
    simp only [MulOperation.resultWord, MulOperation.productVal, zero_ne_one, or_self,
      ite_false, Nat.reduceLT, dite_eq_left, h0, h1, h2, h3]
  · intro hs
    have h64 : f[0] + f[1] + f[2] + f[3] = 1 := by linear_combination hs
    have hglue := upperGlue ir B C f hcU hbin one hpad h64
    rw [← hctq] at hglue
    obtain ⟨h0, h1, h2, h3⟩ := hglue
    have hhigh : f[0] + f[2] = 1 ∨ f[1] + f[3] = 1 := by
      have hd := one.signed64
      rcases hd with h | h
      · right; linear_combination h64 - h
      · exact Or.inl h
    simp only [MulOperation.resultWord, MulOperation.productVal, zero_ne_one, or_false,
      ite_false, ite_eq_left hhigh, Nat.reduceLT, dite_eq_left, h0, h1, h2, h3]

/-! ## Own-assert evaluator boundary

These small projection lemmas deliberately evaluate only the nested generated column block named in
their result.  Running `circuit_norm` on the corresponding projection of the complete 246-column row
causes the simplifier to traverse every sibling block; the local lemmas avoid that normalization fanout.
-/

omit [Fact (2 ^ 24 < p)] in
private theorem evalU16MSB_msb (env : Environment (ZMod p))
    (cols : Circuits.Types.U16MSBOperation (Expression (ZMod p))) :
    (Eval.eval env cols).msb = Expression.eval env cols.msb := by
  provable_struct_simp

omit [Fact (2 ^ 24 < p)] in
private theorem evalIsEqualWord_result (env : Environment (ZMod p))
    (cols : Circuits.Types.IsEqualWordOperation (Expression (ZMod p))) :
    (Eval.eval env cols).is_diff_zero.result =
      Expression.eval env cols.is_diff_zero.result := by
  provable_struct_simp

omit [Fact (2 ^ 24 < p)] in
private theorem evalIsZeroWord_result (env : Environment (ZMod p))
    (cols : Circuits.Types.IsZeroWordOperation (Expression (ZMod p))) :
    (Eval.eval env cols).result = Expression.eval env cols.result := by
  provable_struct_simp

omit [Fact (2 ^ 24 < p)] in
private theorem evalLtUnsigned_bit (env : Environment (ZMod p))
    (cols : Circuits.Types.LtOperationUnsigned (Expression (ZMod p))) :
    (Eval.eval env cols).u16_compare_operation.bit =
      Expression.eval env cols.u16_compare_operation.bit := by
  provable_struct_simp

omit [Fact (2 ^ 24 < p)] in
private theorem evalAdd_value (env : Environment (ZMod p))
    (cols : Circuits.Types.AddOperation (Expression (ZMod p))) :
    (Eval.eval env cols).value =
      Eval.eval env cols.value := by
  provable_struct_simp

omit [Fact (2 ^ 24 < p)] in
private theorem evalRType_opA0 (env : Environment (ZMod p))
    (cols : Circuits.Types.RTypeReader (Expression (ZMod p))) :
    (Eval.eval env cols).op_a_0 = Expression.eval env cols.op_a_0 := by
  provable_struct_simp

omit [Fact (2 ^ 24 < p)] in
private theorem evalRType_opBPrev (env : Environment (ZMod p))
    (cols : Circuits.Types.RTypeReader (Expression (ZMod p))) :
    (Eval.eval env cols).op_b_memory.prev_value =
      Eval.eval env cols.op_b_memory.prev_value := by
  provable_struct_simp

omit [Fact (2 ^ 24 < p)] in
private theorem evalRType_opCPrev (env : Environment (ZMod p))
    (cols : Circuits.Types.RTypeReader (Expression (ZMod p))) :
    (Eval.eval env cols).op_c_memory.prev_value =
      Eval.eval env cols.op_c_memory.prev_value := by
  provable_struct_simp

omit [Fact (2 ^ 24 < p)] in
/-- Raw satisfaction of the Rust own-assert list transports to the folded value-row contract without
unfolding `populatedRowAt` or the complete derived `ProvableStruct` evaluator. -/
theorem evaluatedOwnAssertsHold (env : ProverEnvironment (ZMod p))
    (colsV : Var DivRemChip.Columns (ZMod p))
    (h : ∀ e ∈ ownAsserts colsV,
      Expression.eval env.toEnvironment e = 0) :
    DivRemCore.OwnAssertsHold (Eval.eval env colsV) := by
  refine (DivRemCore.ownAssertsHold_iff ?_).mpr h
  rw [eval_divRemCols]
  apply DivRemCore.ownAsserts_map_eval
  all_goals
    first
    | rfl
    | simp only [CircuitType.eval_expr, evalU16MSB_msb, evalIsEqualWord_result,
        evalIsZeroWord_result, evalLtUnsigned_bit, evalAdd_value, evalRType_opA0,
        evalRType_opBPrev, evalRType_opCPrev]

/-- Evaluating the populated row satisfies all three arithmetic gate families.
Prove the raw assertion list at the abstract column type before folding it through
the row evaluator. This keeps the 246-column expression out of the caller. -/
theorem evaluatedPopulatedOwnAssertsComplete
    (env : ProverEnvironment (ZMod p)) (input : Var Inputs (ZMod p)) (off : ℕ)
    (ir : ZMod p) (B C : Word (ZMod p)) (f : Vector (ZMod p) 8)
    (hbU : B.isU64) (hcU : C.isU64) (hbin : ir = 0 ∨ ir = 1)
    (one : OneHot f)
    (hsr : f[0] + f[2] + f[4] + f[5] = 1 → ir = 1)
    (hF0 : Expression.eval env.toEnvironment input.selectors[0] = f[0]) (hF1 : env.get off = f[1])
    (hF2 : Expression.eval env.toEnvironment input.selectors[1] = f[2]) (hF3 : Expression.eval env.toEnvironment input.selectors[2] = f[3])
    (hF4 : Expression.eval env.toEnvironment input.selectors[3] = f[4]) (hF5 : Expression.eval env.toEnvironment input.selectors[4] = f[5])
    (hF6 : Expression.eval env.toEnvironment input.selectors[5] = f[6]) (hF7 : Expression.eval env.toEnvironment input.selectors[6] = f[7])
    (hIR : Expression.eval env.toEnvironment input.is_real = ir)
    (hIRNW : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 4) =
      ir * (1 - (f[4] + f[5] + f[6] + f[7])))
    (hOV : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45) =
      populateIsOverflow ir B C f)
    (hBN : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 1) = populateBNeg B f)
    (hBNNO : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 2) =
      populateBNeg B f * (1 - populateIsOverflow ir B C f))
    (hBNNNO : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 3) =
      (1 - populateBNeg B f) * (1 - populateIsOverflow ir B C f))
    (hRN : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 5) = populateRemNeg B C f)
    (hCN : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 6) = populateCNeg C f)
    (hACE : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + 8 + 8 + 11 + 11 + 11
      + 4 + 4 + 4 + 4 + 4 + 4) = populateCNeg C f * ir)
    (hARE : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + 8 + 8 + 11 + 11 + 11
      + 4 + 4 + 4 + 4 + 4 + 4 + 1) = populateRemNeg B C f * ir)
    (hRCM : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + 8 + 8 + 11 + 11 + 11
      + 4 + 4 + 4 + 4 + 4 + 4 + 2) = ltGate ir C f)
    (hBM : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + 8 + 8 + 11 + 11 + 11
      + 4 + 4 + 4 + 4 + 4 + 4 + 3 + 2 + 4 + 1 + 1 + 4 + 4) = bMsbCell B f)
    (hCM : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + 8 + 8 + 11 + 11 + 11
      + 4 + 4 + 4 + 4 + 4 + 4 + 3 + 2 + 4 + 1 + 1 + 4 + 4 + 1) = cMsbCell C f)
    (hRM : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + 8 + 8 + 11 + 11 + 11
      + 4 + 4 + 4 + 4 + 4 + 4 + 3 + 2 + 4 + 1 + 1 + 4 + 4 + 1 + 1) =
      remMsbCell B C f)
    (hQM : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + 8 + 8 + 11 + 11 + 11
      + 4 + 4 + 4 + 4 + 4 + 4 + 3 + 2 + 4 + 1 + 1 + 4 + 4 + 1 + 1 + 1) =
      quotMsbCell B C f)
    (hBvec : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + i)) = bComp B f)
    (hCvec : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + i)) = cComp C f)
    (hQvec : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45
        + 7 + 8 + 8 + 11 + 11 + 11 + 4 + 4 + 4 + 4 + 4 + 4 + 3 + 2 + 4 + 1 + 1 + 4 + i)) =
      populateQuotient B C f)
    (hQCvec : (Vector.mapRange 4 fun i => env.get (off + 1 + i)) = populateQuotComp B C f)
    (hRvec : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45
        + 7 + 8 + 8 + 11 + 11 + 11 + 4 + 4 + 4 + 4 + 4 + 4 + 3 + 2 + 4 + 1 + 1 + i)) =
      populateRemainder B C f)
    (hRCvec : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45
        + 7 + 8 + 8 + 11 + 11 + 11 + 4 + 4 + i)) = populateRemComp B C f)
    (hAvec : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + i)) = populateA B C f)
    (hABSCvec : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45
        + 7 + 8 + 8 + 11 + 11 + 11 + i)) = populateAbsC C f)
    (hABSRvec : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45
        + 7 + 8 + 8 + 11 + 11 + 11 + 4 + i)) = populateAbsRem B C f)
    (hMAXvec : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45
        + 7 + 8 + 8 + 11 + 11 + 11 + 4 + 4 + 4 + i)) = populateMaxAbsCOr1 C f)
    (hCTQvec : (Vector.mapRange 8 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + i)) =
      populateCtq B C f)
    (hCARRYvec : (Vector.mapRange 8 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + 8 + i)) =
      populateCarry B C f)
    (hCNEGVvec : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45
        + 7 + 8 + 8 + 11 + 11 + 11 + 4 + 4 + 4 + 4 + i)) = wCnegWitness ir C f)
    (hRNEGVvec : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45
        + 7 + 8 + 8 + 11 + 11 + 11 + 4 + 4 + 4 + 4 + 4 + i)) = wRnegWitness ir B C f)
    (hBPVvec : Eval.eval env.toEnvironment
      input.adapter.op_b_memory.prev_value = B)
    (hCPVvec : Eval.eval env.toEnvironment
      input.adapter.op_c_memory.prev_value = C)
    (hOVB : valueFromOffset Circuits.Types.IsEqualWordOperation
      (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + 8 + 8) env.toEnvironment = ovbWitness ir B f)
    (hOVC : valueFromOffset Circuits.Types.IsEqualWordOperation
      (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + 8 + 8 + 11) env.toEnvironment = ovcWitness ir C f)
    (hISC0 : valueFromOffset Circuits.Types.IsZeroWordOperation
      (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + 8 + 8 + 11 + 11) env.toEnvironment = isC0Witness C f)
    (hLTBIT : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + 8 + 8 + 11 + 11 + 11
      + 4 + 4 + 4 + 4 + 4 + 4 + 3 + 2 + 4 + 1) = (ltBitWitness ir B C f)[0])
    (hOPA0 : Expression.eval env.toEnvironment input.adapter.op_a_0 = 0) :
    DivRemCore.OwnAssertsHold (Eval.eval env (populatedRowAt input off)) := by
  apply evaluatedOwnAssertsHold env (populatedRowAt input off)
  apply ownAsserts_complete (ir := ir) (B := B) (C := C) (F := f)
  apply PopulatedRow.mk hbU hcU hbin one hsr
  · rw [populatedRowAt_isDiv_eq]; simpa only [circuit_norm] using hF0
  · rw [populatedRowAt_isDivu_eq]; simpa only [circuit_norm] using hF1
  · rw [populatedRowAt_isRem_eq]; simpa only [circuit_norm] using hF2
  · rw [populatedRowAt_isRemu_eq]; simpa only [circuit_norm] using hF3
  · rw [populatedRowAt_isDivw_eq]; simpa only [circuit_norm] using hF4
  · rw [populatedRowAt_isRemw_eq]; simpa only [circuit_norm] using hF5
  · rw [populatedRowAt_isDivuw_eq]; simpa only [circuit_norm] using hF6
  · rw [populatedRowAt_isRemuw_eq]; simpa only [circuit_norm] using hF7
  · rw [populatedRowAt_isReal_eq]; exact hIR
  · rw [populatedRowAt_isRealNotWord_eq]; simpa only [circuit_norm] using hIRNW
  · rw [populatedRowAt_isOverflow_eq]; simpa only [circuit_norm] using hOV
  · rw [populatedRowAt_bNeg_eq]; simpa only [circuit_norm] using hBN
  · rw [populatedRowAt_bNegNotOverflow_eq]; simpa only [circuit_norm] using hBNNO
  · rw [populatedRowAt_bNotNegNotOverflow_eq]; simpa only [circuit_norm] using hBNNNO
  · rw [populatedRowAt_remNeg_eq]; simpa only [circuit_norm] using hRN
  · rw [populatedRowAt_cNeg_eq]; simpa only [circuit_norm] using hCN
  · rw [populatedRowAt_absCEvent_eq]; simpa only [circuit_norm] using hACE
  · rw [populatedRowAt_absRemEvent_eq]; simpa only [circuit_norm] using hARE
  · rw [populatedRowAt_remainderCheckMultiplicity_eq]; simpa only [circuit_norm] using hRCM
  · rw [populatedRowAt_bMsb_eq]; simpa only [circuit_norm] using hBM
  · rw [populatedRowAt_cMsb_eq]; simpa only [circuit_norm] using hCM
  · rw [populatedRowAt_remMsb_eq]; simpa only [circuit_norm] using hRM
  · rw [populatedRowAt_quotMsb_eq]; simpa only [circuit_norm] using hQM
  · rw [populatedRowAt_b_eq]; simpa only [circuit_norm] using hBvec
  · rw [populatedRowAt_c_eq]; simpa only [circuit_norm] using hCvec
  · rw [populatedRowAt_quotient_eq]; simpa only [circuit_norm] using hQvec
  · rw [populatedRowAt_quotientComp_eq]; simpa only [circuit_norm] using hQCvec
  · rw [populatedRowAt_remainder_eq]; simpa only [circuit_norm] using hRvec
  · rw [populatedRowAt_remainderComp_eq]; simpa only [circuit_norm] using hRCvec
  · rw [populatedRowAt_a_eq]; simpa only [circuit_norm] using hAvec
  · rw [populatedRowAt_absC_eq]; simpa only [circuit_norm] using hABSCvec
  · rw [populatedRowAt_absRemainder_eq]; simpa only [circuit_norm] using hABSRvec
  · rw [populatedRowAt_maxAbsCOr1_eq]; simpa only [circuit_norm] using hMAXvec
  · rw [populatedRowAt_ctq_eq]; simpa only [circuit_norm] using hCTQvec
  · rw [populatedRowAt_carry_eq]; simpa only [circuit_norm] using hCARRYvec
  · rw [populatedRowAt_cNegValue_eq]; simpa only [circuit_norm] using hCNEGVvec
  · rw [populatedRowAt_remNegValue_eq]; simpa only [circuit_norm] using hRNEGVvec
  · rw [populatedRowAt_adapter_eq]; simpa only [circuit_norm] using hBPVvec
  · rw [populatedRowAt_adapter_eq]; simpa only [circuit_norm] using hCPVvec
  · rw [populatedRowAt_isOverflowB_eq, ← hOVB]
    simp only [valueFromOffset, iseqword_result_proj, circuit_norm]
  · rw [populatedRowAt_isOverflowC_eq, ← hOVC]
    simp only [valueFromOffset, iseqword_result_proj, circuit_norm]
  · rw [populatedRowAt_isC0_eq, ← hISC0]
    simp only [valueFromOffset, iszeroword_result_proj, circuit_norm]
  · rw [populatedRowAt_ltBit_eq]; simpa only [circuit_norm] using hLTBIT
  · rw [populatedRowAt_adapter_eq]; exact hOPA0

omit [Fact (2 ^ 24 < p)] in
/-- Honest flag pins imply the complete folded selection contract. -/
theorem evaluatedSelectionEvidenceSpec
    (env : ProverEnvironment (ZMod p)) (input : Var Inputs (ZMod p)) (off : ℕ)
    (ir : ZMod p) (f : Vector (ZMod p) 8)
    (hIR : Expression.eval env.toEnvironment input.is_real = ir)
    (hIRNW : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 4) =
      ir * (1 - (f[4] + f[5] + f[6] + f[7])))
    (hF0 : Expression.eval env.toEnvironment input.selectors[0] = f[0]) (hF1 : env.get off = f[1])
    (hF2 : Expression.eval env.toEnvironment input.selectors[1] = f[2]) (hF3 : Expression.eval env.toEnvironment input.selectors[2] = f[3])
    (hF4 : Expression.eval env.toEnvironment input.selectors[3] = f[4]) (hF5 : Expression.eval env.toEnvironment input.selectors[4] = f[5])
    (hF6 : Expression.eval env.toEnvironment input.selectors[5] = f[6]) (hF7 : Expression.eval env.toEnvironment input.selectors[6] = f[7])
    (hbin : ir = 0 ∨ ir = 1)
    (one : OneHot f) :
    DivRemCore.SelectionEvidenceSpec (Eval.eval env (populatedRowAt input off)) := by
  let cols := Eval.eval env (populatedRowAt input off)
  have eIR : cols.is_real = ir := (eval_populatedRowAt_isReal env input off).trans hIR
  have eIRNW : cols.is_real_not_word = ir * (1 - (f[4] + f[5] + f[6] + f[7])) :=
    (eval_populatedRowAt_isRealNotWord env input off).trans hIRNW
  have eF0 : cols.is_div = f[0] := (eval_populatedRowAt_isDiv env input off).trans hF0
  have eF1 : cols.is_divu = f[1] := (eval_populatedRowAt_isDivu env input off).trans hF1
  have eF2 : cols.is_rem = f[2] := (eval_populatedRowAt_isRem env input off).trans hF2
  have eF3 : cols.is_remu = f[3] := (eval_populatedRowAt_isRemu env input off).trans hF3
  have eF4 : cols.is_divw = f[4] := (eval_populatedRowAt_isDivw env input off).trans hF4
  have eF5 : cols.is_remw = f[5] := (eval_populatedRowAt_isRemw env input off).trans hF5
  have eF6 : cols.is_divuw = f[6] := (eval_populatedRowAt_isDivuw env input off).trans hF6
  have eF7 : cols.is_remuw = f[7] := (eval_populatedRowAt_isRemuw env input off).trans hF7
  have hsumField : cols.is_divu + cols.is_remu + cols.is_div + cols.is_rem +
      cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw = 1 := by
    rw [eF0, eF1, eF2, eF3, eF4, eF5, eF6, eF7]
    linear_combination one.field_sum
  have hsumVal : cols.is_div.val + cols.is_divu.val + cols.is_rem.val + cols.is_remu.val +
      cols.is_divw.val + cols.is_remw.val + cols.is_divuw.val + cols.is_remuw.val = 1 := by
    rw [eF0, eF1, eF2, eF3, eF4, eF5, eF6, eF7]
    exact one
  change DivRemCore.SelectionEvidenceSpec cols
  simp only [DivRemCore.SelectionEvidenceSpec]
  exact ⟨by simpa only [eIR] using hbin, by simpa [eIRNW, IsBool] using one.realNotWord hbin,
    by rw [eF0]; exact one.bit 0, by rw [eF1]; exact one.bit 1,
    by rw [eF2]; exact one.bit 2, by rw [eF3]; exact one.bit 3,
    by rw [eF4]; exact one.bit 4, by rw [eF5]; exact one.bit 5,
    by rw [eF6]; exact one.bit 6, by rw [eF7]; exact one.bit 7, hsumField,
    fun _ => DivRemCore.selection_of_flags hsumVal⟩

/-- Honest arithmetic witness vectors satisfy every range fact exposed by the folded core
contract.  The populate values are all in range unconditionally; the AIR-facing gates only weaken
these facts for non-real or non-word rows. -/
theorem evaluatedRangeSpec
    (env : ProverEnvironment (ZMod p)) (input : Var Inputs (ZMod p)) (off : ℕ)
    (B C : Word (ZMod p)) (f : Vector (ZMod p) 8) (hcU : C.isU64)
    (hCTQ : (Vector.mapRange 8 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + i)) =
      populateCtq B C f)
    (hCarry : (Vector.mapRange 8 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 7 + 8 + i)) =
      populateCarry B C f)
    (hRC : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45
        + 7 + 8 + 8 + 11 + 11 + 11 + 4 + 4 + i)) = populateRemComp B C f)
    (hAC : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45
        + 7 + 8 + 8 + 11 + 11 + 11 + i)) = populateAbsC C f)
    (hAR : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45
        + 7 + 8 + 8 + 11 + 11 + 11 + 4 + i)) = populateAbsRem B C f)
    (hQ : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45
        + 7 + 8 + 8 + 11 + 11 + 11 + 4 + 4 + 4 + 4 + 4 + 4 + 3 + 2 + 4 + 1 + 1 + 4 + i)) =
      populateQuotient B C f)
    (hR : (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45
        + 7 + 8 + 8 + 11 + 11 + 11 + 4 + 4 + 4 + 4 + 4 + 4 + 3 + 2 + 4 + 1 + 1 + i)) =
      populateRemainder B C f)
    (hRN : env.get (off + 1 + 4 + 4 + 4 + 4 + 45 + 45 + 5) = populateRemNeg B C f) :
    DivRemCore.RangeSpec (Eval.eval env (populatedRowAt input off)) := by
  let cols := Eval.eval env (populatedRowAt input off)
  have eCTQ : cols.c_times_quotient = populateCtq B C f := by
    dsimp only [cols]; rw [eval_divRemCols_ctq, populatedRowAt_ctq_eq]
    simpa +instances only [circuit_norm] using hCTQ
  have eCarry : cols.carry = populateCarry B C f := by
    dsimp only [cols]; rw [eval_divRemCols_carry, populatedRowAt_carry_eq]
    simpa +instances only [circuit_norm] using hCarry
  have eRC : cols.remainder_comp = populateRemComp B C f := by
    dsimp only [cols]; rw [eval_divRemCols_remainderComp, populatedRowAt_remainderComp_eq]
    simpa +instances only [circuit_norm] using hRC
  have eAC : cols.abs_c = populateAbsC C f := by
    dsimp only [cols]; rw [eval_divRemCols_absC, populatedRowAt_absC_eq]
    simpa +instances only [circuit_norm] using hAC
  have eAR : cols.abs_remainder = populateAbsRem B C f := by
    dsimp only [cols]; rw [eval_divRemCols_absRemainder, populatedRowAt_absRemainder_eq]
    simpa +instances only [circuit_norm] using hAR
  have eQ : cols.quotient = populateQuotient B C f := by
    dsimp only [cols]; rw [eval_divRemCols_quotient, populatedRowAt_quotient_eq]
    simpa +instances only [circuit_norm] using hQ
  have eR : cols.remainder = populateRemainder B C f := by
    dsimp only [cols]; rw [eval_divRemCols_remainder, populatedRowAt_remainder_eq]
    simpa +instances only [circuit_norm] using hR
  have eRN : cols.rem_neg = populateRemNeg B C f :=
    (eval_populatedRowAt_remNeg env input off).trans hRN
  change DivRemCore.RangeSpec cols
  simp only [DivRemCore.RangeSpec, Nat.cast_ofNat]
  intro _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eCTQ, eRC, eCarry, chain_residue_field_0]; exact chainResidue_field_val_lt B C f 0
  · rw [eCTQ, eRC, eCarry]
    have hcr := chain_residue_field_1 B C f
    push_cast at hcr; rw [hcr]; exact chainResidue_field_val_lt B C f 1
  · rw [eCTQ, eRC, eCarry]
    have hcr := chain_residue_field_2 B C f
    push_cast at hcr; rw [hcr]; exact chainResidue_field_val_lt B C f 2
  · rw [eCTQ, eRC, eCarry]
    have hcr := chain_residue_field_3 B C f
    push_cast at hcr; rw [hcr]; exact chainResidue_field_val_lt B C f 3
  · rw [eCTQ, eRN, eCarry]
    have hcr := chain_residue_field_4 B C f
    push_cast at hcr; rw [hcr]; exact chainResidue_field_val_lt B C f 4
  · rw [eCTQ, eRN, eCarry]
    have hcr := chain_residue_field_5 B C f
    push_cast at hcr; rw [hcr]; exact chainResidue_field_val_lt B C f 5
  · rw [eCTQ, eRN, eCarry]
    have hcr := chain_residue_field_6 B C f
    push_cast at hcr; rw [hcr]; exact chainResidue_field_val_lt B C f 6
  · rw [eCTQ, eRN, eCarry]
    have hcr := chain_residue_field_7 B C f
    push_cast at hcr; rw [hcr]; exact chainResidue_field_val_lt B C f 7
  · intro i hi
    rw [eAC]; exact (populateAbsC_isU64 hcU f) ⟨i, hi⟩
  · intro i hi
    rw [eAR]; exact (populateAbsRem_isU64 B C f) ⟨i, hi⟩
  · intro i hi
    rw [eQ]; exact (populateQuotient_isU64 B C f) ⟨i, hi⟩
  · intro i hi
    rw [eR]; exact (populateRemainder_isU64 B C f) ⟨i, hi⟩
  · intro i hi
    rw [eCTQ]; exact populateCtq_val_lt B C f i hi
end SP1Clean.DivRemChip.CoreComplete
