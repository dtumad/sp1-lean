module

import SP1Clean.Math.Gate

import SP1Clean.Proofs.Chips.DivRemChip.Defs
public import SP1Clean.Circuits.Gadgets.DivRem.Assertions
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Abs
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Euclid
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Glue
public import SP1Clean.Proofs.Chips.DivRemChip.Populate.Shapes
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Signs

/-! # Arithmetic gates of a populated DivRem row

For every column we assume its evaluation agrees with the corresponding
populate function. The row layout supplies these equations. Three lemmas
then check operand extension and overflow, the Euclidean relation and
result selection, and the remainder bound and control bits.
-/

public section

open Clean

namespace SP1Clean.DivRemChip

open Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## Forward-overflow lemmas (for the `case eN` Euclid gate `(is_overflow − 1)`)

`euclid_limbs_s64/sW` need `hnotmin`; in the non-overflow branch we get it by contradiction from this
forward implication: on a signed class the overflow operand pair forces `is_overflow = 1`. -/

private lemma s64_intMin_limbs {B : Word (ZMod p)} (hB : B.isU64)
    (hBm : Word.toBitVec64 B = BitVec.intMin 64) :
    B[0] = 0 ∧ B[1] = 0 ∧ B[2] = 0 ∧ B[3] = 32768 := by
  obtain ⟨h0, h1, h2, h3⟩ := Word.lt_cases_of_isU64 hB
  have htn : B.toNat = 2 ^ 63 := by
    have h := Word.toBitVec64_toNat hB
    rw [hBm, BitVec.toNat_intMin_of_pos (by norm_num)] at h
    omega
  rw [Word.toNat_def] at htn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ZMod.val_injective <;>
    simp only [ZMod.val_zero, val_32768_zmod_p] <;> omega

private lemma s64_allOnes_limbs {C : Word (ZMod p)} (hC : C.isU64)
    (hCm : Word.toBitVec64 C = BitVec.allOnes 64) :
    C[0] = 65535 ∧ C[1] = 65535 ∧ C[2] = 65535 ∧ C[3] = 65535 := by
  obtain ⟨h0, h1, h2, h3⟩ := Word.lt_cases_of_isU64 hC
  have htn : C.toNat = 2 ^ 64 - 1 := by
    have h := Word.toBitVec64_toNat hC
    rw [hCm, BitVec.toNat_allOnes] at h
    omega
  rw [Word.toNat_def] at htn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ZMod.val_injective <;> rw [val_65535_zmod_p] <;> omega

private lemma sW_intMin_limbs {B : Word (ZMod p)} (hB : B.isU64)
    (hBm : (Word.toBitVec64 B).setWidth 32 = BitVec.intMin 32) :
    B[0] = 0 ∧ B[1] = 32768 := by
  obtain ⟨h0, h1, h2, h3⟩ := Word.lt_cases_of_isU64 hB
  have htn : B.toNat % 2 ^ 32 = 2 ^ 31 := by
    have h := congrArg BitVec.toNat hBm
    rw [BitVec.toNat_setWidth, Word.toBitVec64_toNat hB, BitVec.toNat_intMin_of_pos (by norm_num)] at h
    omega
  rw [Word.toNat_def] at htn
  refine ⟨?_, ?_⟩ <;> apply ZMod.val_injective <;>
    simp only [ZMod.val_zero, val_32768_zmod_p] <;> omega

private lemma sW_allOnes_limbs {C : Word (ZMod p)} (hC : C.isU64)
    (hCm : (Word.toBitVec64 C).setWidth 32 = BitVec.allOnes 32) :
    C[0] = 65535 ∧ C[1] = 65535 := by
  obtain ⟨h0, h1, h2, h3⟩ := Word.lt_cases_of_isU64 hC
  have htn : C.toNat % 2 ^ 32 = 2 ^ 32 - 1 := by
    have h := congrArg BitVec.toNat hCm
    rw [BitVec.toNat_setWidth, Word.toBitVec64_toNat hC, BitVec.toNat_allOnes] at h
    omega
  rw [Word.toNat_def] at htn
  refine ⟨?_, ?_⟩ <;> apply ZMod.val_injective <;> rw [val_65535_zmod_p] <;> omega

private lemma overflow_one_of_s64 {B C : Word (ZMod p)} (hB : B.isU64) (hC : C.isU64)
    {f : Vector (ZMod p) 8} (hw : f[4] + f[5] + f[6] + f[7] = 0)
    (hsig : f[0] + f[2] + f[4] + f[5] = 1)
    (hBm : Word.toBitVec64 B = BitVec.intMin 64) (hCm : Word.toBitVec64 C = BitVec.allOnes 64) :
    populateIsOverflow 1 B C f = 1 := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := s64_intMin_limbs hB hBm
  obtain ⟨hc0, hc1, hc2, hc3⟩ := s64_allOnes_limbs hC hCm
  have hwne : ¬(f[4] + f[5] + f[6] + f[7] = 1) := by rw [hw]; exact zero_ne_one
  have hovb : (ovbWitness 1 B f).is_diff_zero.result = 1 := by
    unfold ovbWitness
    rw [ite_eq_left rfl, ite_eq_right hwne, isEqualWord_populate_result, ite_eq_left ⟨hb0, hb1, hb2, hb3⟩]
  have hovc : (ovcWitness 1 C f).is_diff_zero.result = 1 := by
    unfold ovcWitness
    rw [ite_eq_left rfl, ite_eq_right hwne, isEqualWord_populate_result, ite_eq_left ⟨hc0, hc1, hc2, hc3⟩]
  unfold populateIsOverflow
  rw [hovb, hovc, hsig]; ring

private lemma overflow_one_of_sW {B C : Word (ZMod p)} (hB : B.isU64) (hC : C.isU64)
    {f : Vector (ZMod p) 8} (hW : f[4] + f[5] + f[6] + f[7] = 1)
    (hsig : f[0] + f[2] + f[4] + f[5] = 1)
    (hBm : (Word.toBitVec64 B).setWidth 32 = BitVec.intMin 32)
    (hCm : (Word.toBitVec64 C).setWidth 32 = BitVec.allOnes 32) :
    populateIsOverflow 1 B C f = 1 := by
  obtain ⟨hb0, hb1⟩ := sW_intMin_limbs hB hBm
  obtain ⟨hc0, hc1⟩ := sW_allOnes_limbs hC hCm
  have hovb : (ovbWitness 1 B f).is_diff_zero.result = 1 := by
    unfold ovbWitness
    rw [ite_eq_left rfl, ite_eq_left hW, isEqualWord_populate_result, ite_eq_left ⟨hb0, hb1, rfl, rfl⟩]
  have hovc : (ovcWitness 1 C f).is_diff_zero.result = 1 := by
    unfold ovcWitness
    rw [ite_eq_left rfl, ite_eq_left hW, isEqualWord_populate_result, ite_eq_left ⟨hc0, hc1, rfl, rfl⟩]
  unfold populateIsOverflow
  rw [hovb, hovc, hsig]; ring

omit [Fact (2 ^ 24 < p)] in
/-- Per-element eval pin from a whole-vector one. The whole-vector form is what the caller may state
in a *signature* without forcing a `GetElem`-size whnf of the heavy `populate*` witnesses; this
recovers the element form cheaply inside a proof body. -/
private lemma eval_getElem {n : ℕ} {env : Environment (ZMod p)}
    {v : Vector (Expression (ZMod p)) n} {w : Vector (ZMod p) n}
    (h : Eval.eval env v = w) (i : ℕ) (hi : i < n) :
    Expression.eval env (v[i]'hi) = w[i]'hi := by
  rw [ProvableType.Clean.getElem_eval_fields, h]

/-- Agreement between the DivRem column expressions and the executable population
functions. The same evaluations justify all three groups of arithmetic assertions. -/
structure PopulatedRow (env : Environment (ZMod p)) (colsV : Var Columns (ZMod p))
    (ir : ZMod p) (B C : Word (ZMod p)) (F : Vector (ZMod p) 8) : Prop where
  bU64 : B.isU64
  cU64 : C.isU64
  realBit : ir = 0 ∨ ir = 1
  oneHot : OneHot F
  /-- The padding row selects DIVU, so a signed operation is active. -/
  signedReal : F[0] + F[2] + F[4] + F[5] = 1 → ir = 1
  div : Expression.eval env colsV.is_div = F[0]
  divu : Expression.eval env colsV.is_divu = F[1]
  rem : Expression.eval env colsV.is_rem = F[2]
  remu : Expression.eval env colsV.is_remu = F[3]
  divw : Expression.eval env colsV.is_divw = F[4]
  remw : Expression.eval env colsV.is_remw = F[5]
  divuw : Expression.eval env colsV.is_divuw = F[6]
  remuw : Expression.eval env colsV.is_remuw = F[7]
  isReal : Expression.eval env colsV.is_real = ir
  realNotWord : Expression.eval env colsV.is_real_not_word = ir * ((1 : ZMod p) - (F[4] + F[5] + F[6] + F[7]))
  overflow : Expression.eval env colsV.is_overflow = populateIsOverflow ir B C F
  bNeg : Expression.eval env colsV.b_neg = populateBNeg B F
  bNegRegular : Expression.eval env colsV.b_neg_not_overflow
      = populateBNeg B F * ((1 : ZMod p) - populateIsOverflow ir B C F)
  bPosRegular : Expression.eval env colsV.b_not_neg_not_overflow
      = ((1 : ZMod p) - populateBNeg B F) * ((1 : ZMod p) - populateIsOverflow ir B C F)
  remNeg : Expression.eval env colsV.rem_neg = populateRemNeg B C F
  cNeg : Expression.eval env colsV.c_neg = populateCNeg C F
  absCEvent : Expression.eval env colsV.abs_c_alu_event = populateCNeg C F * ir
  absRemEvent : Expression.eval env colsV.abs_rem_alu_event = populateRemNeg B C F * ir
  remainderCheck : Expression.eval env colsV.remainder_check_multiplicity = ltGate ir C F
  bMsb : Expression.eval env colsV.b_msb.msb = bMsbCell B F
  cMsb : Expression.eval env colsV.c_msb.msb = cMsbCell C F
  remMsb : Expression.eval env colsV.rem_msb.msb = remMsbCell B C F
  quotMsb : Expression.eval env colsV.quot_msb.msb = quotMsbCell B C F
  -- Whole vectors keep the type checker from reducing signed division just to check lengths.
  b : Eval.eval env colsV.b = bComp B F
  c : Eval.eval env colsV.c = cComp C F
  quotient : Eval.eval env colsV.quotient = populateQuotient B C F
  quotientComp : Eval.eval env colsV.quotient_comp = populateQuotComp B C F
  remainder : Eval.eval env colsV.remainder = populateRemainder B C F
  remainderComp : Eval.eval env colsV.remainder_comp = populateRemComp B C F
  a : Eval.eval env colsV.a = populateA B C F
  absC : Eval.eval env colsV.abs_c = populateAbsC C F
  absRem : Eval.eval env colsV.abs_remainder = populateAbsRem B C F
  maxAbsCOrOne : Eval.eval env colsV.max_abs_c_or_1 = populateMaxAbsCOr1 C F
  product : Eval.eval env colsV.c_times_quotient = populateCtq B C F
  carry : Eval.eval env colsV.carry = populateCarry B C F
  cNegWord : Eval.eval env colsV.c_neg_operation.value = wCnegWitness ir C F
  remNegWord : Eval.eval env colsV.rem_neg_operation.value = wRnegWitness ir B C F
  prevB : Eval.eval env colsV.adapter.op_b_memory.prev_value = B
  prevC : Eval.eval env colsV.adapter.op_c_memory.prev_value = C
  overflowB : Expression.eval env colsV.is_overflow_b.is_diff_zero.result
      = (ovbWitness ir B F).is_diff_zero.result
  overflowC : Expression.eval env colsV.is_overflow_c.is_diff_zero.result
      = (ovcWitness ir C F).is_diff_zero.result
  zeroC : Expression.eval env colsV.is_c_0.result = (isC0Witness C F).result
  ltBit : Expression.eval env colsV.remainder_lt_operation.u16_compare_operation.bit
      = (ltBitWitness ir B C F)[0]
  opAZero : Expression.eval env colsV.adapter.op_a_0 = 0

variable {env : Environment (ZMod p)} {colsV : Var Columns (ZMod p)} {ir : ZMod p}
  {B C : Word (ZMod p)} {F : Vector (ZMod p) 8} (row : PopulatedRow env colsV ir B C F)

include row

private theorem PopulatedRow.operand_complete :
    ∀ e ∈ operandAsserts colsV, Expression.eval env e = 0 := by
  have eB := eval_getElem row.b
  have eC := eval_getElem row.c
  have eQ := eval_getElem row.quotient
  have eQC := eval_getElem row.quotientComp
  have eR := eval_getElem row.remainder
  have eRC := eval_getElem row.remainderComp
  have eBPV := eval_getElem row.prevB
  have eCPV := eval_getElem row.prevC
  have hclass := flagClassTrichotomy row.oneHot
  have hsig := sig_bool_of_class hclass
  have hovb := populateIsOverflow_bool ir B C hsig
  have hOvWB : populateIsOverflow ir B C F = 1 →
      populateQuotient B C F = bComp B F ∧ populateRemainder B C F = #v[0, 0, 0, 0] := by
    intro hov
    have hir : ir = 1 := by
      by_contra hne
      rw [populateIsOverflow_zero_of_not_real B C F hne] at hov
      exact zero_ne_one hov
    subst hir
    rcases hclass with ⟨hcl, h4, h5, h6, h7⟩ | ⟨hcl, h0, h2, h6, h7⟩ | hcl
    · exact overflow_quotient_64 row.bU64 row.cU64 hcl h4 h5 h6 h7 hov
    · exact overflow_quotient_word row.bU64 row.cU64 h0 h2 h6 h7 hcl hov
    · exfalso
      simp only [populateIsOverflow, hcl, mul_zero] at hov
      exact zero_ne_one hov
  simp only [operandAsserts, List.forall_mem_cons]
  refine ⟨?e13, ?e15, ?e17, ?e19, ?e20, ?e21, ?e22, ?e23, ?e29, ?e35, ?e41, ?e47, ?e48, ?e49, ?e51, ?e54,
    ?e57, ?e59, ?e61, ?e64, ?e67, ?e69, ?e70, ?e71, ?e73, ?e76, ?e79, ?e81, ?e83, ?e86, ?e89, ?e91, ?e96,
    ?e99, ?e103, ?e105, ?e107, ?e109, ?e111, ?e113, ?e115, ?e117, ?e119⟩
  case e13 => simp only [circuit_norm, row.realNotWord, row.isReal, row.divw, row.remw, row.divuw, row.remuw]; ring
  case e15 | e17 | e19 =>
    simp only [circuit_norm, row.bMsb, row.remMsb, row.cMsb, row.bNeg, row.remNeg, row.cNeg, row.div, row.rem, row.divw, row.remw, populateBNeg_def,
      populateRemNeg_def, populateCNeg_def]; ring
  case e20 | e21 | e22 | e23 =>
    simp only [circuit_norm, eBPV, eCPV, eB, eC, bComp_limb0, bComp_limb1, cComp_limb0,
      cComp_limb1]; ring
  case e29 | e35 | e41 | e47 =>
    simp only [circuit_norm, eB, eC, eBPV, eCPV, row.bNeg, row.cNeg, row.divw, row.remw, row.divuw, row.remuw,
      bComp_limb2 B row.oneHot,
      bComp_limb3 B row.oneHot,
      cComp_limb2 C row.oneHot,
      cComp_limb3 C row.oneHot]; ring
  case e48 | e49 | e70 | e71 =>
    simp only [circuit_norm, eQC, eQ, eRC, eR, quotComp_limb0, quotComp_limb1, remComp_limb0,
      remComp_limb1]; ring
  case e51 | e61 | e73 | e83 =>
    simp only [circuit_norm, row.divuw, row.remuw, eQC, eRC]
    rcases row.oneHot.unsignedWord with h | h
    · rw [h]; ring
    · obtain ⟨q2, q3⟩ := quotComp_hi_unsignedW B C h
      obtain ⟨r2, r3⟩ := remComp_hi_unsignedW B C h
      simp only [q2, q3, r2, r3]; ring
  case e54 | e64 | e76 | e86 =>
    simp only [circuit_norm, row.divw, row.remw, eQC, eRC, row.quotMsb, row.remMsb]
    rcases row.oneHot.signedWord with h | h
    · rw [h]; ring
    · obtain ⟨q2, q3⟩ := quotComp_hi_signedW B C row.oneHot h
      obtain ⟨r2, r3⟩ := remComp_hi_signedW B C row.oneHot h
      simp only [q2, q3, r2, r3]; ring
  case e57 | e67 | e79 | e89 =>
    simp only [circuit_norm, row.divw, row.remw, row.divuw, row.remuw, eQ, eR, row.quotMsb, row.remMsb]
    rcases row.oneHot.word with h | h
    · rw [h]; ring
    · obtain ⟨q2, q3⟩ := quotient_hi_word B C row.oneHot h
      obtain ⟨r2, r3⟩ := remainder_hi_word B C row.oneHot h
      simp only [q2, q3, r2, r3]; ring
  case e59 | e69 | e81 | e91 =>
    simp only [circuit_norm, row.div, row.divu, row.rem, row.remu, eQC, eQ, eRC, eR]
    rw [show F[1] + F[3] + F[0] + F[2] = F[0] + F[1] + F[2] + F[3] by ac_rfl]
    rcases row.oneHot.full with h | h
    · rw [h]; ring
    · obtain ⟨q2, q3⟩ := quotComp_hi_64 B C row.oneHot h
      obtain ⟨r2, r3⟩ := remComp_hi_64 B C row.oneHot h
      simp only [q2, q3, r2, r3]; ring
  case e96 =>
    simp only [circuit_norm, row.overflow, row.overflowB, row.overflowC, row.div, row.rem, row.divw, row.remw, populateIsOverflow]; ring
  case e99 | e103 => simp only [circuit_norm, row.bNegRegular, row.bPosRegular, row.bNeg, row.overflow]; ring
  case e105 | e109 | e113 | e117 =>
    simp only [circuit_norm, row.overflow, eQ, eB]
    rcases hovb with h | h
    · rw [h]; ring
    · rw [(hOvWB h).1]; ring
  case e107 | e111 | e115 | e119 =>
    simp only [circuit_norm, row.overflow, eR]
    rcases hovb with h | h
    · rw [h]; ring
    · rw [(hOvWB h).2]; simp

private theorem PopulatedRow.division_complete :
    ∀ e ∈ divisionAsserts colsV, Expression.eval env e = 0 := by
  have eB := eval_getElem row.b
  have eC := eval_getElem row.c
  have eQ := eval_getElem row.quotient
  have eR := eval_getElem row.remainder
  have eRC := eval_getElem row.remainderComp
  have eA := eval_getElem row.a
  have eABSC := eval_getElem row.absC
  have eABSR := eval_getElem row.absRem
  have eCTQ := eval_getElem row.product
  have eCARRY := eval_getElem row.carry
  have eCNEGV := eval_getElem row.cNegWord
  have eRNEGV := eval_getElem row.remNegWord
  have hclass := flagClassTrichotomy row.oneHot
  have hsig := sig_bool_of_class hclass
  have hcn := populateCNeg_bool row.cU64 hsig
  have hrn := populateRemNeg_bool B C hsig
  have hisc0 := isC0_result_bool C F
  -- the carry-chain Euclidean identity holds OFF the overflow row; the bullets' `(is_overflow−1)`
  -- gate covers the overflow row. On a signed class the `hnotmin` side-condition is discharged by
  -- the forward-overflow lemmas (an overflow operand pair would force `is_overflow = 1`).
  have hEU : populateIsOverflow ir B C F = 1 ∨ EuclidLimbEqs B C F := by
    by_cases hov : populateIsOverflow ir B C F = 1
    · exact Or.inl hov
    · refine Or.inr ?_
      rcases row.oneHot.arithmetic with ⟨hcl, h4, h5, h6, h7⟩ | ⟨hcl, h0, h2, h6, h7⟩ |
          ⟨hcl, h0, h2, h4, h5⟩ | ⟨h0, h2, h4, h5, h6, h7⟩
      · refine euclid_limbs_s64 row.bU64 (by simp [h4, h5]) (by simp [h6, h7]) hcl ?_
        rintro ⟨hBm, hCm⟩
        apply hov
        rw [row.signedReal (by rw [h4, h5]; linear_combination hcl)]
        exact overflow_one_of_s64 row.bU64 row.cU64 (by rw [h4, h5, h6, h7]; ring)
          (by rw [h4, h5]; linear_combination hcl) hBm hCm
      · refine euclid_limbs_sW row.bU64 row.cU64 hcl (by simp [h6, h7]) (by simp [h0, h2]) ?_
        rintro ⟨hBm, hCm⟩
        apply hov
        rw [row.signedReal (by rw [h0, h2]; linear_combination hcl)]
        exact overflow_one_of_sW row.bU64 row.cU64 (by rw [h6, h7]; linear_combination hcl)
          (by rw [h0, h2]; linear_combination hcl) hBm hCm
      · exact euclid_limbs_uW row.bU64 row.cU64 (by simp [h4, h5]) hcl (by simp [h0, h2])
      · exact euclid_limbs_u64 row.bU64 (by simp [h4, h5]) (by simp [h6, h7]) (by simp [h0, h2])
  simp only [divisionAsserts, List.forall_mem_cons]
  refine ⟨?e154, ?e157, ?e160, ?e163, ?e167, ?e171, ?e175, ?e179, ?e184, ?e189, ?e194, ?e199, ?e204,
    ?e209, ?e214, ?e219, ?e225, ?e228, ?e230, ?e232, ?e234, ?e236, ?e238, ?e240, ?e242, ?e244, ?e247,
    ?e250, ?e253, ?e256, ?e259, ?e262, ?e265, ?e268, ?e270, ?e272, ?e274, ?e276, ?e278, ?e280, ?e282,
    ?e284, ?e286, ?e288⟩
  case e154 =>
    rcases hEU with hov | heu
    · simp only [circuit_norm, row.overflow, hov]; ring
    · obtain ⟨c1, _, _, _, _, _, _, _⟩ := heu
      simp only [circuit_norm, eB, eCTQ, eRC, eCARRY, c1]; ring
  case e157 =>
    rcases hEU with hov | heu
    · simp only [circuit_norm, row.overflow, hov]; ring
    · obtain ⟨_, c2, _, _, _, _, _, _⟩ := heu
      simp only [circuit_norm, eB, eCTQ, eRC, eCARRY, c2]; ring
  case e160 =>
    rcases hEU with hov | heu
    · simp only [circuit_norm, row.overflow, hov]; ring
    · obtain ⟨_, _, c3, _, _, _, _, _⟩ := heu
      simp only [circuit_norm, eB, eCTQ, eRC, eCARRY, c3]; ring
  case e163 =>
    rcases hEU with hov | heu
    · simp only [circuit_norm, row.overflow, hov]; ring
    · obtain ⟨_, _, _, c4, _, _, _, _⟩ := heu
      simp only [circuit_norm, eB, eCTQ, eRC, eCARRY, c4]; ring
  case e167 =>
    rcases hEU with hov | heu
    · simp only [circuit_norm, row.overflow, hov]; ring
    · obtain ⟨_, _, _, _, c5, _, _, _⟩ := heu
      simp only [circuit_norm, row.bNeg, row.remNeg, eCTQ, eCARRY]
      push_cast at c5; rw [c5]; ring
  case e171 =>
    rcases hEU with hov | heu
    · simp only [circuit_norm, row.overflow, hov]; ring
    · obtain ⟨_, _, _, _, _, c6, _, _⟩ := heu
      simp only [circuit_norm, row.bNeg, row.remNeg, eCTQ, eCARRY]
      push_cast at c6; rw [c6]; ring
  case e175 =>
    rcases hEU with hov | heu
    · simp only [circuit_norm, row.overflow, hov]; ring
    · obtain ⟨_, _, _, _, _, _, c7, _⟩ := heu
      simp only [circuit_norm, row.bNeg, row.remNeg, eCTQ, eCARRY]
      push_cast at c7; rw [c7]; ring
  case e179 =>
    rcases hEU with hov | heu
    · simp only [circuit_norm, row.overflow, hov]; ring
    · obtain ⟨_, _, _, _, _, _, _, c8⟩ := heu
      simp only [circuit_norm, row.bNeg, row.remNeg, eCTQ, eCARRY]
      push_cast at c8; rw [c8]; ring
  case e184 | e194 | e204 | e214 =>
    simp only [circuit_norm, row.div, row.divu, row.divw, row.divuw, eQ, eA]
    rcases row.oneHot.divGate with h | h
    · rw [h]; ring
    · rw [populateA_div B C (by linear_combination h)]; ring
  case e189 | e199 | e209 | e219 =>
    simp only [circuit_norm, row.rem, row.remu, row.remw, row.remuw, eR, eA]
    rcases row.oneHot.remGate with h | h
    · rw [h]; ring
    · rw [populateA_rem B C row.oneHot (by linear_combination h)]; ring
  case e225 =>
    simp only [circuit_norm, row.remNeg, row.bNeg]
    linear_combination remNeg_mul_bNeg_sub_one (C := C) row.bU64 hclass
  case e228 =>
    simp only [circuit_norm, eR, row.remNeg, row.bNeg]
    linear_combination rem_nonzero_nonneg_imp_bNonneg row.bU64 hclass
  case e230 | e232 | e234 | e236 =>
    simp only [circuit_norm, row.zeroC, eQ]
    rcases hisc0 with h | h
    · rw [h]; ring
    · simp only [h, isC0_one_quotient (B := B) row.cU64 h]; ring
  case e238 | e240 | e242 | e244 =>
    simp only [circuit_norm, row.zeroC, eRC, eB]
    rcases hisc0 with h | h
    · rw [h]; ring
    · rw [h, isC0_one_remComp row.bU64 row.cU64 row.oneHot h]; ring
  case e247 | e253 | e259 | e265 =>
    simp only [circuit_norm, row.cNeg, eC, eABSC]
    rcases hcn with h | h
    · rw [absC_eq_of_not_neg row.cU64 hclass h, h]; ring
    · rw [h]; ring
  case e250 | e256 | e262 | e268 =>
    simp only [circuit_norm, row.remNeg, eRC, eABSR]
    rcases hrn with h | h
    · rw [absRem_eq_of_not_neg hclass h, h]; ring
    · rw [h]; ring
  case e270 | e272 | e274 | e276 =>
    simp only [circuit_norm, row.absCEvent, eCNEGV, wCnegWitness]
    split_ifs with h
    · simp [wCneg_value_zero row.cU64 hclass h]
    · simp
  case e278 | e280 | e282 | e284 =>
    simp only [circuit_norm, row.absRemEvent, eRNEGV, wRnegWitness]
    split_ifs with h
    · simp [wRneg_value_zero hclass h]
    · simp
  case e286 | e288 => simp only [circuit_norm, row.absCEvent, row.absRemEvent, row.cNeg, row.remNeg, row.isReal]; ring

private theorem PopulatedRow.check_complete :
    ∀ e ∈ checkAsserts colsV, Expression.eval env e = 0 := by
  have eABSC := eval_getElem row.absC
  have eMAX := eval_getElem row.maxAbsCOrOne
  have eCARRY := eval_getElem row.carry
  have hclass := flagClassTrichotomy row.oneHot
  have hsig := sig_bool_of_class hclass
  have hcb := populateCarry_bool B C hsig
  have hbn := populateBNeg_bool row.bU64 hsig
  have hcn := populateCNeg_bool row.cU64 hsig
  have hrn := populateRemNeg_bool B C hsig
  have hovb := populateIsOverflow_bool ir B C hsig
  have hltgate := ltGate_bool C F row.realBit
  simp only [checkAsserts, List.forall_mem_cons]
  refine ⟨?e299, ?e300, ?e301, ?e302, ?e305, ?e307, ?e309, ?e311, ?e313, ?e315, ?e317, ?e319, ?e321,
    ?e323, ?e325, ?e327, ?e329, ?e331, ?e333, ?e335, ?e337, ?e339, ?e341, ?e343, ?e345, ?e347, ?e349,
    ?e351, ?e353, ?e355, ?e357, ?e359, ?e367, ?eopa0⟩
  case e299 =>
    simp only [circuit_norm, eMAX, row.zeroC, eABSC]
    rw [maxAbs_limb0 row.cU64 F]; ring
  case e300 =>
    simp only [circuit_norm, eMAX, row.zeroC, eABSC]
    rw [maxAbs_limbk row.cU64 F 1 (by norm_num) (by norm_num)]; ring
  case e301 =>
    simp only [circuit_norm, eMAX, row.zeroC, eABSC]
    rw [maxAbs_limbk row.cU64 F 2 (by norm_num) (by norm_num)]; ring
  case e302 =>
    simp only [circuit_norm, eMAX, row.zeroC, eABSC]
    rw [maxAbs_limbk row.cU64 F 3 (by norm_num) (by norm_num)]; ring
  case e305 => simp only [circuit_norm, row.zeroC, row.isReal, row.remainderCheck, ltGate]; ring
  case e307 =>
    simp only [circuit_norm, row.remainderCheck, row.ltBit]
    rcases hltgate with h | h
    · rw [h]; ring
    · rw [h, ltBit_one_of_gate row.cU64 row.oneHot h]; ring
  case e309 =>
    simp only [circuit_norm, eCARRY]; rcases hcb 0 (by norm_num) with h | h <;> rw [h] <;> ring
  case e311 =>
    simp only [circuit_norm, eCARRY]; rcases hcb 1 (by norm_num) with h | h <;> rw [h] <;> ring
  case e313 =>
    simp only [circuit_norm, eCARRY]; rcases hcb 2 (by norm_num) with h | h <;> rw [h] <;> ring
  case e315 =>
    simp only [circuit_norm, eCARRY]; rcases hcb 3 (by norm_num) with h | h <;> rw [h] <;> ring
  case e317 =>
    simp only [circuit_norm, eCARRY]; rcases hcb 4 (by norm_num) with h | h <;> rw [h] <;> ring
  case e319 =>
    simp only [circuit_norm, eCARRY]; rcases hcb 5 (by norm_num) with h | h <;> rw [h] <;> ring
  case e321 =>
    simp only [circuit_norm, eCARRY]; rcases hcb 6 (by norm_num) with h | h <;> rw [h] <;> ring
  case e323 =>
    simp only [circuit_norm, eCARRY]; rcases hcb 7 (by norm_num) with h | h <;> rw [h] <;> ring
  case e325 =>
    simp only [circuit_norm, row.div]
    exact IsBool.iff_mul_sub_one.mp (row.oneHot.bit 0)
  case e327 =>
    simp only [circuit_norm, row.divu]
    exact IsBool.iff_mul_sub_one.mp (row.oneHot.bit 1)
  case e329 =>
    simp only [circuit_norm, row.rem]
    exact IsBool.iff_mul_sub_one.mp (row.oneHot.bit 2)
  case e331 =>
    simp only [circuit_norm, row.remu]
    exact IsBool.iff_mul_sub_one.mp (row.oneHot.bit 3)
  case e333 =>
    simp only [circuit_norm, row.divw]
    exact IsBool.iff_mul_sub_one.mp (row.oneHot.bit 4)
  case e335 =>
    simp only [circuit_norm, row.remw]
    exact IsBool.iff_mul_sub_one.mp (row.oneHot.bit 5)
  case e337 =>
    simp only [circuit_norm, row.divuw]
    exact IsBool.iff_mul_sub_one.mp (row.oneHot.bit 6)
  case e339 =>
    simp only [circuit_norm, row.remuw]
    exact IsBool.iff_mul_sub_one.mp (row.oneHot.bit 7)
  case e341 =>
    simp only [circuit_norm, row.overflow]
    exact IsBool.iff_mul_sub_one.mp (hovb)
  case e343 =>
    simp only [circuit_norm, row.realNotWord]
    exact IsBool.iff_mul_sub_one.mp (row.oneHot.realNotWord row.realBit)
  case e345 =>
    simp only [circuit_norm, row.bNeg]
    exact IsBool.iff_mul_sub_one.mp (hbn)
  case e347 =>
    simp only [circuit_norm, row.bNegRegular]
    exact IsBool.iff_mul_sub_one.mp (IsBool.and_is_bool hbn (IsBool.one_sub hovb))
  case e349 =>
    simp only [circuit_norm, row.bPosRegular]
    exact IsBool.iff_mul_sub_one.mp (IsBool.and_is_bool (IsBool.one_sub hbn) (IsBool.one_sub hovb))
  case e351 =>
    simp only [circuit_norm, row.remNeg]
    exact IsBool.iff_mul_sub_one.mp (hrn)
  case e353 =>
    simp only [circuit_norm, row.cNeg]
    exact IsBool.iff_mul_sub_one.mp (hcn)
  case e355 =>
    simp only [circuit_norm, row.isReal]
    exact IsBool.iff_mul_sub_one.mp (row.realBit)
  case e357 =>
    simp only [circuit_norm, row.absCEvent]
    exact IsBool.iff_mul_sub_one.mp (IsBool.and_is_bool hcn row.realBit)
  case e359 =>
    simp only [circuit_norm, row.absRemEvent]
    exact IsBool.iff_mul_sub_one.mp (IsBool.and_is_bool hrn row.realBit)
  case e367 =>
    simp only [circuit_norm, row.div, row.divu, row.rem, row.remu, row.divw, row.remw, row.divuw, row.remuw]
    linear_combination -row.oneHot.field_sum
  case eopa0 => simp only [circuit_norm, row.opAZero]

/-- Each of the 121 expressions emitted after the subcircuits evaluates to zero. -/
theorem ownAsserts_complete :
    ∀ e ∈ ownAsserts colsV, Expression.eval env e = 0 := by
  rw [ownAsserts, List.forall_mem_append, List.forall_mem_append]
  exact ⟨⟨row.operand_complete, row.division_complete⟩, row.check_complete⟩

end SP1Clean.DivRemChip
