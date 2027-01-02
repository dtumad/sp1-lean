module

import SP1Clean.Proofs.Chips.DivRemChip.Extract
import SP1Clean.Proofs.Chips.DivRemChip.Soundness
public import SP1Clean.Proofs.Chips.DivRemChip.Defs

/-! # DivRem evidence shared across operand widths

The folded row contracts yield the same divisor cases, carry equations and sign gates
for both widths. The family proofs supply the word representation, multiplication
and overflow facts that depend on the selected opcode. -/

public section

namespace SP1Clean.DivRemChip

open SP1Clean.DivRemContract

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

omit [Fact (2 ^ 24 < p)] in
/-- Turn the signed-absolute-value row contract into its two semantic branches. The caller handles
the four raw limb equations once and supplies their compact positive/negative-gate consequences. -/
lemma signedAbsBehavior {x abs negValue : Word (ZMod p)} {neg event : ZMod p}
    (hneg : neg = if x.toBitVec64.msb then 1 else 0)
    (hpos : neg = 0 → abs = x) (hevent : event = neg)
    (hzero : event = 1 → negValue = #v[0, 0, 0, 0])
    (hadd : AddOperation.Spec ⟨x, abs, ⟨negValue⟩, event⟩) :
    (x.toBitVec64.msb = false → abs.toBitVec64 = x.toBitVec64) ∧
    (x.toBitVec64.msb = true → abs.toBitVec64 = -x.toBitVec64) := by
  constructor
  · intro hmsb
    rw [hpos (by rw [hneg, hmsb]; simp)]
  · intro hmsb
    have he : event = 1 := hevent.trans (by rw [hneg, hmsb]; simp)
    obtain ⟨_, hsum⟩ := hadd he
    have hz : Word.toBitVec64 (#v[0, 0, 0, 0] : Word (ZMod p)) = 0#64 := by
      norm_num [Word.toBitVec64, Word.toNat_def]
    rw [hzero he, hz] at hsum
    bv_omega

/-- Four genuine u16 limbs whose field sum is zero form the zero 64-bit word. This is the semantic
readout needed from DivRem's `E228` sign constraint. -/
private lemma toBitVec64_eq_zero_of_limb_sum_eq_zero {w : Word (ZMod p)} (hw : w.isU64)
    (hsum : w[0] + w[1] + w[2] + w[3] = 0) : w.toBitVec64 = 0#64 := by
  obtain ⟨h0, h1, h2, h3⟩ := Word.lt_cases_of_isU64 hw
  have hp : 2 ^ 24 < p := Fact.out
  have h01 : (w[0] + w[1]).val = w[0].val + w[1].val :=
    ZMod.val_add_of_lt (by omega)
  have h012 : (w[0] + w[1] + w[2]).val = w[0].val + w[1].val + w[2].val := by
    rw [ZMod.val_add_of_lt (by rw [h01]; omega), h01]
  have h0123 : (w[0] + w[1] + w[2] + w[3]).val =
      w[0].val + w[1].val + w[2].val + w[3].val := by
    rw [ZMod.val_add_of_lt (by rw [h012]; omega), h012]
  have hv := congrArg ZMod.val hsum
  rw [h0123, ZMod.val_zero] at hv
  apply BitVec.eq_of_toNat_eq
  rw [Word.toBitVec64_toNat hw, BitVec.toNat_zero, Word.toNat_def]
  omega

omit [Fact (2 ^ 24 < p)] in
/-- An active multiplication gate enforces equality of its two operands. -/
lemma eq_of_gate_eq_one {g x y : ZMod p} (hg : g = 1) (h : g * (x - y) = 0) : x = y := by
  rw [hg, one_mul, sub_eq_zero] at h
  exact h

omit [Fact (2 ^ 24 < p)] in
/-- With its sign flag cleared, an absolute-value witness copies all four limbs. -/
lemma abs_eq_of_nonneg {x abs : Word (ZMod p)} {neg : ZMod p} (hn : neg = 0)
    (p0 : (neg - (1 : ZMod p)) * (x[0] - abs[0]) = 0)
    (p1 : (neg - (1 : ZMod p)) * (x[1] - abs[1]) = 0)
    (p2 : (neg - (1 : ZMod p)) * (x[2] - abs[2]) = 0)
    (p3 : (neg - (1 : ZMod p)) * (x[3] - abs[3]) = 0) : abs = x := by
  apply Vector.ext; intro i hi; interval_cases i
  · rw [hn] at p0
    linear_combination p0
  · rw [hn] at p1
    linear_combination p1
  · rw [hn] at p2
    linear_combination p2
  · rw [hn] at p3
    linear_combination p3

omit [Fact (2 ^ 24 < p)] in
/-- The positive and negative branches of the absolute-value witness for either
the divisor or the computational remainder. -/
lemma signedAbs_of_asserts {x abs value : Word (ZMod p)} {neg event is_real : ZMod p}
    (hmsb : neg = if x.toBitVec64.msb then 1 else 0) (hir : is_real = 1)
    (p0 : (neg - (1 : ZMod p)) * (x[0] - abs[0]) = 0)
    (p1 : (neg - (1 : ZMod p)) * (x[1] - abs[1]) = 0)
    (p2 : (neg - (1 : ZMod p)) * (x[2] - abs[2]) = 0)
    (p3 : (neg - (1 : ZMod p)) * (x[3] - abs[3]) = 0)
    (hev : event - neg * is_real = 0)
    (v0 : event * ((0 : ZMod p) - value[0]) = 0) (v1 : event * ((0 : ZMod p) - value[1]) = 0)
    (v2 : event * ((0 : ZMod p) - value[2]) = 0) (v3 : event * ((0 : ZMod p) - value[3]) = 0)
    (hadd : AddOperation.Spec ⟨x, abs, ⟨value⟩, event⟩) :
    (x.toBitVec64.msb = false → abs.toBitVec64 = x.toBitVec64) ∧
    (x.toBitVec64.msb = true → abs.toBitVec64 = -x.toBitVec64) := by
  refine signedAbsBehavior hmsb ?_ ?_ ?_ hadd
  · exact fun hn => abs_eq_of_nonneg hn p0 p1 p2 p3
  · rw [hir] at hev; linear_combination hev
  · intro he
    apply Vector.ext; intro i hi; interval_cases i
    all_goals simp only [Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ]
    · rw [he] at v0
      linear_combination -v0
    · rw [he] at v1
      linear_combination -v1
    · rw [he] at v2
      linear_combination -v2
    · rw [he] at v3
      linear_combination -v3

omit [Fact (2 ^ 24 < p)] in
/-- The Euclidean remainder-magnitude bound `|remainder| < |c|`, read off the raw `E299…E307` row
equations on a nonzero divisor. `max(|c|, 1)` collapses to `|c|`, the range-check multiplicity is
`1`, and the `LtOperationUnsigned` comparison bit is therefore forced. -/
lemma absRemainder_lt_absC {cols : Columns (ZMod p)} (hir : cols.is_real = 1)
    (hcnz : ¬ (cols.c[0] = 0 ∧ cols.c[1] = 0 ∧ cols.c[2] = 0 ∧ cols.c[3] = 0))
    (hisZero : IsZeroWordOperation.Spec ⟨cols.c, cols.is_c_0, cols.is_real⟩)
    (hltSpec : LtOperationUnsigned.Spec ⟨cols.abs_remainder, cols.max_abs_c_or_1,
      cols.remainder_lt_operation, cols.remainder_check_multiplicity⟩)
    (e299 : cols.max_abs_c_or_1[0] -
      (cols.is_c_0.result * (1 : ZMod p) +
        ((1 : ZMod p) - cols.is_c_0.result) * cols.abs_c[0]) = 0)
    (e300 : cols.max_abs_c_or_1[1] - ((1 : ZMod p) - cols.is_c_0.result) * cols.abs_c[1] = 0)
    (e301 : cols.max_abs_c_or_1[2] - ((1 : ZMod p) - cols.is_c_0.result) * cols.abs_c[2] = 0)
    (e302 : cols.max_abs_c_or_1[3] - ((1 : ZMod p) - cols.is_c_0.result) * cols.abs_c[3] = 0)
    (e305 : ((1 : ZMod p) - cols.is_c_0.result) * cols.is_real -
      cols.remainder_check_multiplicity = 0)
    (e307 : cols.remainder_check_multiplicity *
      ((1 : ZMod p) - cols.remainder_lt_operation.u16_compare_operation.bit) = 0) :
    cols.abs_remainder.toNat < cols.abs_c.toNat := by
  have hzeroResult := IsZeroWordOperation.result_semantic hisZero hir
  rw [ite_eq_right hcnz] at hzeroResult
  have hrcm : cols.remainder_check_multiplicity = 1 := by
    rw [hzeroResult, hir] at e305; linear_combination -e305
  have hmax0 : cols.max_abs_c_or_1[0] = cols.abs_c[0] := by
    rw [hzeroResult] at e299; linear_combination e299
  have hmax1 : cols.max_abs_c_or_1[1] = cols.abs_c[1] := by
    rw [hzeroResult] at e300; linear_combination e300
  have hmax2 : cols.max_abs_c_or_1[2] = cols.abs_c[2] := by
    rw [hzeroResult] at e301; linear_combination e301
  have hmax3 : cols.max_abs_c_or_1[3] = cols.abs_c[3] := by
    rw [hzeroResult] at e302; linear_combination e302
  have hmaxEq : cols.max_abs_c_or_1 = cols.abs_c := by
    apply Vector.ext; intro i hi; interval_cases i <;> assumption
  have hbit := (LtOperationUnsigned.result_semantic hltSpec hrcm).1
  have hbit1 : cols.remainder_lt_operation.u16_compare_operation.bit = 1 := by
    rw [hrcm] at e307; linear_combination -e307
  rw [hbit1] at hbit
  have hcmpMax : cols.abs_remainder.toNat < cols.max_abs_c_or_1.toNat := by
    by_contra hnot
    rw [ite_eq_right hnot] at hbit
    exact one_ne_zero hbit
  simpa [hmaxEq] using hcmpMax

/-- The two remainder-sign gates `E225`/`E228` in the form `sign_conditions` consumes, read off the
raw row equations together with the `E345`/`E351` booleanness constraints. -/
lemma signGates_of_asserts {cols : Columns (ZMod p)} (hremU : Word.isU64 cols.remainder)
    (hrcEq : cols.remainder_comp = cols.remainder)
    (e225 : cols.rem_neg * (cols.b_neg - 1) = 0)
    (e228 : ((0 : ZMod p) + cols.remainder[0] + cols.remainder[1] + cols.remainder[2] +
      cols.remainder[3]) * (((1 : ZMod p) - cols.rem_neg) * cols.b_neg) = 0)
    (e345 : cols.b_neg * (cols.b_neg - 1) = 0)
    (e351 : cols.rem_neg * (cols.rem_neg - 1) = 0) :
    (cols.rem_neg = 0 ∨ cols.b_neg = 1) ∧
    (Word.toBitVec64 cols.remainder_comp = 0#64 ∨ cols.rem_neg = 1 ∨ cols.b_neg = 0) := by
  have hbnegBin := bool_of_mul_pred e345
  have hrnegBin := bool_of_mul_pred e351
  constructor
  · rcases hrnegBin with hr0 | hr1
    · exact Or.inl hr0
    · rcases hbnegBin with hb0 | hb1
      · rw [hr1, hb0] at e225
        norm_num at e225
      · exact Or.inr hb1
  · have hE228 : Word.toBitVec64 cols.remainder = 0#64 ∨
        cols.rem_neg = 1 ∨ cols.b_neg = 0 := by
      rcases hrnegBin with hr0 | hr1
      · rcases hbnegBin with hb0 | hb1
        · exact Or.inr (Or.inr hb0)
        · apply Or.inl
          apply toBitVec64_eq_zero_of_limb_sum_eq_zero hremU
          rw [hr0, hb1] at e228; linear_combination e228
      · exact Or.inr (Or.inl hr1)
    simpa [hrcEq] using hE228

omit [Fact (2 ^ 24 < p)] in
/-- Split the row at the circuit's assertion boundaries. Each proof can then
unfold just the groups it needs without exposing the rest of the row. -/
lemma ownAssertionGroups {cols : Columns (ZMod p)} (hown : DivRemCore.OwnAssertsHold cols) :
    (∀ x ∈ operandAsserts cols, x = 0) ∧
    (∀ x ∈ divisionAsserts cols, x = 0) ∧
    (∀ x ∈ checkAsserts cols, x = 0) := by
  simp only [DivRemCore.OwnAssertsHold, ownAsserts, List.forall_mem_append] at hown
  exact ⟨hown.1.1, hown.1.2, hown.2⟩

/-- A zero divisor selects the architectural all-ones quotient and copies the dividend
to the computational remainder. Otherwise the comparison bounds the absolute remainder. -/
lemma divisorCases {cols : Columns (ZMod p)} (hir : cols.is_real = 1)
    (hown : DivRemCore.OwnAssertsHold cols)
    (hcompare : DivRemCompare.CompareSpec (DivRemCompare.Inputs.ofCols cols)) :
    (cols.c.toNat = 0 → cols.quotient.toNat = 2 ^ 64 - 1 ∧ cols.remainder_comp = cols.b) ∧
    (cols.c.toNat ≠ 0 → cols.abs_remainder.toNat < cols.abs_c.toNat) := by
  obtain ⟨_, division, checks⟩ := ownAssertionGroups hown
  simp only [divisionAsserts, List.forall_mem_cons] at division
  project_assertions division into
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, e230, e232, e234, e236, e238, e240,
      e242, e244, _
  simp only [checkAsserts, List.forall_mem_cons] at checks
  project_assertions checks into
      e299, e300, e301, e302, e305, e307, _
  simp only [DivRemCompare.CompareSpec, DivRemCompare.Inputs.ofCols] at hcompare
  project_assertions hcompare into
      _, _, _, _, hisZero, _, _, hltSpec, _
  constructor
  · intro hcZero
    have hzeroResult := IsZeroWordOperation.result_semantic hisZero hir
    rw [Word.toNat_def] at hcZero
    have hcz0 : cols.c[0] = 0 := (ZMod.val_eq_zero _).mp (by omega)
    have hcz1 : cols.c[1] = 0 := (ZMod.val_eq_zero _).mp (by omega)
    have hcz2 : cols.c[2] = 0 := (ZMod.val_eq_zero _).mp (by omega)
    have hcz3 : cols.c[3] = 0 := (ZMod.val_eq_zero _).mp (by omega)
    rw [ite_eq_left ⟨hcz0, hcz1, hcz2, hcz3⟩] at hzeroResult
    have hq0 : cols.quotient[0] = 65535 := eq_of_gate_eq_one hzeroResult e230
    have hq1 : cols.quotient[1] = 65535 := eq_of_gate_eq_one hzeroResult e232
    have hq2 : cols.quotient[2] = 65535 := eq_of_gate_eq_one hzeroResult e234
    have hq3 : cols.quotient[3] = 65535 := eq_of_gate_eq_one hzeroResult e236
    have hqNat : cols.quotient.toNat = 2 ^ 64 - 1 := by
      rw [Word.toNat_def, hq0, hq1, hq2, hq3]
      simp only [val_65535_zmod_p]
      norm_num
    have hr0 : cols.remainder_comp[0] = cols.b[0] := eq_of_gate_eq_one hzeroResult e238
    have hr1 : cols.remainder_comp[1] = cols.b[1] := eq_of_gate_eq_one hzeroResult e240
    have hr2 : cols.remainder_comp[2] = cols.b[2] := eq_of_gate_eq_one hzeroResult e242
    have hr3 : cols.remainder_comp[3] = cols.b[3] := eq_of_gate_eq_one hzeroResult e244
    have hrEqB : cols.remainder_comp = cols.b := by
      apply Vector.ext; intro i hi; interval_cases i <;> assumption
    exact ⟨hqNat, hrEqB⟩
  · intro hcZero
    have hcnz : ¬ (cols.c[0] = 0 ∧ cols.c[1] = 0 ∧ cols.c[2] = 0 ∧ cols.c[3] = 0) := by
      rintro ⟨z0, z1, z2, z3⟩
      apply hcZero
      rw [Word.toNat_def, z0, z1, z2, z3]
      simp
    exact absRemainder_lt_absC hir hcnz hisZero hltSpec
      e299 e300 e301 e302 e305 e307

omit [Fact (2 ^ 24 < p)] in
/-- Full-width instructions preserve both operands and the complete computational outputs. -/
lemma fullWidthWords {input : Inputs (ZMod p)} {cols : Columns (ZMod p)}
    (hown : DivRemCore.OwnAssertsHold cols) (hadapter : cols.adapter = input.adapter)
    (hword : cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw = 0)
    (h64 : cols.is_divu + cols.is_remu + cols.is_div + cols.is_rem = 1) :
    cols.b = input.op_b_val ∧ cols.c = input.op_c_val ∧
    cols.quotient_comp = cols.quotient ∧ cols.remainder_comp = cols.remainder := by
  obtain ⟨operands, _, _⟩ := ownAssertionGroups hown
  simp only [operandAsserts, List.forall_mem_cons] at operands
  project_assertions operands into
      _, _, _, _, e20, e21, e22, e23, e29, e35, e41, e47,
      e48, e49, _, _, _, e59, _, _, _, e69, e70, e71,
      _, _, _, e81, _, _, _, e91, _
  rw [hadapter] at e20 e21 e22 e23 e29 e35 e41 e47
  have hb0 : cols.b[0] = input.op_b_val[0] := (sub_eq_zero.mp e20).symm
  have hb1 : cols.b[1] = input.op_b_val[1] := (sub_eq_zero.mp e22).symm
  have hb2 : cols.b[2] = input.op_b_val[2] := by
    rw [hword] at e29; linear_combination e29
  have hb3 : cols.b[3] = input.op_b_val[3] := by
    rw [hword] at e41; linear_combination e41
  have hc0 : cols.c[0] = input.op_c_val[0] := (sub_eq_zero.mp e21).symm
  have hc1 : cols.c[1] = input.op_c_val[1] := (sub_eq_zero.mp e23).symm
  have hc2 : cols.c[2] = input.op_c_val[2] := by
    rw [hword] at e35; linear_combination e35
  have hc3 : cols.c[3] = input.op_c_val[3] := by
    rw [hword] at e47; linear_combination e47
  have hbEq : cols.b = input.op_b_val := by
    apply Vector.ext; intro i hi; interval_cases i <;> assumption
  have hcEq : cols.c = input.op_c_val := by
    apply Vector.ext; intro i hi; interval_cases i <;> assumption
  refine ⟨hbEq, hcEq, ?_, ?_⟩
  · apply Vector.ext
    intro i hi
    interval_cases i
    · exact sub_eq_zero.mp e48
    · exact sub_eq_zero.mp e49
    · exact eq_of_gate_eq_one h64 e59
    · exact eq_of_gate_eq_one h64 e69
  · apply Vector.ext
    intro i hi
    interval_cases i
    · exact sub_eq_zero.mp e70
    · exact sub_eq_zero.mp e71
    · exact eq_of_gate_eq_one h64 e81
    · exact eq_of_gate_eq_one h64 e91

omit [Fact (2 ^ 24 < p)] in
/-- On a non-overflow row, the low four limbs add the computational remainder to
the product with binary carries. Word and full-width opcodes use this same chain. -/
lemma lowCarryChain {cols : Columns (ZMod p)}
    (hown : DivRemCore.OwnAssertsHold cols) (hov : cols.is_overflow = 0) :
    (cols.carry[0] = 0 ∨ cols.carry[0] = 1) ∧ (cols.carry[1] = 0 ∨ cols.carry[1] = 1) ∧
    (cols.carry[2] = 0 ∨ cols.carry[2] = 1) ∧ (cols.carry[3] = 0 ∨ cols.carry[3] = 1) ∧
    cols.c_times_quotient[0] + cols.remainder_comp[0] = cols.b[0] + cols.carry[0] * 65536 ∧
    cols.c_times_quotient[1] + cols.remainder_comp[1] + cols.carry[0] =
      cols.b[1] + cols.carry[1] * 65536 ∧
    cols.c_times_quotient[2] + cols.remainder_comp[2] + cols.carry[1] =
      cols.b[2] + cols.carry[2] * 65536 ∧
    cols.c_times_quotient[3] + cols.remainder_comp[3] + cols.carry[2] =
      cols.b[3] + cols.carry[3] * 65536 := by
  obtain ⟨_, division, checks⟩ := ownAssertionGroups hown
  simp only [divisionAsserts, List.forall_mem_cons] at division
  project_assertions division into
      e154, e157, e160, e163, _
  simp only [checkAsserts, List.forall_mem_cons] at checks
  project_assertions checks into
      _, _, _, _, _, _, e309, e311, e313, e315, _
  refine ⟨bool_of_mul_pred e309, bool_of_mul_pred e311, bool_of_mul_pred e313,
    bool_of_mul_pred e315, ?_, ?_, ?_, ?_⟩
  · rw [hov] at e154; linear_combination e154
  · rw [hov] at e157; linear_combination e157
  · rw [hov] at e160; linear_combination e160
  · rw [hov] at e163; linear_combination e163

/-- Convert the signed magnitude comparison and sign gates into the normal
Euclidean remainder conditions on the computational words. -/
lemma signedRemainder {cols : Columns (ZMod p)} (hir : cols.is_real = 1)
    (hown : DivRemCore.OwnAssertsHold cols)
    (hcompare : DivRemCompare.CompareSpec (DivRemCompare.Inputs.ofCols cols))
    (hremU : Word.isU64 cols.remainder) (hrcEq : cols.remainder_comp = cols.remainder)
    (habsCU : Word.isU64 cols.abs_c) (habsRU : Word.isU64 cols.abs_remainder)
    (hcU : Word.isU64 cols.c) (hcZero : cols.c.toNat ≠ 0)
    (hcmp : cols.abs_remainder.toNat < cols.abs_c.toNat)
    (hbnegBit : cols.b_neg = if cols.b.toBitVec64.msb then 1 else 0)
    (hcnegBit : cols.c_neg = if cols.c.toBitVec64.msb then 1 else 0)
    (hrnegBit : cols.rem_neg = if cols.remainder_comp.toBitVec64.msb then 1 else 0)
    (hid : cols.b.toBitVec64.toInt =
      cols.quotient_comp.toBitVec64.toInt * cols.c.toBitVec64.toInt +
        cols.remainder_comp.toBitVec64.toInt) :
    cols.c.toBitVec64 ≠ 0#64 ∧
    cols.b.toBitVec64.toInt = cols.c.toBitVec64.toInt * cols.quotient_comp.toBitVec64.toInt +
      cols.remainder_comp.toBitVec64.toInt ∧
    cols.remainder_comp.toBitVec64.toInt.natAbs < cols.c.toBitVec64.toInt.natAbs ∧
    (0 ≤ cols.b.toBitVec64.toInt → 0 ≤ cols.remainder_comp.toBitVec64.toInt) ∧
    (cols.b.toBitVec64.toInt ≤ 0 → cols.remainder_comp.toBitVec64.toInt ≤ 0) := by
  obtain ⟨_, division, checks⟩ := ownAssertionGroups hown
  simp only [divisionAsserts, List.forall_mem_cons] at division
  project_assertions division into
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, e225, e228, _, _, _, _, _, _,
      _, _, e247, e250, e253, e256, e259, e262, e265, e268, e270, e272,
      e274, e276, e278, e280, e282, e284, e286, e288, _
  simp only [checkAsserts, List.forall_mem_cons] at checks
  project_assertions checks into
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      e345, _, _, e351, _
  simp only [DivRemCompare.CompareSpec, DivRemCompare.Inputs.ofCols] at hcompare
  project_assertions hcompare into
      _, _, _, _, _, haddC, haddR, _
  obtain ⟨hcAbsPos, hcAbsNeg⟩ :=
    signedAbs_of_asserts hcnegBit hir e247 e253 e259 e265 e286 e270 e272 e274 e276 haddC
  obtain ⟨hrAbsPos, hrAbsNeg⟩ :=
    signedAbs_of_asserts hrnegBit hir e250 e256 e262 e268 e288 e278 e280 e282 e284 haddR
  have hlt := hlt_signed_of_abs habsRU habsCU hrAbsPos hrAbsNeg hcAbsPos hcAbsNeg hcmp
  have hcBVNe : Word.toBitVec64 cols.c ≠ 0#64 := by
    intro hzero
    apply hcZero
    have hnat := congrArg BitVec.toNat hzero
    simpa [Word.toBitVec64_toNat hcU] using hnat
  obtain ⟨hE225, hE228Comp⟩ := signGates_of_asserts hremU hrcEq e225 e228 e345 e351
  have hidentity : (Word.toBitVec64 cols.b).toInt =
      (Word.toBitVec64 cols.c).toInt * (Word.toBitVec64 cols.quotient_comp).toInt +
        (Word.toBitVec64 cols.remainder_comp).toInt := by
    rw [hid, mul_comm]
  obtain ⟨hsgnPos, hsgnNeg⟩ := sign_conditions hbnegBit hrnegBit hE225 hE228Comp
    hcBVNe hidentity hlt
  exact ⟨hcBVNe, hidentity, hlt, hsgnPos, hsgnNeg⟩

omit [Fact (2 ^ 24 < p)] in
/-- The overflow gate enforces the same architectural outputs for both signed widths. -/
lemma overflowOutputs {cols : Columns (ZMod p)} (hown : DivRemCore.OwnAssertsHold cols)
    (hov : cols.is_overflow = 1) (hsigned : cols.is_div + cols.is_rem +
      cols.is_divw + cols.is_remw = 1) :
    cols.is_overflow_b.is_diff_zero.result * cols.is_overflow_c.is_diff_zero.result = 1 ∧
    cols.quotient = cols.b ∧ cols.remainder = #v[0, 0, 0, 0] := by
  obtain ⟨operands, _, _⟩ := ownAssertionGroups hown
  simp only [operandAsserts, List.forall_mem_cons] at operands
  project_assertions operands into
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, e96, _, _, e105,
      e107, e109, e111, e113, e115, e117, e119, _
  have hovProduct : cols.is_overflow_b.is_diff_zero.result *
      cols.is_overflow_c.is_diff_zero.result = 1 := by
    rw [hov, hsigned] at e96; linear_combination -e96
  have hq0 : cols.quotient[0] = cols.b[0] := eq_of_gate_eq_one hov e105
  have hq1 : cols.quotient[1] = cols.b[1] := eq_of_gate_eq_one hov e109
  have hq2 : cols.quotient[2] = cols.b[2] := eq_of_gate_eq_one hov e113
  have hq3 : cols.quotient[3] = cols.b[3] := eq_of_gate_eq_one hov e117
  have hqEqB : cols.quotient = cols.b := by
    apply Vector.ext; intro i hi; interval_cases i <;> assumption
  have hr0 : cols.remainder[0] = 0 := eq_of_gate_eq_one hov e107
  have hr1 : cols.remainder[1] = 0 := eq_of_gate_eq_one hov e111
  have hr2 : cols.remainder[2] = 0 := eq_of_gate_eq_one hov e115
  have hr3 : cols.remainder[3] = 0 := eq_of_gate_eq_one hov e119
  have hrEqZero : cols.remainder = #v[0, 0, 0, 0] := by
    apply Vector.ext; intro i hi; interval_cases i <;> assumption
  exact ⟨hovProduct, hqEqB, hrEqZero⟩

/-- In both word families the architectural outputs sign-extend bit 31, even when
the arithmetic itself uses zero extension. -/
lemma wordOutputs {cols : Columns (ZMod p)} (hown : DivRemCore.OwnAssertsHold cols)
    (hcompare : DivRemCompare.CompareSpec (DivRemCompare.Inputs.ofCols cols))
    (hword : cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw = 1)
    (hquotU : Word.isU64 cols.quotient) (hremU : Word.isU64 cols.remainder)
    (hqcU : Word.isU64 cols.quotient_comp) (hrcU : Word.isU64 cols.remainder_comp) :
    cols.quotient.toBitVec64 = BitVec.signExtend 64
      (BitVec.extractLsb 31 0 cols.quotient_comp.toBitVec64) ∧
    cols.remainder.toBitVec64 = BitVec.signExtend 64
      (BitVec.extractLsb 31 0 cols.remainder_comp.toBitVec64) := by
  obtain ⟨operands, _, _⟩ := ownAssertionGroups hown
  simp only [operandAsserts, List.forall_mem_cons] at operands
  project_assertions operands into
      _, _, _, _, _, _, _, _, _, _, _, _,
      e48, e49, _, _, e57, _, _, _, e67, _, e70, e71,
      _, _, e79, _, _, _, e89, _
  simp only [DivRemCompare.CompareSpec, DivRemCompare.Inputs.ofCols] at hcompare
  project_assertions hcompare into
      _, _, _, _, _, _, _, _, _, _,
      _, _, _, hmsbR1, hmsbQ1
  have hqc0 : cols.quotient_comp[0] = cols.quotient[0] := sub_eq_zero.mp e48
  have hqc1 : cols.quotient_comp[1] = cols.quotient[1] := sub_eq_zero.mp e49
  have hrc0 : cols.remainder_comp[0] = cols.remainder[0] := sub_eq_zero.mp e70
  have hrc1 : cols.remainder_comp[1] = cols.remainder[1] := sub_eq_zero.mp e71
  have hqmsb := hmsbQ1.2 hword
  have hrmsb := hmsbR1.2 hword
  have hq2 : cols.quotient[2] = cols.quot_msb.msb * 65535 := by
    rw [hword] at e57; linear_combination e57
  have hq3 : cols.quotient[3] = cols.quot_msb.msb * 65535 := by
    rw [hword] at e67; linear_combination e67
  have hr2 : cols.remainder[2] = cols.rem_msb.msb * 65535 := by
    rw [hword] at e79; linear_combination e79
  have hr3 : cols.remainder[3] = cols.rem_msb.msb * 65535 := by
    rw [hword] at e89; linear_combination e89
  have hq2sf : cols.quotient[2].val =
      (if 32768 ≤ cols.quotient[1].val then 65535 else 0) := by
    rw [hq2, hqmsb]; split <;> simp [val_65535_zmod_p]
  have hq3sf : cols.quotient[3].val =
      (if 32768 ≤ cols.quotient[1].val then 65535 else 0) := by
    rw [hq3, hqmsb]; split <;> simp [val_65535_zmod_p]
  have hr2sf : cols.remainder[2].val =
      (if 32768 ≤ cols.remainder[1].val then 65535 else 0) := by
    rw [hr2, hrmsb]; split <;> simp [val_65535_zmod_p]
  have hr3sf : cols.remainder[3].val =
      (if 32768 ≤ cols.remainder[1].val then 65535 else 0) := by
    rw [hr3, hrmsb]; split <;> simp [val_65535_zmod_p]
  have hqLow := extractLsb_lo_congr hqcU hquotU hqc0 hqc1
  have hrLow := extractLsb_lo_congr hrcU hremU hrc0 hrc1
  constructor
  · rw [word_eq_signExtend_lo hquotU hq2sf hq3sf, hqLow]
  · rw [word_eq_signExtend_lo hremU hr2sf hr3sf, hrLow]

end SP1Clean.DivRemChip
