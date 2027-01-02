module

public import SP1Clean.Proofs.Chips.DivRemChip.Defs
public import SP1Clean.Proofs.Chips.DivRemChip.Cases
import SP1Clean.Proofs.Chips.DivRemChip.Evidence.SignedCommon
import SP1Clean.Proofs.Chips.DivRemChip.Extract
import SP1Clean.Proofs.Chips.DivRemChip.Soundness

/-! # `DivRemChip` — unsigned 64-bit evidence extraction

This is the circuit-independent `DIVU`/`REMU` family proof. It consumes the folded whole-row
`DivRemCore.CoreSpec` and `DivRemCompare.CompareSpec` and produces the Euclidean evidence
consumed by `Cases.Unsigned64Evidence`.
No circuit offsets or witness-layout reductions cross this boundary. -/

public section

namespace SP1Clean.DivRemChip

open SP1Clean.DivRemContract

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

omit [Fact (2 ^ 24 < p)] in
private theorem unsigned64_word_gate {cols : Columns (ZMod p)} {case : Case}
    (hfamily : case.family = .unsigned64) (hselected : Selected cols case) :
    cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw = 0 := by
  cases case <;> simp [Case.family] at hfamily
  all_goals
    change Case.divw.flag cols + Case.remw.flag cols + Case.divuw.flag cols +
      Case.remuw.flag cols = 0
    rw [hselected.flag_eq .divw, hselected.flag_eq .remw,
      hselected.flag_eq .divuw, hselected.flag_eq .remuw]
    simp

omit [Fact (2 ^ 24 < p)] in
/-- The companion to `unsigned64_word_gate`: selecting a `DIVU`/`REMU` case also pins the four
signed flags to zero and makes the two unsigned-64 flags sum to one. Hoisting the eight-way case
split out of `unsigned64Evidence` keeps it off that proof's expanded assertion context. -/
private lemma unsigned64_flags {cols : Columns (ZMod p)} {case : Case}
    (hselected : Selected cols case) (hfamily : case.family = .unsigned64) :
    cols.is_div = 0 ∧ cols.is_rem = 0 ∧ cols.is_divw = 0 ∧ cols.is_remw = 0 ∧
      cols.is_divu + cols.is_remu = 1 := by
  have hdiv := hselected.flag_eq .div
  have hrem := hselected.flag_eq .rem
  have hdivu := hselected.flag_eq .divu
  have hremu := hselected.flag_eq .remu
  have hdivw := hselected.flag_eq .divw
  have hremw := hselected.flag_eq .remw
  cases case <;>
    simp [Case.family] at hfamily <;>
    simp [Case.flag] at hdiv hrem hdivu hremu hdivw hremw <;>
    simp [hdiv, hrem, hdivu, hremu, hdivw, hremw]

/-- The folded DivRem row contracts imply the explicit unsigned-64 Euclidean evidence for either
`DIVU` or `REMU`. The output-routing equality is deliberately left to the uniform row assembler. -/
theorem unsigned64Evidence {input : Inputs (ZMod p)} {cols : Columns (ZMod p)} {case : Case}
    (hbReadU : Word.isU64 input.op_b_val) (hcReadU : Word.isU64 input.op_c_val)
    (hcore : DivRemCore.CoreSpec cols)
    (hcompare : DivRemCompare.CompareSpec (DivRemCompare.Inputs.ofCols cols))
    (hreal : input.is_real = 1) (hinputReal : cols.is_real = input.is_real)
    (hadapter : cols.adapter = input.adapter)
    (hselected : Selected cols case) (hfamily : case.family = .unsigned64) :
    Cases.FamilyEvidence case.family (Word.toBitVec64 input.op_b_val)
      (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 cols.quotient)
      (Word.toBitVec64 cols.remainder) := by
  obtain ⟨hproduct, hown, _hselection, hrange⟩ := hcore
  have hir : cols.is_real = 1 := hinputReal.trans hreal
  obtain ⟨hdivZero, hbound⟩ := divisorCases hir hown hcompare
  have hlow := lowCarryChain hown
  have hword : cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw = 0 :=
    unsigned64_word_gate hfamily hselected
  obtain ⟨hfdiv, hfrem, hfdivw, hfremw, hunsigned⟩ := unsigned64_flags hselected hfamily
  have hsigned : cols.is_div + cols.is_rem + cols.is_divw + cols.is_remw = 0 := by
    linear_combination hfdiv + hfrem + hfdivw + hfremw
  have h64 : cols.is_divu + cols.is_remu + cols.is_div + cols.is_rem = 1 := by
    linear_combination hunsigned + hfdiv + hfrem
  obtain ⟨hbEq, hcEq, hqcEq, hrcEq⟩ := fullWidthWords hown hadapter hword h64
  obtain ⟨operands, division, checks⟩ := ownAssertionGroups hown
  simp only [operandAsserts, List.forall_mem_cons] at operands
  project_assertions operands into
      e13, e15, e17, e19, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, e96, _
  simp only [divisionAsserts, List.forall_mem_cons] at division
  project_assertions division into
      _, _, _, _, e167, e171, e175, e179, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, e247, e250, e253, e256, e259, e262, e265, e268, _
  simp only [checkAsserts, List.forall_mem_cons] at checks
  project_assertions checks into
      _, _, _, _, _, _, _, _, _, _, e317, e319,
      e321, e323, _
  have hirnw : cols.is_real_not_word = 1 := by
    rw [hword, hir] at e13; linear_combination e13
  have hbneg : cols.b_neg = 0 := by
    rw [hsigned] at e15; linear_combination -e15
  have hrneg : cols.rem_neg = 0 := by
    rw [hsigned] at e17; linear_combination -e17
  have hcneg : cols.c_neg = 0 := by
    rw [hsigned] at e19; linear_combination -e19
  have hov : cols.is_overflow = 0 := by
    rw [hsigned] at e96; linear_combination e96
  have hbU : Word.isU64 cols.b := hbEq ▸ hbReadU
  have hcU : Word.isU64 cols.c := hcEq ▸ hcReadU
  have hrng := hrange hir
  project_assertions hrng into
      _, _, _, _, _, _, _, _, _, _,
      hquotRange, hremRange, hctqRange
  clear hrange
  have hquotU : Word.isU64 cols.quotient := Word.isU64_of_cases
    (hquotRange 0 (by norm_num)) (hquotRange 1 (by norm_num))
    (hquotRange 2 (by norm_num)) (hquotRange 3 (by norm_num))
  have hremU : Word.isU64 cols.remainder := Word.isU64_of_cases
    (hremRange 0 (by norm_num)) (hremRange 1 (by norm_num))
    (hremRange 2 (by norm_num)) (hremRange 3 (by norm_num))
  have hqcU : Word.isU64 cols.quotient_comp := hqcEq ▸ hquotU
  have hrcU : Word.isU64 cols.remainder_comp := hrcEq ▸ hremU
  have hctqLoU : Word.isU64 (#v[cols.c_times_quotient[0], cols.c_times_quotient[1],
      cols.c_times_quotient[2], cols.c_times_quotient[3]] : Word (ZMod p)) := Word.isU64_of_cases
    (hctqRange 0 (by norm_num)) (hctqRange 1 (by norm_num))
    (hctqRange 2 (by norm_num)) (hctqRange 3 (by norm_num))
  have hctqHiU : Word.isU64 (#v[cols.c_times_quotient[4], cols.c_times_quotient[5],
      cols.c_times_quotient[6], cols.c_times_quotient[7]] : Word (ZMod p)) := Word.isU64_of_cases
    (hctqRange 4 (by norm_num)) (hctqRange 5 (by norm_num))
    (hctqRange 6 (by norm_num)) (hctqRange 7 (by norm_num))
  unfold DivRemCore.ProductSpec at hproduct
  obtain ⟨hmulLo, hmulHi⟩ := hproduct
  have hlo := mul_lo_spec hmulLo hir
  have hsigned64 : cols.is_div + cols.is_rem = 0 := by linear_combination hfdiv + hfrem
  have hhi := mul_hi_spec_unsigned hmulHi hirnw hsigned64 hunsigned
  obtain ⟨hcarry0, hcarry1, hcarry2, hcarry3, hchain0, hchain1, hchain2, hchain3⟩ :=
    hlow hov
  have hcarry4 := bool_of_mul_pred e317
  have hcarry5 := bool_of_mul_pred e319
  have hcarry6 := bool_of_mul_pred e321
  have hcarry7 := bool_of_mul_pred e323
  have hchain4 : cols.c_times_quotient[4] + cols.carry[3] = cols.carry[4] * 65536 := by
    rw [hov, hbneg, hrneg] at e167; linear_combination e167
  have hchain5 : cols.c_times_quotient[5] + cols.carry[4] = cols.carry[5] * 65536 := by
    rw [hov, hbneg, hrneg] at e171; linear_combination e171
  have hchain6 : cols.c_times_quotient[6] + cols.carry[5] = cols.carry[6] * 65536 := by
    rw [hov, hbneg, hrneg] at e175; linear_combination e175
  have hchain7 : cols.c_times_quotient[7] + cols.carry[6] = cols.carry[7] * 65536 := by
    rw [hov, hbneg, hrneg] at e179; linear_combination e179
  have hid := hid_of_carry_chain hcU hbU hqcU hrcU hctqLoU hctqHiU
    hcarry0 hcarry1 hcarry2 hcarry3 hcarry4 hcarry5 hcarry6 hcarry7
    hchain0 hchain1 hchain2 hchain3 hchain4 hchain5 hchain6 hchain7 hlo hhi
  have hzero : cols.c.toNat = 0 →
      cols.quotient_comp.toNat = 2 ^ 64 - 1 ∧ cols.remainder_comp.toNat = cols.b.toNat := by
    intro hcZero
    obtain ⟨hqNat, hrEqB⟩ := hdivZero hcZero
    rw [hqcEq, hrEqB]
    exact ⟨hqNat, rfl⟩
  have hlt : cols.c.toNat ≠ 0 → cols.remainder_comp.toNat < cols.c.toNat := by
    have hcAbs : cols.abs_c = cols.c := abs_eq_of_nonneg hcneg e247 e253 e259 e265
    have hrAbs : cols.abs_remainder = cols.remainder_comp :=
      abs_eq_of_nonneg hrneg e250 e256 e262 e268
    simpa only [hcAbs, hrAbs] using hbound
  rw [hfamily]
  change Cases.Unsigned64Evidence (Word.toBitVec64 input.op_b_val)
    (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 cols.quotient)
    (Word.toBitVec64 cols.remainder)
  refine ⟨?_, ?_, ?_⟩
  · rw [Word.toBitVec64_toNat hbReadU, Word.toBitVec64_toNat hcReadU,
      Word.toBitVec64_toNat hquotU, Word.toBitVec64_toNat hremU]
    simpa [hbEq, hcEq, hqcEq, hrcEq] using hid
  · rw [Word.toBitVec64_toNat hcReadU, Word.toBitVec64_toNat hremU]
    simpa [hcEq, hrcEq] using hlt
  · rw [Word.toBitVec64_toNat hcReadU, Word.toBitVec64_toNat hquotU,
      Word.toBitVec64_toNat hremU, Word.toBitVec64_toNat hbReadU]
    simpa [hbEq, hcEq, hqcEq, hrcEq] using hzero

end SP1Clean.DivRemChip
