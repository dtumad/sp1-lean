module

public import SP1Clean.Proofs.Chips.DivRemChip.Defs
public import SP1Clean.Proofs.Chips.DivRemChip.Cases
import SP1Clean.Proofs.Chips.DivRemChip.Evidence.SignedCommon
import SP1Clean.Proofs.Chips.DivRemChip.Extract
import SP1Clean.Proofs.Chips.DivRemChip.Soundness

/-! # `DivRemChip` — unsigned low-32 evidence extraction

This is the circuit-independent `DIVUW`/`REMUW` family proof. It consumes the folded whole-row
`DivRemCore.CoreSpec` and `DivRemCompare.CompareSpec`, projects the zero-extended arithmetic
columns to their low 32 bits, and proves the sign-extended architectural quotient and remainder.
No circuit offsets or witness-layout reductions cross this boundary. -/

public section

namespace SP1Clean.DivRemChip

open SP1Clean.DivRemContract

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

omit [Fact (2 ^ 24 < p)] in
/-- Selecting a `DIVUW`/`REMUW` case pins every one of the eight case flags: the six other-family
flags vanish and the two word-unsigned flags sum to one. Hoisting the eight-way case split out of
`unsigned32Evidence` keeps it off that proof's expanded assertion context. -/
private lemma unsigned32_flags {cols : Columns (ZMod p)} {case : Case}
    (hselected : Selected cols case) (hfamily : case.family = .unsigned32) :
    cols.is_div = 0 ∧ cols.is_rem = 0 ∧ cols.is_divw = 0 ∧ cols.is_remw = 0 ∧
      cols.is_divuw + cols.is_remuw = 1 := by
  have hdiv := hselected.flag_eq .div
  have hrem := hselected.flag_eq .rem
  have hdivw := hselected.flag_eq .divw
  have hremw := hselected.flag_eq .remw
  have hdivuw := hselected.flag_eq .divuw
  have hremuw := hselected.flag_eq .remuw
  cases case <;>
    simp [Case.family] at hfamily <;>
    simp [Case.flag] at hdiv hrem hdivw hremw hdivuw hremuw <;>
    simp [hdiv, hrem, hdivw, hremw, hdivuw, hremuw]

/-- The folded DivRem row contracts imply the explicit unsigned-word Euclidean evidence for either
`DIVUW` or `REMUW`. The output-routing equality is deliberately left to the uniform row assembler. -/
theorem unsigned32Evidence {input : Inputs (ZMod p)} {cols : Columns (ZMod p)} {case : Case}
    (hbReadU : Word.isU64 input.op_b_val) (hcReadU : Word.isU64 input.op_c_val)
    (hcore : DivRemCore.CoreSpec cols)
    (hcompare : DivRemCompare.CompareSpec (DivRemCompare.Inputs.ofCols cols))
    (hreal : input.is_real = 1) (hinputReal : cols.is_real = input.is_real)
    (hadapter : cols.adapter = input.adapter)
    (hselected : Selected cols case) (hfamily : case.family = .unsigned32) :
    Cases.FamilyEvidence case.family (Word.toBitVec64 input.op_b_val)
      (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 cols.quotient)
      (Word.toBitVec64 cols.remainder) := by
  obtain ⟨hproduct, hown, _hselection, hrange⟩ := hcore
  have hir : cols.is_real = 1 := hinputReal.trans hreal
  obtain ⟨hdivZero, hbound⟩ := divisorCases hir hown hcompare
  have hlow := lowCarryChain hown
  have houtputs := wordOutputs hown hcompare
  obtain ⟨operands, division, _⟩ := ownAssertionGroups hown
  simp only [operandAsserts, List.forall_mem_cons] at operands
  project_assertions operands into
      _, e15, e17, e19, e20, e21, e22, e23, e29, e35, e41, e47,
      e48, e49, e51, _, _, _, e61, _, _, _, e70, e71,
      e73, _, _, _, e83, _, _, _, e96, _
  simp only [divisionAsserts, List.forall_mem_cons] at division
  project_assertions division into
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, e247, e250, e253, e256, e259, e262, e265, e268, _
  obtain ⟨hfdiv, hfrem, hfdivw, hfremw, huword⟩ := unsigned32_flags hselected hfamily
  have hword : cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw = 1 := by
    linear_combination hfdivw + hfremw + huword
  have hsigned : cols.is_div + cols.is_rem + cols.is_divw + cols.is_remw = 0 := by
    linear_combination hfdiv + hfrem + hfdivw + hfremw
  have hbneg : cols.b_neg = 0 := by
    rw [hsigned] at e15; linear_combination -e15
  have hrneg : cols.rem_neg = 0 := by
    rw [hsigned] at e17; linear_combination -e17
  have hcneg : cols.c_neg = 0 := by
    rw [hsigned] at e19; linear_combination -e19
  have hov : cols.is_overflow = 0 := by
    rw [hsigned] at e96; linear_combination e96
  rw [hadapter] at e20 e21 e22 e23 e29 e35 e41 e47
  have hb0 : cols.b[0] = input.op_b_val[0] := (sub_eq_zero.mp e20).symm
  have hb1 : cols.b[1] = input.op_b_val[1] := (sub_eq_zero.mp e22).symm
  have hb2 : cols.b[2] = 0 := by
    rw [hword, hbneg] at e29; linear_combination e29
  have hb3 : cols.b[3] = 0 := by
    rw [hword, hbneg] at e41; linear_combination e41
  have hc0 : cols.c[0] = input.op_c_val[0] := (sub_eq_zero.mp e21).symm
  have hc1 : cols.c[1] = input.op_c_val[1] := (sub_eq_zero.mp e23).symm
  have hc2 : cols.c[2] = 0 := by
    rw [hword, hcneg] at e35; linear_combination e35
  have hc3 : cols.c[3] = 0 := by
    rw [hword, hcneg] at e47; linear_combination e47
  obtain ⟨hbR0, hbR1, _, _⟩ := Word.lt_cases_of_isU64 hbReadU
  obtain ⟨hcR0, hcR1, _, _⟩ := Word.lt_cases_of_isU64 hcReadU
  have hbU : Word.isU64 cols.b := Word.isU64_of_cases
    (by rw [hb0]; exact hbR0) (by rw [hb1]; exact hbR1)
    (by rw [hb2]; simp) (by rw [hb3]; simp)
  have hcU : Word.isU64 cols.c := Word.isU64_of_cases
    (by rw [hc0]; exact hcR0) (by rw [hc1]; exact hcR1)
    (by rw [hc2]; simp) (by rw [hc3]; simp)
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
  have hqc0 : cols.quotient_comp[0] = cols.quotient[0] := sub_eq_zero.mp e48
  have hqc1 : cols.quotient_comp[1] = cols.quotient[1] := sub_eq_zero.mp e49
  have hqc2 : cols.quotient_comp[2] = 0 := by
    rw [huword] at e51; linear_combination e51
  have hqc3 : cols.quotient_comp[3] = 0 := by
    rw [huword] at e61; linear_combination e61
  have hqcU : Word.isU64 cols.quotient_comp := Word.isU64_of_cases
    (by rw [hqc0]; exact hquotRange 0 (by norm_num))
    (by rw [hqc1]; exact hquotRange 1 (by norm_num))
    (by rw [hqc2]; simp) (by rw [hqc3]; simp)
  have hrc0 : cols.remainder_comp[0] = cols.remainder[0] := sub_eq_zero.mp e70
  have hrc1 : cols.remainder_comp[1] = cols.remainder[1] := sub_eq_zero.mp e71
  have hrc2 : cols.remainder_comp[2] = 0 := by
    rw [huword] at e73; linear_combination e73
  have hrc3 : cols.remainder_comp[3] = 0 := by
    rw [huword] at e83; linear_combination e83
  have hrcU : Word.isU64 cols.remainder_comp := Word.isU64_of_cases
    (by rw [hrc0]; exact hremRange 0 (by norm_num))
    (by rw [hrc1]; exact hremRange 1 (by norm_num))
    (by rw [hrc2]; simp) (by rw [hrc3]; simp)
  have hctqLoU : Word.isU64 (#v[cols.c_times_quotient[0], cols.c_times_quotient[1],
      cols.c_times_quotient[2], cols.c_times_quotient[3]] : Word (ZMod p)) :=
    Word.isU64_of_cases (hctqRange 0 (by norm_num)) (hctqRange 1 (by norm_num))
      (hctqRange 2 (by norm_num)) (hctqRange 3 (by norm_num))
  unfold DivRemCore.ProductSpec at hproduct
  obtain ⟨hmulLo, _⟩ := hproduct
  have hlo := mul_lo_spec hmulLo hir
  obtain ⟨hcarry0, hcarry1, hcarry2, hcarry3, hchain0, hchain1, hchain2, hchain3⟩ :=
    hlow hov
  let carryLo : Vector (ZMod p) 4 :=
    #v[cols.carry[0], cols.carry[1], cols.carry[2], cols.carry[3]]
  have hid := euclid_identity_word_unsigned (carry := carryLo)
    hctqLoU hrcU hbU hqcU hcU hqc2 hqc3 hc2 hc3 hb2 hb3 hrc2 hrc3
    hcarry0 hcarry1 hcarry2 hcarry3 hchain0 hchain1 hchain2 hchain3 hlo
  have hzero : cols.c.toNat = 0 →
      cols.quotient_comp.toNat = 2 ^ 32 - 1 ∧ cols.remainder_comp.toNat = cols.b.toNat := by
    intro hcZero
    obtain ⟨hqNat, hrEqB⟩ := hdivZero hcZero
    refine ⟨?_, congrArg Word.toNat hrEqB⟩
    have hqLow := extractLsb_lo_congr hqcU hquotU hqc0 hqc1
    have hones : (BitVec.extractLsb 31 0 (-1#64)).toNat = 2 ^ 32 - 1 := by decide
    rw [← extractLsb_toNat_of_hi_zero hqcU hqc2 hqc3, hqLow, neg_one_of_toNat hquotU hqNat,
      hones]
  have hlt : cols.c.toNat ≠ 0 → cols.remainder_comp.toNat < cols.c.toNat := by
    have hcAbs : cols.abs_c = cols.c := abs_eq_of_nonneg hcneg e247 e253 e259 e265
    have hrAbs : cols.abs_remainder = cols.remainder_comp :=
      abs_eq_of_nonneg hrneg e250 e256 e262 e268
    simpa only [hcAbs, hrAbs] using hbound
  obtain ⟨hqArch, hrArch⟩ := houtputs hword hquotU hremU hqcU hrcU
  have hbLow := toBitVec64_extractLsb hbU hbReadU hb0 hb1
  have hcLow := toBitVec64_extractLsb hcU hcReadU hc0 hc1
  rw [hfamily]
  change ∃ quotient32 remainder32 : BitVec 32,
    Word.toBitVec64 cols.quotient = BitVec.signExtend 64 quotient32 ∧
    Word.toBitVec64 cols.remainder = BitVec.signExtend 64 remainder32 ∧
    Cases.Unsigned32Evidence (Word.toBitVec64 input.op_b_val)
      (Word.toBitVec64 input.op_c_val) quotient32 remainder32
  refine ⟨BitVec.extractLsb 31 0 (Word.toBitVec64 cols.quotient_comp),
    BitVec.extractLsb 31 0 (Word.toBitVec64 cols.remainder_comp), hqArch, hrArch, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hbLow, ← hcLow, extractLsb_toNat_of_hi_zero hbU hb2 hb3,
      extractLsb_toNat_of_hi_zero hcU hc2 hc3,
      extractLsb_toNat_of_hi_zero hqcU hqc2 hqc3,
      extractLsb_toNat_of_hi_zero hrcU hrc2 hrc3]
    exact hid
  · rw [← hcLow, extractLsb_toNat_of_hi_zero hcU hc2 hc3,
      extractLsb_toNat_of_hi_zero hrcU hrc2 hrc3]
    exact hlt
  · rw [← hcLow, ← hbLow, extractLsb_toNat_of_hi_zero hcU hc2 hc3,
      extractLsb_toNat_of_hi_zero hqcU hqc2 hqc3,
      extractLsb_toNat_of_hi_zero hrcU hrc2 hrc3,
      extractLsb_toNat_of_hi_zero hbU hb2 hb3]
    exact hzero

end SP1Clean.DivRemChip
