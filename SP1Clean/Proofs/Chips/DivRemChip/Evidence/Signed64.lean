module

public import SP1Clean.Proofs.Chips.DivRemChip.Defs
public import SP1Clean.Proofs.Chips.DivRemChip.Cases
import SP1Clean.Proofs.Chips.DivRemChip.Evidence.SignedCommon
import SP1Clean.Proofs.Chips.DivRemChip.Extract
import SP1Clean.Proofs.Chips.DivRemChip.Soundness

/-! # `DivRemChip` — signed 64-bit evidence extraction

This is the circuit-independent `DIV`/`REM` family proof. It consumes the folded whole-row
contracts and makes the three architectural cases explicit: signed overflow, division by zero, and
the normal signed Euclidean identity with remainder magnitude and sign bounds. -/

public section

namespace SP1Clean.DivRemChip

open SP1Clean.DivRemContract

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

omit [Fact (2 ^ 24 < p)] in
/-- Selecting a `DIV`/`REM` case pins every one of the eight case flags: the six other-family
flags vanish and the two signed-64 flags sum to one. Hoisting the eight-way case split out of
`signed64Evidence` keeps it off that proof's expanded assertion context, and returning the
six *derived* gate sums the row equations are actually rewritten by — rather than the eight raw
flag values — keeps the `linear_combination` recombination off it too. -/
private lemma signed64_flags {cols : Columns (ZMod p)} {case : Case}
    (hselected : Selected cols case) (hfamily : case.family = .signed64) :
    cols.is_div + cols.is_rem = 1 ∧ cols.is_divu + cols.is_remu = 0 ∧
      cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw = 0 ∧
      cols.is_div + cols.is_rem + cols.is_divw + cols.is_remw = 1 ∧
      cols.is_divu + cols.is_remu + cols.is_div + cols.is_rem = 1 ∧
      cols.is_div + cols.is_divu + cols.is_rem + cols.is_remu = 1 := by
  have hdiv := hselected.flag_eq .div
  have hrem := hselected.flag_eq .rem
  have hdivu := hselected.flag_eq .divu
  have hremu := hselected.flag_eq .remu
  have hdivw := hselected.flag_eq .divw
  have hremw := hselected.flag_eq .remw
  have hdivuw := hselected.flag_eq .divuw
  have hremuw := hselected.flag_eq .remuw
  cases case <;>
    simp [Case.family] at hfamily <;>
    simp [Case.flag] at hdiv hrem hdivu hremu hdivw hremw hdivuw hremuw <;>
    simp [hdiv, hrem, hdivu, hremu, hdivw, hremw, hdivuw, hremuw]

/-- The folded DivRem row contracts imply explicit signed-64 evidence for either `DIV` or `REM`.
The output-routing equality is deliberately left to the uniform row assembler. -/
theorem signed64Evidence {input : Inputs (ZMod p)} {cols : Columns (ZMod p)} {case : Case}
    (hbReadU : Word.isU64 input.op_b_val) (hcReadU : Word.isU64 input.op_c_val)
    (hcore : DivRemCore.CoreSpec cols)
    (hcompare : DivRemCompare.CompareSpec (DivRemCompare.Inputs.ofCols cols))
    (hreal : input.is_real = 1) (hinputReal : cols.is_real = input.is_real)
    (hadapter : cols.adapter = input.adapter)
    (hselected : Selected cols case) (hfamily : case.family = .signed64) :
    Cases.FamilyEvidence case.family (Word.toBitVec64 input.op_b_val)
      (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 cols.quotient)
      (Word.toBitVec64 cols.remainder) := by
  obtain ⟨hproduct, hown, _hselection, hrange⟩ := hcore
  have hir : cols.is_real = 1 := hinputReal.trans hreal
  obtain ⟨hdivZero, hbound⟩ := divisorCases hir hown hcompare
  have hlow := lowCarryChain hown
  have hoverflow := overflowOutputs hown
  have hremainder := signedRemainder hir hown hcompare
  obtain ⟨hsigned64, hunsigned64, hword, hsigned, h64, _⟩ := signed64_flags hselected hfamily
  obtain ⟨hbEq, hcEq, hqcEq, hrcEq⟩ := fullWidthWords hown hadapter hword h64
  obtain ⟨operands, division, checks⟩ := ownAssertionGroups hown
  simp only [operandAsserts, List.forall_mem_cons] at operands
  project_assertions operands into
      e13, e15, e17, e19, _
  simp only [divisionAsserts, List.forall_mem_cons] at division
  project_assertions division into
      _, _, _, _, e167, e171, e175, e179, _
  simp only [checkAsserts, List.forall_mem_cons] at checks
  project_assertions checks into
      _, _, _, _, _, _, _, _, _, _, e317, e319,
      e321, e323, _, _, _, _, _, _, _, _, e341, _
  have hirnw : cols.is_real_not_word = 1 := by
    rw [hword, hir] at e13; linear_combination e13
  have hbU : Word.isU64 cols.b := hbEq ▸ hbReadU
  have hcU : Word.isU64 cols.c := hcEq ▸ hcReadU
  have hrng := hrange hir
  project_assertions hrng into
      _, _, _, _, _, _, _, _, habsCRange, habsRRange,
      hquotRange, hremRange, hctqRange
  clear hrange
  have hquotU : Word.isU64 cols.quotient := Word.isU64_of_cases
    (hquotRange 0 (by norm_num)) (hquotRange 1 (by norm_num))
    (hquotRange 2 (by norm_num)) (hquotRange 3 (by norm_num))
  have hremU : Word.isU64 cols.remainder := Word.isU64_of_cases
    (hremRange 0 (by norm_num)) (hremRange 1 (by norm_num))
    (hremRange 2 (by norm_num)) (hremRange 3 (by norm_num))
  have hrcU : Word.isU64 cols.remainder_comp := hrcEq ▸ hremU
  have habsCU : Word.isU64 cols.abs_c := Word.isU64_of_cases
    (habsCRange 0 (by norm_num)) (habsCRange 1 (by norm_num))
    (habsCRange 2 (by norm_num)) (habsCRange 3 (by norm_num))
  have habsRU : Word.isU64 cols.abs_remainder := Word.isU64_of_cases
    (habsRRange 0 (by norm_num)) (habsRRange 1 (by norm_num))
    (habsRRange 2 (by norm_num)) (habsRRange 3 (by norm_num))
  simp only [DivRemCompare.CompareSpec, DivRemCompare.Inputs.ofCols] at hcompare
  project_assertions hcompare into
      hovbFull, hovcFull, _, _, _, _, _, _, hmsbB3, hmsbC3,
      hmsbR3, _
  have hbpvEq : cols.adapter.op_b_memory.prev_value = cols.b := by
    rw [hadapter]
    exact hbEq.symm
  have hcpvEq : cols.adapter.op_c_memory.prev_value = cols.c := by
    rw [hadapter]
    exact hcEq.symm
  rw [hfamily]
  change Cases.Signed64Evidence (Word.toBitVec64 input.op_b_val)
    (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 cols.quotient)
    (Word.toBitVec64 cols.remainder)
  have hovb : IsEqualWordOperation.Spec
      ⟨cols.b, #v[0, 0, 0, 32768], cols.is_overflow_b, cols.is_real_not_word⟩ := by
    simpa [hbpvEq, Word.eta] using hovbFull
  have hovc : IsEqualWordOperation.Spec
      ⟨cols.c, #v[65535, 65535, 65535, 65535], cols.is_overflow_c,
        cols.is_real_not_word⟩ := by
    simpa [hcpvEq, Word.eta] using hovcFull
  by_cases hov : cols.is_overflow = 1
  · obtain ⟨hovProduct, hqEqB, hrEqZero⟩ := hoverflow hov hsigned
    obtain ⟨hbMin, hcNegOne⟩ :=
      overflow_of_iseqword hbU hcU hirnw hovb hovc hovProduct
    apply Cases.Signed64Evidence.overflow
    · simpa [hbEq] using hbMin
    · simpa [hcEq] using hcNegOne
    · rw [hqEqB, hbEq]
    · rw [hrEqZero]
      norm_num [Word.toBitVec64, Word.toNat_def]
  · have hov0 : cols.is_overflow = 0 := by
      rcases bool_of_mul_pred e341 with h | h
      · exact h
      · exact absurd h hov
    by_cases hcZero : cols.c.toNat = 0
    · obtain ⟨hqNat, hrEqB⟩ := hdivZero hcZero
      have hqNegOne := neg_one_of_toNat hquotU hqNat
      have hcBVZero : Word.toBitVec64 cols.c = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [Word.toBitVec64_toNat hcU, BitVec.toNat_zero]
        exact hcZero
      apply Cases.Signed64Evidence.divisorZero
      · simpa [hcEq] using hcBVZero
      · exact hqNegOne
      · rw [← hrcEq, hrEqB, hbEq]
    · have hbmsb : cols.b_msb.msb = if 32768 ≤ cols.b[3].val then 1 else 0 := by
        simpa [hbpvEq] using hmsbB3.2 hirnw
      have hcmsb : cols.c_msb.msb = if 32768 ≤ cols.c[3].val then 1 else 0 := by
        simpa [hcpvEq] using hmsbC3.2 hirnw
      have hrmsb : cols.rem_msb.msb =
          if 32768 ≤ cols.remainder[3].val then 1 else 0 := hmsbR3.2 hirnw
      have hbnegEq : cols.b_neg = cols.b_msb.msb := by
        rw [hsigned] at e15; linear_combination -e15
      have hcnegEq : cols.c_neg = cols.c_msb.msb := by
        rw [hsigned] at e19; linear_combination -e19
      have hrnegEq : cols.rem_neg = cols.rem_msb.msb := by
        rw [hsigned] at e17; linear_combination -e17
      have hbnegBit : cols.b_neg = if (Word.toBitVec64 cols.b).msb then 1 else 0 := by
        rw [hbnegEq, hbmsb]
        exact if_congr (toBitVec64_msb_iff hbU).symm rfl rfl
      have hcnegBit : cols.c_neg = if (Word.toBitVec64 cols.c).msb then 1 else 0 := by
        rw [hcnegEq, hcmsb]
        exact if_congr (toBitVec64_msb_iff hcU).symm rfl rfl
      have hrnegOut : cols.rem_neg =
          if (Word.toBitVec64 cols.remainder).msb then 1 else 0 := by
        rw [hrnegEq, hrmsb]
        exact if_congr (toBitVec64_msb_iff hremU).symm rfl rfl
      have hrnegBit : cols.rem_neg =
          if (Word.toBitVec64 cols.remainder_comp).msb then 1 else 0 := by
        simpa [hrcEq] using hrnegOut
      have hctqLoU : Word.isU64 (#v[cols.c_times_quotient[0], cols.c_times_quotient[1],
          cols.c_times_quotient[2], cols.c_times_quotient[3]] : Word (ZMod p)) :=
        Word.isU64_of_cases (hctqRange 0 (by norm_num)) (hctqRange 1 (by norm_num))
          (hctqRange 2 (by norm_num)) (hctqRange 3 (by norm_num))
      have hctqHiU : Word.isU64 (#v[cols.c_times_quotient[4], cols.c_times_quotient[5],
          cols.c_times_quotient[6], cols.c_times_quotient[7]] : Word (ZMod p)) :=
        Word.isU64_of_cases (hctqRange 4 (by norm_num)) (hctqRange 5 (by norm_num))
          (hctqRange 6 (by norm_num)) (hctqRange 7 (by norm_num))
      unfold DivRemCore.ProductSpec at hproduct
      obtain ⟨hmulLo, hmulHi⟩ := hproduct
      have hlo := mul_lo_spec hmulLo hir

      have hhi := mul_hi_spec_signed hmulHi hirnw
        hsigned64 hunsigned64
      obtain ⟨hcarry0, hcarry1, hcarry2, hcarry3, hchain0, hchain1, hchain2, hchain3⟩ :=
        hlow hov0
      have hcarry4 := bool_of_mul_pred e317
      have hcarry5 := bool_of_mul_pred e319
      have hcarry6 := bool_of_mul_pred e321
      have hcarry7 := bool_of_mul_pred e323
      have hchain4 : cols.c_times_quotient[4] + cols.rem_neg * 65535 + cols.carry[3] =
          cols.b_neg * 65535 + cols.carry[4] * 65536 := by
        rw [hov0] at e167; linear_combination e167
      have hchain5 : cols.c_times_quotient[5] + cols.rem_neg * 65535 + cols.carry[4] =
          cols.b_neg * 65535 + cols.carry[5] * 65536 := by
        rw [hov0] at e171; linear_combination e171
      have hchain6 : cols.c_times_quotient[6] + cols.rem_neg * 65535 + cols.carry[5] =
          cols.b_neg * 65535 + cols.carry[6] * 65536 := by
        rw [hov0] at e175; linear_combination e175
      have hchain7 : cols.c_times_quotient[7] + cols.rem_neg * 65535 + cols.carry[6] =
          cols.b_neg * 65535 + cols.carry[7] * 65536 := by
        rw [hov0] at e179; linear_combination e179
      have hid := euclid_identity_signed hbU hrcU hctqLoU hctqHiU hbnegBit hrnegBit
        hcarry0 hcarry1 hcarry2 hcarry3 hcarry4 hcarry5 hcarry6 hcarry7
        hchain0 hchain1 hchain2 hchain3 hchain4 hchain5 hchain6 hchain7 hlo hhi
      obtain ⟨hcBVNe, hidentity, hlt, hsgnPos, hsgnNeg⟩ :=
        hremainder hremU hrcEq habsCU habsRU hcU hcZero (hbound hcZero)
          hbnegBit hcnegBit hrnegBit hid
      apply Cases.Signed64Evidence.normal
      · simpa [hcEq] using hcBVNe
      · simpa [hbEq, hcEq, hqcEq, hrcEq] using hidentity
      · simpa [hcEq, hrcEq] using hlt
      · simpa [hbEq, hrcEq] using hsgnPos
      · simpa [hbEq, hrcEq] using hsgnNeg

end SP1Clean.DivRemChip
