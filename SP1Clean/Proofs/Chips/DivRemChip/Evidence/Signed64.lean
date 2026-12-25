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
`signed64Evidence` keeps it off that proof's 121-hypothesis assertion context, and returning the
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
  simp only [DivRemCore.OwnAssertsHold, ownAsserts, List.forall_mem_cons] at hown
  project_assertions hown into
      e13, e15, e17, e19, e20, e21, e22, e23, e29, e35, e41, e47,
      e48, e49, _, _, _, e59, _, _, _, e69, e70, e71,
      _, _, _, e81, _, _, _, e91, e96, _, _, e105,
      e107, e109, e111, e113, e115, e117, e119, e154, e157, e160, e163, e167,
      e171, e175, e179, _, _, _, _, _, _, _, _, e225,
      e228, e230, e232, e234, e236, e238, e240, e242, e244, e247, e250, e253,
      e256, e259, e262, e265, e268, e270, e272, e274, e276, e278, e280, e282,
      e284, e286, e288, e299, e300, e301, e302, e305, e307, e309, e311, e313,
      e315, e317, e319, e321, e323, _, _, _, _, _, _, _,
      _, e341, _, e345, _, _, e351, _
  obtain ⟨hsigned64, hunsigned64, hword, hsigned, h64, hg64⟩ := signed64_flags hselected hfamily
  have hir : cols.is_real = 1 := hinputReal.trans hreal
  have hirnw : cols.is_real_not_word = 1 := by
    rw [hword, hir] at e13; linear_combination e13
  rw [hadapter] at e20 e21 e22 e23 e29 e35 e41 e47
  have hb0 : cols.b[0] = input.op_b_val[0] := by linear_combination -e20
  have hb1 : cols.b[1] = input.op_b_val[1] := by linear_combination -e22
  have hb2 : cols.b[2] = input.op_b_val[2] := by
    rw [hword] at e29; linear_combination e29
  have hb3 : cols.b[3] = input.op_b_val[3] := by
    rw [hword] at e41; linear_combination e41
  have hc0 : cols.c[0] = input.op_c_val[0] := by linear_combination -e21
  have hc1 : cols.c[1] = input.op_c_val[1] := by linear_combination -e23
  have hc2 : cols.c[2] = input.op_c_val[2] := by
    rw [hword] at e35; linear_combination e35
  have hc3 : cols.c[3] = input.op_c_val[3] := by
    rw [hword] at e47; linear_combination e47
  have hbEq : cols.b = input.op_b_val := by
    apply Vector.ext; intro i hi; interval_cases i <;> assumption
  have hcEq : cols.c = input.op_c_val := by
    apply Vector.ext; intro i hi; interval_cases i <;> assumption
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
  have hqc0 : cols.quotient_comp[0] = cols.quotient[0] := by linear_combination e48
  have hqc1 : cols.quotient_comp[1] = cols.quotient[1] := by linear_combination e49
  have hqc2 : cols.quotient_comp[2] = cols.quotient[2] := by
    rw [h64] at e59; linear_combination e59
  have hqc3 : cols.quotient_comp[3] = cols.quotient[3] := by
    rw [h64] at e69; linear_combination e69
  have hqcEq : cols.quotient_comp = cols.quotient := by
    apply Vector.ext; intro i hi; interval_cases i <;> assumption
  have hqcU : Word.isU64 cols.quotient_comp := hqcEq ▸ hquotU
  have hrc0 : cols.remainder_comp[0] = cols.remainder[0] := by linear_combination e70
  have hrc1 : cols.remainder_comp[1] = cols.remainder[1] := by linear_combination e71
  have hrc2 : cols.remainder_comp[2] = cols.remainder[2] := by
    rw [h64] at e81; linear_combination e81
  have hrc3 : cols.remainder_comp[3] = cols.remainder[3] := by
    rw [h64] at e91; linear_combination e91
  have hrcEq : cols.remainder_comp = cols.remainder := by
    apply Vector.ext; intro i hi; interval_cases i <;> assumption
  have hrcU : Word.isU64 cols.remainder_comp := hrcEq ▸ hremU
  have habsCU : Word.isU64 cols.abs_c := Word.isU64_of_cases
    (habsCRange 0 (by norm_num)) (habsCRange 1 (by norm_num))
    (habsCRange 2 (by norm_num)) (habsCRange 3 (by norm_num))
  have habsRU : Word.isU64 cols.abs_remainder := Word.isU64_of_cases
    (habsRRange 0 (by norm_num)) (habsRRange 1 (by norm_num))
    (habsRRange 2 (by norm_num)) (habsRRange 3 (by norm_num))
  simp only [DivRemCompare.CompareSpec, DivRemCompare.Inputs.ofCols] at hcompare
  project_assertions hcompare into
      hovbFull, hovcFull, _, _, hisZero, haddC, haddR, hltSpec, hmsbB3, hmsbC3,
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
  have hbVec : (#v[cols.b[0], cols.b[1], cols.b[2], cols.b[3]] : Word (ZMod p)) = cols.b := by
    apply Vector.ext; intro i hi; interval_cases i <;> rfl
  have hcVec : (#v[cols.c[0], cols.c[1], cols.c[2], cols.c[3]] : Word (ZMod p)) = cols.c := by
    apply Vector.ext; intro i hi; interval_cases i <;> rfl
  have hovb : IsEqualWordOperation.Spec
      ⟨cols.b, #v[0, 0, 0, 32768], cols.is_overflow_b, cols.is_real_not_word⟩ := by
    simpa [hbpvEq, hbVec] using hovbFull
  have hovc : IsEqualWordOperation.Spec
      ⟨cols.c, #v[65535, 65535, 65535, 65535], cols.is_overflow_c,
        cols.is_real_not_word⟩ := by
    simpa [hcpvEq, hcVec] using hovcFull
  by_cases hov : cols.is_overflow = 1
  · have hovProduct : cols.is_overflow_b.is_diff_zero.result *
        cols.is_overflow_c.is_diff_zero.result = 1 := by
      rw [hov, hsigned] at e96; linear_combination -e96
    obtain ⟨hbMin, hcNegOne⟩ :=
      overflow_of_iseqword hbU hcU hirnw hovb hovc hovProduct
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
    · have hzeroResult := IsZeroWordOperation.result_semantic hisZero hir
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
      have hqNegOne := neg_one_of_toNat hquotU hqNat
      have hr0 : cols.remainder_comp[0] = cols.b[0] := eq_of_gate_eq_one hzeroResult e238
      have hr1 : cols.remainder_comp[1] = cols.b[1] := eq_of_gate_eq_one hzeroResult e240
      have hr2 : cols.remainder_comp[2] = cols.b[2] := eq_of_gate_eq_one hzeroResult e242
      have hr3 : cols.remainder_comp[3] = cols.b[3] := eq_of_gate_eq_one hzeroResult e244
      have hrEqB : cols.remainder_comp = cols.b := by
        apply Vector.ext; intro i hi; interval_cases i <;> assumption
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
      obtain ⟨hcAbsPos, hcAbsNeg⟩ :=
        signedAbs_of_asserts hcnegBit hir e247 e253 e259 e265 e286 e270 e272 e274 e276 haddC
      obtain ⟨hrAbsPos, hrAbsNeg⟩ :=
        signedAbs_of_asserts hrnegBit hir e250 e256 e262 e268 e288 e278 e280 e282 e284 haddR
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
      have hcarry0 := bool_of_mul_pred e309
      have hcarry1 := bool_of_mul_pred e311
      have hcarry2 := bool_of_mul_pred e313
      have hcarry3 := bool_of_mul_pred e315
      have hcarry4 := bool_of_mul_pred e317
      have hcarry5 := bool_of_mul_pred e319
      have hcarry6 := bool_of_mul_pred e321
      have hcarry7 := bool_of_mul_pred e323
      have hchain0 : cols.c_times_quotient[0] + cols.remainder_comp[0] =
          cols.b[0] + cols.carry[0] * 65536 := by
        rw [hov0] at e154; linear_combination e154
      have hchain1 : cols.c_times_quotient[1] + cols.remainder_comp[1] + cols.carry[0] =
          cols.b[1] + cols.carry[1] * 65536 := by
        rw [hov0] at e157; linear_combination e157
      have hchain2 : cols.c_times_quotient[2] + cols.remainder_comp[2] + cols.carry[1] =
          cols.b[2] + cols.carry[2] * 65536 := by
        rw [hov0] at e160; linear_combination e160
      have hchain3 : cols.c_times_quotient[3] + cols.remainder_comp[3] + cols.carry[2] =
          cols.b[3] + cols.carry[3] * 65536 := by
        rw [hov0] at e163; linear_combination e163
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
      have hcnz : ¬ (cols.c[0] = 0 ∧ cols.c[1] = 0 ∧ cols.c[2] = 0 ∧ cols.c[3] = 0) := by
        rintro ⟨z0, z1, z2, z3⟩
        apply hcZero
        rw [Word.toNat_def, z0, z1, z2, z3]
        simp
      have hcmp := absRemainder_lt_absC hir hcnz hisZero hltSpec
        e299 e300 e301 e302 e305 e307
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
        rw [hid]
        ring
      obtain ⟨hsgnPos, hsgnNeg⟩ := sign_conditions hbnegBit hrnegBit hE225 hE228Comp
        hcBVNe hidentity hlt
      apply Cases.Signed64Evidence.normal
      · simpa [hcEq] using hcBVNe
      · simpa [hbEq, hcEq, hqcEq, hrcEq] using hidentity
      · simpa [hcEq, hrcEq] using hlt
      · simpa [hbEq, hrcEq] using hsgnPos
      · simpa [hbEq, hrcEq] using hsgnNeg

end SP1Clean.DivRemChip
