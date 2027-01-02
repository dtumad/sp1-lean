module

public import SP1Clean.Proofs.Chips.DivRemChip.Defs
public import SP1Clean.Proofs.Chips.DivRemChip.Cases
import SP1Clean.Proofs.Chips.DivRemChip.Evidence.SignedCommon
import SP1Clean.Proofs.Chips.DivRemChip.Extract
import SP1Clean.Proofs.Chips.DivRemChip.Soundness

/-! # `DivRemChip` — signed low-32 evidence extraction

This is the circuit-independent `DIVW`/`REMW` family proof. It consumes the folded whole-row
contracts, proves that the arithmetic operands and results are sign extensions of their low halves,
and makes the overflow, division-by-zero, and normal signed Euclidean cases explicit. -/

public section

namespace SP1Clean.DivRemChip

open SP1Clean.DivRemContract

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

omit [Fact (2 ^ 24 < p)] in
/-- Selecting a `DIVW`/`REMW` case pins every one of the eight case flags: the six other-family
flags vanish and the two word-signed flags sum to one. Hoisting the eight-way case split out of
`signed32Evidence` keeps it off that proof's expanded assertion context, and returning the
three *derived* gate sums the row equations are actually rewritten by — rather than the eight raw
flag values — keeps the `linear_combination` recombination off it too. -/
private lemma signed32_flags {cols : Columns (ZMod p)} {case : Case}
    (hselected : Selected cols case) (hfamily : case.family = .signed32) :
    cols.is_divw + cols.is_remw = 1 ∧
      cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw = 1 ∧
      cols.is_div + cols.is_rem + cols.is_divw + cols.is_remw = 1 := by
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
    simp [hdiv, hrem, hdivw, hremw, hdivuw, hremuw]

/-- A sign-filled word inherits the low input limbs and has the sign of bit 31. -/
private lemma signedWord {x raw : Word (ZMod p)} {neg : ZMod p}
    (hraw : Word.isU64 raw) (h0 : x[0] = raw[0]) (h1 : x[1] = raw[1])
    (h2 : x[2] = neg * 65535) (h3 : x[3] = neg * 65535)
    (hbit : neg = if 32768 ≤ x[1].val then 1 else 0) :
    Word.isU64 x ∧
    x[2].val = (if 32768 ≤ x[1].val then 65535 else 0) ∧
    x[3].val = (if 32768 ≤ x[1].val then 65535 else 0) ∧
    neg = (if x.toBitVec64.msb then 1 else 0) := by
  have hf2 : x[2].val = if 32768 ≤ x[1].val then 65535 else 0 := by
    rw [h2, hbit]
    split <;> simp [val_65535_zmod_p]
  have hf3 : x[3].val = if 32768 ≤ x[1].val then 65535 else 0 := by
    rw [h3, hbit]
    split <;> simp [val_65535_zmod_p]
  obtain ⟨hr0, hr1, _, _⟩ := Word.lt_cases_of_isU64 hraw
  have hu : Word.isU64 x := Word.isU64_of_cases
    (by rw [h0]; exact hr0) (by rw [h1]; exact hr1)
    (by rw [hf2]; split <;> decide) (by rw [hf3]; split <;> decide)
  refine ⟨hu, hf2, hf3, ?_⟩
  rw [hbit]
  refine if_congr ?_ rfl rfl
  rw [toBitVec64_msb_iff hu, hf3]
  split <;> omega

omit [Fact (2 ^ 24 < p)] in
/-- For signed word opcodes the computational outputs use the same sign fill
as the architectural outputs. -/
private lemma signedWordResults {cols : Columns (ZMod p)}
    (hown : DivRemCore.OwnAssertsHold cols) (hsigned32 : cols.is_divw + cols.is_remw = 1)
    (hword : cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw = 1) :
    cols.quotient_comp = cols.quotient ∧ cols.remainder_comp = cols.remainder := by
  obtain ⟨operands, _, _⟩ := ownAssertionGroups hown
  simp only [operandAsserts, List.forall_mem_cons] at operands
  project_assertions operands into
      _, _, _, _, _, _, _, _, _, _, _, _,
      e48, e49, _, e54, e57, _, _, e64, e67, _, e70, e71,
      _, e76, e79, _, _, e86, e89, _
  constructor
  · apply Vector.ext
    intro i hi
    interval_cases i
    · exact sub_eq_zero.mp e48
    · exact sub_eq_zero.mp e49
    · exact (eq_of_gate_eq_one hsigned32 e54).trans (eq_of_gate_eq_one hword e57).symm
    · exact (eq_of_gate_eq_one hsigned32 e64).trans (eq_of_gate_eq_one hword e67).symm
  · apply Vector.ext
    intro i hi
    interval_cases i
    · exact sub_eq_zero.mp e70
    · exact sub_eq_zero.mp e71
    · exact (eq_of_gate_eq_one hsigned32 e76).trans (eq_of_gate_eq_one hword e79).symm
    · exact (eq_of_gate_eq_one hsigned32 e86).trans (eq_of_gate_eq_one hword e89).symm

/-- Overflow comparisons use the low halves of the raw source registers. The
source equations identify them with the low halves of the arithmetic operands. -/
private lemma signedWordOverflow {cols : Columns (ZMod p)}
    (hown : DivRemCore.OwnAssertsHold cols)
    (hcompare : DivRemCompare.CompareSpec (DivRemCompare.Inputs.ofCols cols))
    (hword : cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw = 1)
    (hbU : Word.isU64 cols.b) (hcU : Word.isU64 cols.c)
    (hovProduct : cols.is_overflow_b.is_diff_zero.result *
      cols.is_overflow_c.is_diff_zero.result = 1) :
    BitVec.extractLsb 31 0 cols.b.toBitVec64 = BitVec.intMin 32 ∧
    BitVec.extractLsb 31 0 cols.c.toBitVec64 = -1#32 := by
  obtain ⟨operands, _, _⟩ := ownAssertionGroups hown
  simp only [operandAsserts, List.forall_mem_cons] at operands
  project_assertions operands into
      _, _, _, _, e20, e21, e22, e23, _
  simp only [DivRemCompare.CompareSpec, DivRemCompare.Inputs.ofCols] at hcompare
  project_assertions hcompare into
      _, _, hovbLow, hovcLow, _
  have hbRaw0 := sub_eq_zero.mp e20
  have hcRaw0 := sub_eq_zero.mp e21
  have hbRaw1 := sub_eq_zero.mp e22
  have hcRaw1 := sub_eq_zero.mp e23
  have hovb : IsEqualWordOperation.Spec
      ⟨#v[cols.b[0], cols.b[1], 0, 0], #v[0, 32768, 0, 0],
        cols.is_overflow_b,
        cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw⟩ := by
    simpa only [hbRaw0, hbRaw1] using hovbLow
  have hovc : IsEqualWordOperation.Spec
      ⟨#v[cols.c[0], cols.c[1], 0, 0], #v[65535, 65535, 0, 0],
        cols.is_overflow_c,
        cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw⟩ := by
    simpa only [hcRaw0, hcRaw1] using hovcLow
  exact overflow_of_iseqword_word hbU hcU hword hovb hovc hovProduct

/-- The folded DivRem row contracts imply explicit signed-word evidence for either `DIVW` or `REMW`.
The output-routing equality is deliberately left to the uniform row assembler. -/
theorem signed32Evidence {input : Inputs (ZMod p)} {cols : Columns (ZMod p)} {case : Case}
    (hbReadU : Word.isU64 input.op_b_val) (hcReadU : Word.isU64 input.op_c_val)
    (hcore : DivRemCore.CoreSpec cols)
    (hcompare : DivRemCompare.CompareSpec (DivRemCompare.Inputs.ofCols cols))
    (hreal : input.is_real = 1) (hinputReal : cols.is_real = input.is_real)
    (hadapter : cols.adapter = input.adapter)
    (hselected : Selected cols case) (hfamily : case.family = .signed32) :
    Cases.FamilyEvidence case.family (Word.toBitVec64 input.op_b_val)
      (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 cols.quotient)
      (Word.toBitVec64 cols.remainder) := by
  obtain ⟨hproduct, hown, _hselection, hrange⟩ := hcore
  have hir : cols.is_real = 1 := hinputReal.trans hreal
  obtain ⟨hdivZero, hbound⟩ := divisorCases hir hown hcompare
  have hlow := lowCarryChain hown
  have hoverflow := overflowOutputs hown
  have hremainder := signedRemainder hir hown hcompare
  obtain ⟨hsigned32, hword, hsigned⟩ := signed32_flags hselected hfamily
  have houtputs := wordOutputs hown hcompare
  have hoverflowInputs := signedWordOverflow hown hcompare hword
  obtain ⟨hqcEq, hrcEq⟩ := signedWordResults hown hsigned32 hword
  obtain ⟨operands, _, checks⟩ := ownAssertionGroups hown
  simp only [operandAsserts, List.forall_mem_cons] at operands
  project_assertions operands into
      _, e15, e17, e19, e20, e21, e22, e23, e29, e35, e41, e47,
      _, _, _, _, e57, _, _, _, e67, _, _, _,
      _, _, e79, _, _, _, e89, _
  simp only [checkAsserts, List.forall_mem_cons] at checks
  project_assertions checks into
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, e341, _
  simp only [DivRemCompare.CompareSpec, DivRemCompare.Inputs.ofCols] at hcompare
  project_assertions hcompare into
      _, _, _, _, _, _, _, _, _, _,
      _, hmsbB1, hmsbC1, hmsbR1, hmsbQ1
  have hbRaw1 := sub_eq_zero.mp e22
  have hcRaw1 := sub_eq_zero.mp e23
  rw [hadapter] at e20 e21 e22 e23 e29 e35 e41 e47
  have hb0 : cols.b[0] = input.op_b_val[0] := (sub_eq_zero.mp e20).symm
  have hb1 : cols.b[1] = input.op_b_val[1] := (sub_eq_zero.mp e22).symm
  have hc0 : cols.c[0] = input.op_c_val[0] := (sub_eq_zero.mp e21).symm
  have hc1 : cols.c[1] = input.op_c_val[1] := (sub_eq_zero.mp e23).symm
  have hbmsb : cols.b_msb.msb = if 32768 ≤ cols.b[1].val then 1 else 0 := by
    simpa only [hbRaw1] using hmsbB1.2 hword
  have hcmsb : cols.c_msb.msb = if 32768 ≤ cols.c[1].val then 1 else 0 := by
    simpa only [hcRaw1] using hmsbC1.2 hword
  have hbnegEq : cols.b_neg = cols.b_msb.msb := by
    rw [hsigned] at e15; linear_combination -e15
  have hcnegEq : cols.c_neg = cols.c_msb.msb := by
    rw [hsigned] at e19; linear_combination -e19
  have hrnegEq : cols.rem_neg = cols.rem_msb.msb := by
    rw [hsigned] at e17; linear_combination -e17
  have hb2 : cols.b[2] = cols.b_neg * 65535 := by
    rw [hword] at e29; linear_combination e29
  have hb3 : cols.b[3] = cols.b_neg * 65535 := by
    rw [hword] at e41; linear_combination e41
  have hc2 : cols.c[2] = cols.c_neg * 65535 := by
    rw [hword] at e35; linear_combination e35
  have hc3 : cols.c[3] = cols.c_neg * 65535 := by
    rw [hword] at e47; linear_combination e47
  obtain ⟨hbU, hbf2, hbf3, hbnegBit⟩ :=
    signedWord hbReadU hb0 hb1 hb2 hb3 (hbnegEq.trans hbmsb)
  obtain ⟨hcU, hcf2, hcf3, hcnegBit⟩ :=
    signedWord hcReadU hc0 hc1 hc2 hc3 (hcnegEq.trans hcmsb)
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
  have hqmsb := hmsbQ1.2 hword
  have hrmsb := hmsbR1.2 hword
  have hqcU : Word.isU64 cols.quotient_comp := hqcEq ▸ hquotU
  have hrcU : Word.isU64 cols.remainder_comp := hrcEq ▸ hremU
  have hqf2 : cols.quotient_comp[2].val =
      if 32768 ≤ cols.quotient_comp[1].val then 65535 else 0 := by
    rw [hqcEq, eq_of_gate_eq_one hword e57, hqmsb]
    split <;> simp [val_65535_zmod_p]
  have hqf3 : cols.quotient_comp[3].val =
      if 32768 ≤ cols.quotient_comp[1].val then 65535 else 0 := by
    rw [hqcEq, eq_of_gate_eq_one hword e67, hqmsb]
    split <;> simp [val_65535_zmod_p]
  have hrf2 : cols.remainder_comp[2].val =
      if 32768 ≤ cols.remainder_comp[1].val then 65535 else 0 := by
    rw [hrcEq, eq_of_gate_eq_one hword e79, hrmsb]
    split <;> simp [val_65535_zmod_p]
  have hrf3 : cols.remainder_comp[3].val =
      if 32768 ≤ cols.remainder_comp[1].val then 65535 else 0 := by
    rw [hrcEq, eq_of_gate_eq_one hword e89, hrmsb]
    split <;> simp [val_65535_zmod_p]
  obtain ⟨hqArch, hrArch⟩ := houtputs hword hquotU hremU hqcU hrcU
  have hbLow := toBitVec64_extractLsb hbU hbReadU hb0 hb1
  have hcLow := toBitVec64_extractLsb hcU hcReadU hc0 hc1
  have habsCU : Word.isU64 cols.abs_c := Word.isU64_of_cases
    (habsCRange 0 (by norm_num)) (habsCRange 1 (by norm_num))
    (habsCRange 2 (by norm_num)) (habsCRange 3 (by norm_num))
  have habsRU : Word.isU64 cols.abs_remainder := Word.isU64_of_cases
    (habsRRange 0 (by norm_num)) (habsRRange 1 (by norm_num))
    (habsRRange 2 (by norm_num)) (habsRRange 3 (by norm_num))
  rw [hfamily]
  change ∃ quotient32 remainder32 : BitVec 32,
    Word.toBitVec64 cols.quotient = BitVec.signExtend 64 quotient32 ∧
    Word.toBitVec64 cols.remainder = BitVec.signExtend 64 remainder32 ∧
    Cases.Signed32Evidence (Word.toBitVec64 input.op_b_val)
      (Word.toBitVec64 input.op_c_val) quotient32 remainder32
  refine ⟨BitVec.extractLsb 31 0 (Word.toBitVec64 cols.quotient_comp),
    BitVec.extractLsb 31 0 (Word.toBitVec64 cols.remainder_comp), hqArch, hrArch, ?_⟩
  by_cases hov : cols.is_overflow = 1
  · obtain ⟨hovProduct, hqEqB, hrEqZero⟩ := hoverflow hov hsigned
    obtain ⟨hbMin, hcNegOne⟩ :=
      hoverflowInputs hbU hcU hovProduct
    apply Cases.Signed32Evidence.overflow
    · rw [← hbLow]
      exact hbMin
    · rw [← hcLow]
      exact hcNegOne
    · rw [hqcEq, hqEqB, hbLow]
    · have hrZero : Word.toBitVec64 cols.remainder_comp = 0#64 := by
        rw [hrcEq, hrEqZero]
        norm_num [Word.toBitVec64, Word.toNat_def]
      exact congrArg (BitVec.extractLsb 31 0) hrZero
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
      apply Cases.Signed32Evidence.divisorZero
      · exact hcLow.symm.trans (congrArg (BitVec.extractLsb 31 0) hcBVZero)
      · rw [hqcEq]
        exact congrArg (BitVec.extractLsb 31 0) hqNegOne
      · rw [hrEqB, hbLow]
    · have hrnegLow : cols.rem_neg =
          if 32768 ≤ cols.remainder_comp[1].val then 1 else 0 := by
        rw [hrnegEq, hrmsb, hrcEq]
      have hrnegBit : cols.rem_neg =
          if (Word.toBitVec64 cols.remainder_comp).msb then 1 else 0 := by
        rw [hrnegLow]
        refine if_congr ?_ rfl rfl
        rw [toBitVec64_msb_iff hrcU, hrf3]
        split <;> omega
      have hctqLoU : Word.isU64 (#v[cols.c_times_quotient[0], cols.c_times_quotient[1],
          cols.c_times_quotient[2], cols.c_times_quotient[3]] : Word (ZMod p)) :=
        Word.isU64_of_cases (hctqRange 0 (by norm_num)) (hctqRange 1 (by norm_num))
          (hctqRange 2 (by norm_num)) (hctqRange 3 (by norm_num))
      unfold DivRemCore.ProductSpec at hproduct
      obtain ⟨hmulLo, _⟩ := hproduct
      have hlo := mul_lo_spec hmulLo hir
      obtain ⟨hcarry0, hcarry1, hcarry2, hcarry3, hchain0, hchain1, hchain2, hchain3⟩ :=
        hlow hov0
      let carryLo : Vector (ZMod p) 4 :=
        #v[cols.carry[0], cols.carry[1], cols.carry[2], cols.carry[3]]
      have hid := euclid_identity_word_signed (carry := carryLo) hctqLoU hbU hcU hqcU hrcU
        hbf2 hbf3 hcf2 hcf3 hqf2 hqf3 hrf2 hrf3
        hcarry0 hcarry1 hcarry2 hcarry3 hchain0 hchain1 hchain2 hchain3 hlo
      obtain ⟨hcBVNe, hidentity, hlt, hsgnPos, hsgnNeg⟩ :=
        hremainder hremU hrcEq habsCU habsRU hcU hcZero (hbound hcZero)
          hbnegBit hcnegBit hrnegBit hid
      have hbp := toInt_eq_extractLsb_of_signfill hbU hbf2 hbf3
      have hcp := toInt_eq_extractLsb_of_signfill hcU hcf2 hcf3
      have hqp := toInt_eq_extractLsb_of_signfill hqcU hqf2 hqf3
      have hrp := toInt_eq_extractLsb_of_signfill hrcU hrf2 hrf3
      have hcLowNe : BitVec.extractLsb 31 0 (Word.toBitVec64 cols.c) ≠ 0#32 := by
        intro hzero
        apply hcBVNe
        rw [word_eq_signExtend_lo hcU hcf2 hcf3, hzero]
        rfl
      apply Cases.Signed32Evidence.normal
      · rw [← hcLow]
        exact hcLowNe
      · rw [← hbLow, ← hcLow, ← hbp, ← hcp, ← hqp, ← hrp]
        exact hidentity
      · rw [← hcLow, ← hcp, ← hrp]
        exact hlt
      · rw [← hbLow, ← hbp, ← hrp]
        exact hsgnPos
      · rw [← hbLow, ← hbp, ← hrp]
        exact hsgnNeg

end SP1Clean.DivRemChip
