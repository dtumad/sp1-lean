/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Semantics.ISA.RV64
public import SP1Clean.Circuits.Gadgets.U16MSB
public import SP1Clean.Math.ShiftBounds
public import SP1Clean.Native.Operations.ShiftRightOperation.Core
import SP1Clean.Proofs.Chips.ShiftRightChip.Core
import SP1Clean.Proofs.Chips.ShiftRightChip.Dispatch
import SP1Clean.Proofs.Chips.ShiftRightChip.Flags
import SP1Clean.Proofs.Chips.ShiftRightChip.Math

/-! # Shared right-shift row proofs

Every variant selects its placed limbs from bounded reassembled pieces or sign
fills. The shared result bound also supplies the operand for the word MSB gadget.
-/

public section

namespace SP1Clean.ShiftRightChip

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Placing the four reassembled limbs is independent of whether the shift
is logical or arithmetic. Only the high partial limb and the padding depend
on the source sign. -/
private lemma CoreSpec.fullPlacement {cols : Columns (ZMod p)} (hcore : CoreSpec cols)
    (active : cols.is_srl + cols.is_sra + cols.is_srlw + cols.is_sraw = 1)
    (full : cols.is_srl + cols.is_sra = 1) :
    let high := cols.limb_result[3] + (cols.b_msb.msb * 65536 - cols.sra_msb_v0123)
    let pad := cols.b_msb.msb * 65535
    (cols.c_bits[4] = 0 ∧ cols.c_bits[5] = 0 ∧
      cols.a = #v[cols.limb_result[0], cols.limb_result[1], cols.limb_result[2], high]) ∨
    (cols.c_bits[4] = 1 ∧ cols.c_bits[5] = 0 ∧
      cols.a = #v[cols.limb_result[1], cols.limb_result[2], high, pad]) ∨
    (cols.c_bits[4] = 0 ∧ cols.c_bits[5] = 1 ∧ cols.a = #v[cols.limb_result[2], high, pad, pad]) ∨
    (cols.c_bits[4] = 1 ∧ cols.c_bits[5] = 1 ∧ cols.a = #v[high, pad, pad, pad]) := by
  obtain ⟨-, -, -, -, -, b4, b5, s0, -, s1, -, s2, -, s3, -, onehot,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, -⟩ := hcore
  rw [active, one_mul] at onehot
  simp only [full, mul_one] at s0 s1 s2 s3
  rw [full, one_mul] at o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15
  rcases ShiftBounds.limbSelector (bool_of_mul_pred b4) (bool_of_mul_pred b5) s0 s1 s2 s3
      (sub_eq_zero.mp onehot) with
    ⟨lo, hi, sel⟩ | ⟨lo, hi, sel⟩ | ⟨lo, hi, sel⟩ | ⟨lo, hi, sel⟩
  · refine Or.inl ⟨lo, hi, ?_⟩
    rw [sel, one_mul] at o0 o1 o2 o3
    rw [← Word.eta cols.a, sub_eq_zero.mp o0, sub_eq_zero.mp o1, sub_eq_zero.mp o2, sub_eq_zero.mp o3]
  · refine Or.inr (Or.inl ⟨lo, hi, ?_⟩)
    rw [sel, one_mul] at o4 o5 o6 o7
    rw [← Word.eta cols.a, sub_eq_zero.mp o4, sub_eq_zero.mp o5, sub_eq_zero.mp o6, sub_eq_zero.mp o7]
  · refine Or.inr (Or.inr (Or.inl ⟨lo, hi, ?_⟩))
    rw [sel, one_mul] at o8 o9 o10 o11
    rw [← Word.eta cols.a, sub_eq_zero.mp o8, sub_eq_zero.mp o9, sub_eq_zero.mp o10, sub_eq_zero.mp o11]
  · refine Or.inr (Or.inr (Or.inr ⟨lo, hi, ?_⟩))
    rw [sel, one_mul] at o12 o13 o14 o15
    rw [← Word.eta cols.a, sub_eq_zero.mp o12, sub_eq_zero.mp o13, sub_eq_zero.mp o14, sub_eq_zero.mp o15]

/-- **SRLW/SRAW result range** (`e13 = is_srlw + is_sraw = 1`). The byte shift is `cb4 ∈ {0,1}` (so only
`su0`/`su1` are hot); `a0`/`a1` come from the low-two placement asserts (`lr0`, the sign-fill `lr1f`,
`bmsbFill`); `a2 = a3 = srwmsb·65535` (the de-gated word sign fill). The `srw_msb` bit is supplied by
`hsrw_of` (the `U16MSB` gadget, which needs the just-derived `a1 < 2^16`). Every result limb is a `u16`. -/
lemma srlw_sraw_a_isU64 {e13 cb4 a0 a1 a2 a3 su0 su1 su2 su3 lr0 lr1f bmsbFill srwmsb : ZMod p}
    (he13 : e13 = 1) (hcb4 : cb4 = 0 ∨ cb4 = 1)
    (hs0sel : su0 * (cb4 - 0) = 0) (hs1sel : su1 * (cb4 - 1) = 0)
    (hs2sel : su2 * (cb4 - 2) = 0) (hs3sel : su3 * (cb4 - 3) = 0)
    (hsum : su0 + su1 + su2 + su3 = 1)
    (hb0 : lr0.val < 2 ^ 16) (hb1f : lr1f.val < 2 ^ 16) (hbm : bmsbFill.val < 2 ^ 16)
    (hsrw_of : a1.val < 2 ^ 16 → srwmsb = 0 ∨ srwmsb = 1)
    (hw0 : e13 * (su0 * (a0 - lr0)) = 0) (hw1 : e13 * (su0 * (a1 - lr1f)) = 0)
    (hw2 : e13 * (su1 * (a0 - lr1f)) = 0) (hw3 : e13 * (su1 * (a1 - bmsbFill)) = 0)
    (hw4 : e13 * (a2 - srwmsb * 65535) = 0) (hw5 : e13 * (a3 - srwmsb * 65535) = 0) :
    a0.val < 2 ^ 16 ∧ a1.val < 2 ^ 16 ∧ a2.val < 2 ^ 16 ∧ a3.val < 2 ^ 16 := by
  subst he13
  simp only [one_mul] at hw0 hw1 hw2 hw3 hw4 hw5
  have ha2 : a2 = srwmsb * 65535 := sub_eq_zero.mp hw4
  have ha3 : a3 = srwmsb * 65535 := sub_eq_zero.mp hw5
  have low : a0.val < 2 ^ 16 ∧ a1.val < 2 ^ 16 := by
    rcases ShiftBounds.wordSelector hcb4 hs0sel hs1sel hs2sel hs3sel hsum with
      ⟨-, hs0⟩ | ⟨-, hs1⟩
    · rw [hs0, one_mul] at hw0 hw1
      exact ⟨by rw [sub_eq_zero.mp hw0]; exact hb0, by rw [sub_eq_zero.mp hw1]; exact hb1f⟩
    · rw [hs1, one_mul] at hw2 hw3
      exact ⟨by rw [sub_eq_zero.mp hw2]; exact hb1f, by rw [sub_eq_zero.mp hw3]; exact hbm⟩
  obtain ⟨ha0, ha1⟩ := low
  have hsrwfill := ShiftBounds.signFill_lt (hsrw_of ha1)
  exact ⟨ha0, ha1, by rw [ha2]; exact hsrwfill, by rw [ha3]; exact hsrwfill⟩

open ShiftBounds (withinLimb)

/-- On any active right shift the value committed to RegisterWrite is a word. The low
part of limb zero is discarded. The other seven Byte lookups bound the surviving parts
before the selectors place them and the MSB gadgets supply the sign bits. -/
lemma CoreSpec.result_isU64 {cols : Columns (ZMod p)} (hcore : CoreSpec cols)
    (hsrc : cols.adapter.op_b_memory.prev_value.isU64)
    (hmsb : U16MSBOperation.circuit.Assumptions
        ⟨cols.adapter.op_b_memory.prev_value[3], cols.b_msb, cols.is_sra⟩ →
      U16MSBOperation.circuit.Spec ⟨cols.adapter.op_b_memory.prev_value[3], cols.b_msb, cols.is_sra⟩)
    (hword : U16MSBOperation.circuit.Assumptions ⟨cols.a[1], cols.srw_msb, cols.is_srlw + cols.is_sraw⟩ →
      U16MSBOperation.circuit.Spec ⟨cols.a[1], cols.srw_msb, cols.is_srlw + cols.is_sraw⟩)
    (hsrl : cols.is_srl * (cols.is_srl - 1) = 0)
    (hsra : cols.is_sra * (cols.is_sra - 1) = 0)
    (hsrlw : cols.is_srlw * (cols.is_srlw - 1) = 0)
    (hsraw : cols.is_sraw * (cols.is_sraw - 1) = 0)
    (active : cols.is_srl + cols.is_sra + cols.is_srlw + cols.is_sraw = 1)
    (hhi0 : ByteRowSpec ⟨6, cols.higher_limb[0], 16 - withinLimb cols.c_bits, 0⟩)
    (hlo1 : ByteRowSpec ⟨6, cols.lower_limb[1], withinLimb cols.c_bits, 0⟩)
    (hhi1 : ByteRowSpec ⟨6, cols.higher_limb[1], 16 - withinLimb cols.c_bits, 0⟩)
    (hlo2 : ByteRowSpec ⟨6, cols.lower_limb[2], withinLimb cols.c_bits, 0⟩)
    (hhi2 : ByteRowSpec ⟨6, cols.higher_limb[2], 16 - withinLimb cols.c_bits, 0⟩)
    (hlo3 : ByteRowSpec ⟨6, cols.lower_limb[3], withinLimb cols.c_bits, 0⟩)
    (hhi3 : ByteRowSpec ⟨6, cols.higher_limb[3], 16 - withinLimb cols.c_bits, 0⟩) :
    Word.isU64 cols.a := by
  have placement := CoreSpec.fullPlacement hcore active
  obtain ⟨-, b0, b1, b2, b3, b4, -,
    s0w, -, s1w, -, s2w, -, s3w, -, onehot, v01, v012, v0123,
    -, -, split2, -, lr0, lr1, lr2, lr3, -, fill, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    w0, w1, w2, w3, w4, w5, -⟩ := hcore
  have bit0 := bool_of_mul_pred b0
  have bit1 := bool_of_mul_pred b1
  have bit2 := bool_of_mul_pred b2
  have bit3 := bool_of_mul_pred b3
  have ev01 := sub_eq_zero.mp v01
  have ev012 := sub_eq_zero.mp v012
  have ev0123 := sub_eq_zero.mp v0123
  simp only [sub_eq_add_neg] at ev01 ev012 ev0123
  have hi0 := byteRowSpec_range_val hhi0
  have lo1 := byteRowSpec_range_val hlo1
  have hi1 := byteRowSpec_range_val hhi1
  have lo2 := byteRowSpec_range_val hlo2
  have hi2 := byteRowSpec_range_val hhi2
  have lo3 := byteRowSpec_range_val hlo3
  simp only [ShiftBounds.withinLimb_eq] at hi0 lo1 hi1 lo2 hi2 lo3
  rw [active, one_mul] at onehot
  have sum := sub_eq_zero.mp onehot
  have msb : cols.b_msb.msb = 0 ∨ cols.b_msb.msb = 1 :=
    (hmsb ⟨fun _ => hsrc 3, bool_of_mul_pred hsra⟩).1
  have hsign : (cols.b_msb.msb * 65535).val < 2 ^ 16 := ShiftBounds.signFill_lt msb
  have bound0 : cols.limb_result[0].val < 2 ^ 16 := by
    rw [sub_eq_zero.mp lr0]
    exact ShiftRightMath.limb_result_lt bit0 bit1 bit2 bit3 ev01 ev012 ev0123 hi0 lo1
  -- Both widths sign-fill the highest surviving limb in exactly the same way.
  have filled {x : ZMod p} (hx : x.val < 2 ^ (16 - withinLimb cols.c_bits).val) :
      (x + (cols.b_msb.msb * 65536 - cols.sra_msb_v0123)).val < 2 ^ 16 := by
    rw [sub_eq_zero.mp fill]
    simp only [ShiftBounds.withinLimb_eq] at hx
    rcases msb with h | h
    · simp only [h, zero_mul, sub_zero, add_zero]
      have bound := ShiftRightMath.limb_result_lt (ll := 0) bit0 bit1 bit2 bit3 ev01 ev012 ev0123 hx
        (by rw [ZMod.val_zero]; positivity)
      rw [zero_mul, add_zero] at bound
      exact bound
    · rw [h, one_mul, one_mul, show (65536 : ZMod p) = ((65536 : ℕ) : ZMod p) by push_cast; rfl]
      exact ShiftRightMath.sign_fill_lt bit0 bit1 bit2 bit3 ev01 ev012 ev0123 hx
  suffices cols.a[0].val < 2 ^ 16 ∧ cols.a[1].val < 2 ^ 16 ∧
      cols.a[2].val < 2 ^ 16 ∧ cols.a[3].val < 2 ^ 16 by
    exact Word.isU64_of_cases this.1 this.2.1 this.2.2.1 this.2.2.2
  rcases pair_flag (bool_of_mul_pred hsrl) (bool_of_mul_pred hsra)
      (bool_of_mul_pred hsrlw) (bool_of_mul_pred hsraw) (Or.inr active) with word | word
  · have full : cols.is_srl + cols.is_sra = 1 := by linear_combination active - word
    have bound1 : cols.limb_result[1].val < 2 ^ 16 := by
      rw [sub_eq_zero.mp lr1]
      exact ShiftRightMath.limb_result_lt bit0 bit1 bit2 bit3 ev01 ev012 ev0123 hi1 lo2
    have bound2 : cols.limb_result[2].val < 2 ^ 16 := by
      rw [sub_eq_zero.mp lr2]
      exact ShiftRightMath.limb_result_lt bit0 bit1 bit2 bit3 ev01 ev012 ev0123 hi2 lo3
    have bound3 : (cols.limb_result[3] + (cols.b_msb.msb * 65536 - cols.sra_msb_v0123)).val < 2 ^ 16 := by
      rw [sub_eq_zero.mp lr3]
      exact filled (byteRowSpec_range_val hhi3)
    rcases placement full with ⟨-, -, out⟩ | ⟨-, -, out⟩ | ⟨-, -, out⟩ | ⟨-, -, out⟩
    · rw [out]; exact ⟨bound0, bound1, bound2, bound3⟩
    · rw [out]; exact ⟨bound1, bound2, bound3, hsign⟩
    · rw [out]; exact ⟨bound2, bound3, hsign, hsign⟩
    · rw [out]; exact ⟨bound3, hsign, hsign, hsign⟩
  · have full : cols.is_srl + cols.is_sra = 0 := by linear_combination active - word
    -- The inactive upper half forces the carry from limb two into limb one to vanish.
    rw [full, mul_zero, zero_sub, neg_eq_zero] at split2
    obtain ⟨-, lo2zero⟩ := ShiftRightMath.higher_lower_zero bit0 bit1 bit2 bit3 ev01 ev012 ev0123
      hi2 lo2 split2
    have bound1 : (cols.limb_result[1] + (cols.b_msb.msb * 65536 - cols.sra_msb_v0123)).val < 2 ^ 16 := by
      rw [sub_eq_zero.mp lr1, lo2zero, zero_mul, add_zero]
      exact filled (byteRowSpec_range_val hhi1)
    have wordBit : cols.a[1].val < 2 ^ 16 → cols.srw_msb.msb = 0 ∨ cols.srw_msb.msb = 1 :=
      fun ha1 => (hword ⟨fun _ => ha1, Or.inr word⟩).1
    simp only [full, mul_zero, add_zero] at s0w s1w s2w s3w
    exact srlw_sraw_a_isU64 word (bool_of_mul_pred b4) s0w s1w s2w s3w sum
      bound0 bound1 hsign wordBit w0 w1 w2 w3 w4 w5

/-- A word right shift is determined by the low five shift bits and the source sign
bit. SRLW and nonnegative SRAW use the same quotient. Negative SRAW uses the quotient
of the complemented low word. All three paths sign-extend the second result limb. -/
lemma CoreSpec.wordSemantics {cols : Columns (ZMod p)} (hcore : CoreSpec cols)
    (hsrc : cols.adapter.op_b_memory.prev_value.isU64)
    (hcount : cols.adapter.op_c_memory.prev_value.isU64)
    (hreg : cols.a.isU64)
    (hmsb : U16MSBOperation.circuit.Assumptions
        ⟨cols.adapter.op_b_memory.prev_value[1], cols.b_msb, cols.is_sraw⟩ →
      U16MSBOperation.circuit.Spec ⟨cols.adapter.op_b_memory.prev_value[1], cols.b_msb, cols.is_sraw⟩)
    (hword : U16MSBOperation.circuit.Assumptions ⟨cols.a[1], cols.srw_msb, cols.is_srlw + cols.is_sraw⟩ →
      U16MSBOperation.circuit.Spec ⟨cols.a[1], cols.srw_msb, cols.is_srlw + cols.is_sraw⟩)
    (hsrl : cols.is_srl = 0) (hsra : cols.is_sra = 0)
    (active : cols.is_srl + cols.is_sra + cols.is_srlw + cols.is_sraw = 1)
    (count : ByteRowSpec (p := p) ⟨6, (cols.adapter.op_c_memory.prev_value[0] -
      (withinLimb cols.c_bits + cols.c_bits[4] * (16 : ZMod p) + cols.c_bits[5] * (32 : ZMod p))) * (64 : ZMod p)⁻¹, 10, 0⟩)
    (hlo0 : ByteRowSpec ⟨6, cols.lower_limb[0], withinLimb cols.c_bits, 0⟩)
    (hhi0 : ByteRowSpec ⟨6, cols.higher_limb[0], 16 - withinLimb cols.c_bits, 0⟩)
    (hlo1 : ByteRowSpec ⟨6, cols.lower_limb[1], withinLimb cols.c_bits, 0⟩)
    (hhi1 : ByteRowSpec ⟨6, cols.higher_limb[1], 16 - withinLimb cols.c_bits, 0⟩)
    (hlo2 : ByteRowSpec ⟨6, cols.lower_limb[2], withinLimb cols.c_bits, 0⟩)
    (hhi2 : ByteRowSpec ⟨6, cols.higher_limb[2], 16 - withinLimb cols.c_bits, 0⟩) :
    (cols.is_srlw = 1 → Word.toBitVec64 cols.a =
      RV64.srlw (Word.toBitVec64 cols.adapter.op_c_memory.prev_value)
        (Word.toBitVec64 cols.adapter.op_b_memory.prev_value)) ∧
    (cols.is_sraw = 1 → Word.toBitVec64 cols.a =
      RV64.sraw (Word.toBitVec64 cols.adapter.op_c_memory.prev_value)
        (Word.toBitVec64 cols.adapter.op_b_memory.prev_value)) := by
  obtain ⟨-, b0, b1, b2, b3, b4, b5, s0, -, s1, -, s2, -, s3, -, onehot,
    v01, v012, v0123, split0, split1, split2, -, lr0, lr1, -, -, logicalSign, fill, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    w0, w1, w2, w3, w4, w5, -⟩ := hcore
  have bit0 := bool_of_mul_pred b0
  have bit1 := bool_of_mul_pred b1
  have bit2 := bool_of_mul_pred b2
  have bit3 := bool_of_mul_pred b3
  have bit4 := bool_of_mul_pred b4
  have ev01 := sub_eq_zero.mp v01
  have ev012 := sub_eq_zero.mp v012
  have ev0123 := sub_eq_zero.mp v0123
  simp only [sub_eq_add_neg] at ev01 ev012 ev0123
  have lo0 := byteRowSpec_range_val hlo0
  have hi0 := byteRowSpec_range_val hhi0
  have lo1 := byteRowSpec_range_val hlo1
  have hi1 := byteRowSpec_range_val hhi1
  have lo2 := byteRowSpec_range_val hlo2
  have hi2 := byteRowSpec_range_val hhi2
  simp only [ShiftBounds.withinLimb_eq] at lo0 hi0 lo1 hi1 lo2 hi2
  have shift : cols.adapter.op_c_memory.prev_value[0].val % 32 =
      (cols.c_bits[0] + cols.c_bits[1] * 2 + cols.c_bits[2] * 4 +
        cols.c_bits[3] * 8 + cols.c_bits[4] * 16).val := by
    refine ShiftRightMath.is_mod_32 bit0 bit1 bit2 bit3 bit4 (bool_of_mul_pred b5) (hcount 0) ?_
    have bound := (byteRowSpec_range (n := 10) _ (by decide)).mp count
    rw [ShiftBounds.withinLimb_eq, show (2 : ℕ) ^ 10 = 1024 by norm_num] at bound
    exact bound
  -- Only two source limbs survive. The disabled third split contributes no carry.
  have dec0 := sub_eq_zero.mp split0
  have dec1 := sub_eq_zero.mp split1
  have cast16 : (65536 : ZMod p) = ((65536 : ℕ) : ZMod p) := by push_cast; rfl
  rw [hsrl, hsra, zero_add, mul_zero, zero_sub, neg_eq_zero] at split2
  obtain ⟨-, lo2zero⟩ := ShiftRightMath.higher_lower_zero bit0 bit1 bit2 bit3 ev01 ev012 ev0123
    hi2 lo2 split2
  have result0 := sub_eq_zero.mp lr0
  have result1 := sub_eq_zero.mp lr1
  rw [lo2zero, zero_mul, add_zero] at result1
  have word : cols.is_srlw + cols.is_sraw = 1 := by simpa only [hsrl, hsra, zero_add] using active
  rw [active, one_mul] at onehot
  simp only [hsrl, hsra, mul_zero, add_zero] at s0 s1 s2 s3
  have position := ShiftBounds.wordSelector bit4 s0 s1 s2 s3 (sub_eq_zero.mp onehot)
  rw [word, one_mul] at w0 w1 w2 w3 w4 w5
  have msb := (hword ⟨fun _ => hreg 1, Or.inr word⟩).2 word
  have logical (sign : cols.b_msb.msb = 0) :
      (HWord.toBitVec32 #v[cols.a[0], cols.a[1]]).toNat =
        (HWord.toBitVec32 #v[cols.adapter.op_b_memory.prev_value[0],
          cols.adapter.op_b_memory.prev_value[1]]).toNat / 2 ^ (cols.adapter.op_c_memory.prev_value[0].val % 32) := by
    rw [shift]
    simp only [sub_eq_zero.mp fill, sign, zero_mul, sub_zero, add_zero] at w1 w2 w3
    rcases position with ⟨bit, sel⟩ | ⟨bit, sel⟩
    · rw [sel, one_mul] at w0 w1
      rw [sub_eq_zero.mp w0, sub_eq_zero.mp w1, result0, result1]
      exact ShiftRightMath.srlw_dispatch_0 bit0 bit1 bit2 bit3 bit ev01 ev012 ev0123
        lo0 hi0 lo1 hi1 dec0 dec1
    · rw [sel, one_mul] at w2 w3
      rw [sub_eq_zero.mp w2, w3, result1]
      exact ShiftRightMath.srlw_dispatch_1 bit0 bit1 bit2 bit3 bit ev01 ev012 ev0123
        lo0 hi0 lo1 hi1 dec0 dec1
  constructor
  · intro srlw
    rw [hsrl, srlw, zero_add, one_mul] at logicalSign
    exact srlw_div_to_bitvec cols.a _ _ hsrc hcount _ (hreg 0) (hreg 1) msb
      (sub_eq_zero.mp w4) (sub_eq_zero.mp w5) (logical logicalSign)
  · intro sraw
    have sourceSign := (hmsb ⟨fun _ => hsrc 1, Or.inr sraw⟩).2 sraw
    have lowSign := low32_msb_eq_b1 hsrc
    by_cases negative : cols.adapter.op_b_memory.prev_value[1].val ≥ 32768
    · refine sraw_div_to_bitvec_true cols.a _ _ hsrc hcount _ (hreg 0) (hreg 1) msb
        (sub_eq_zero.mp w4) (sub_eq_zero.mp w5) (by rw [lowSign]; simp [negative]) ?_
      have sign : cols.b_msb.msb = 1 := sourceSign.trans (ite_eq_left negative)
      rw [shift]
      simp only [sub_eq_zero.mp fill, sign, one_mul] at w1 w2 w3
      rcases position with ⟨bit, sel⟩ | ⟨bit, sel⟩
      · rw [sel, one_mul] at w0 w1
        rw [sub_eq_zero.mp w0, sub_eq_zero.mp w1, result0, result1, cast16]
        exact ShiftRightMath.sraw_dispatch_0_msb1 bit0 bit1 bit2 bit3 bit ev01 ev012 ev0123
          lo0 hi0 lo1 hi1 dec0 dec1
      · rw [sel, one_mul] at w2 w3
        rw [sub_eq_zero.mp w2, sub_eq_zero.mp w3, result1, cast16,
          show (65535 : ZMod p) = ((65535 : ℕ) : ZMod p) by push_cast; rfl]
        exact ShiftRightMath.sraw_dispatch_1_msb1 bit0 bit1 bit2 bit3 bit ev01 ev012 ev0123
          lo0 hi0 lo1 hi1 dec0 dec1
    · have sign : cols.b_msb.msb = 0 := sourceSign.trans (ite_eq_right negative)
      exact sraw_div_to_bitvec_false cols.a _ _ hsrc hcount _ (hreg 0) (hreg 1) msb
        (sub_eq_zero.mp w4) (sub_eq_zero.mp w5) (by rw [lowSign]; simp [negative]) (logical sign)

/-- SRL and nonnegative SRA use the same quotient. Negative SRA shifts the
complement, then complements the quotient. The single placement proof above
accounts for all four possible whole-limb offsets in both cases. -/
lemma CoreSpec.fullSemantics {cols : Columns (ZMod p)} (hcore : CoreSpec cols)
    (hsrc : cols.adapter.op_b_memory.prev_value.isU64)
    (hcount : cols.adapter.op_c_memory.prev_value.isU64)
    (hmsb : U16MSBOperation.circuit.Assumptions
        ⟨cols.adapter.op_b_memory.prev_value[3], cols.b_msb, cols.is_sra⟩ →
      U16MSBOperation.circuit.Spec ⟨cols.adapter.op_b_memory.prev_value[3], cols.b_msb, cols.is_sra⟩)
    (hsrlw : cols.is_srlw = 0) (hsraw : cols.is_sraw = 0)
    (active : cols.is_srl + cols.is_sra + cols.is_srlw + cols.is_sraw = 1)
    (count : ByteRowSpec (p := p) ⟨6, (cols.adapter.op_c_memory.prev_value[0] -
      (withinLimb cols.c_bits + cols.c_bits[4] * (16 : ZMod p) + cols.c_bits[5] * (32 : ZMod p))) * (64 : ZMod p)⁻¹, 10, 0⟩)
    (hlo0 : ByteRowSpec ⟨6, cols.lower_limb[0], withinLimb cols.c_bits, 0⟩)
    (hhi0 : ByteRowSpec ⟨6, cols.higher_limb[0], 16 - withinLimb cols.c_bits, 0⟩)
    (hlo1 : ByteRowSpec ⟨6, cols.lower_limb[1], withinLimb cols.c_bits, 0⟩)
    (hhi1 : ByteRowSpec ⟨6, cols.higher_limb[1], 16 - withinLimb cols.c_bits, 0⟩)
    (hlo2 : ByteRowSpec ⟨6, cols.lower_limb[2], withinLimb cols.c_bits, 0⟩)
    (hhi2 : ByteRowSpec ⟨6, cols.higher_limb[2], 16 - withinLimb cols.c_bits, 0⟩)
    (hlo3 : ByteRowSpec ⟨6, cols.lower_limb[3], withinLimb cols.c_bits, 0⟩)
    (hhi3 : ByteRowSpec ⟨6, cols.higher_limb[3], 16 - withinLimb cols.c_bits, 0⟩) :
    (cols.is_srl = 1 → Word.toBitVec64 cols.a =
      RV64.srl (Word.toBitVec64 cols.adapter.op_c_memory.prev_value)
        (Word.toBitVec64 cols.adapter.op_b_memory.prev_value)) ∧
    (cols.is_sra = 1 → Word.toBitVec64 cols.a =
      RV64.sra (Word.toBitVec64 cols.adapter.op_c_memory.prev_value)
        (Word.toBitVec64 cols.adapter.op_b_memory.prev_value)) := by
  have full : cols.is_srl + cols.is_sra = 1 := by simpa only [hsrlw, hsraw, add_zero] using active
  have placement := CoreSpec.fullPlacement hcore active full
  obtain ⟨-, b0, b1, b2, b3, b4, b5, -, -, -, -, -, -, -, -, -,
    v01, v012, v0123, split0, split1, split2, split3, lr0, lr1, lr2, lr3, logicalSign, fill, -⟩ := hcore
  have bit0 := bool_of_mul_pred b0
  have bit1 := bool_of_mul_pred b1
  have bit2 := bool_of_mul_pred b2
  have bit3 := bool_of_mul_pred b3
  have ev01 := sub_eq_zero.mp v01
  have ev012 := sub_eq_zero.mp v012
  have ev0123 := sub_eq_zero.mp v0123
  simp only [sub_eq_add_neg] at ev01 ev012 ev0123
  have lo0 := byteRowSpec_range_val hlo0
  have hi0 := byteRowSpec_range_val hhi0
  have lo1 := byteRowSpec_range_val hlo1
  have hi1 := byteRowSpec_range_val hhi1
  have lo2 := byteRowSpec_range_val hlo2
  have hi2 := byteRowSpec_range_val hhi2
  have lo3 := byteRowSpec_range_val hlo3
  have hi3 := byteRowSpec_range_val hhi3
  simp only [ShiftBounds.withinLimb_eq] at lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3
  have shift : cols.adapter.op_c_memory.prev_value[0].val % 64 =
      (cols.c_bits[0] + cols.c_bits[1] * 2 + cols.c_bits[2] * 4 + cols.c_bits[3] * 8 +
        cols.c_bits[4] * 16 + cols.c_bits[5] * 32).val := by
    have small := cbsum_val_lt_64 bit0 bit1 bit2 bit3 (bool_of_mul_pred b4) (bool_of_mul_pred b5)
    refine ShiftRightMath.is_mod_64 small (hcount 0) ?_
    have bound := (byteRowSpec_range (n := 10) _ (by decide)).mp count
    rw [ShiftBounds.withinLimb_eq, show (2 : ℕ) ^ 10 = 1024 by norm_num] at bound
    exact bound
  rw [full, mul_one] at split2 split3
  have dec0 := sub_eq_zero.mp split0
  have dec1 := sub_eq_zero.mp split1
  have dec2 := sub_eq_zero.mp split2
  have dec3 := sub_eq_zero.mp split3
  have cast16 : (65536 : ZMod p) = ((65536 : ℕ) : ZMod p) := by push_cast; rfl
  have result0 := sub_eq_zero.mp lr0
  have result1 := sub_eq_zero.mp lr1
  have result2 := sub_eq_zero.mp lr2
  have result3 := sub_eq_zero.mp lr3
  have logical (sign : cols.b_msb.msb = 0) :
      (Word.toBitVec64 cols.a).toNat = (Word.toBitVec64 cols.adapter.op_b_memory.prev_value).toNat /
        2 ^ (cols.adapter.op_c_memory.prev_value[0].val % 64) := by
    rw [← Word.eta cols.adapter.op_b_memory.prev_value, shift]
    simp only [sub_eq_zero.mp fill, sign, zero_mul, sub_zero, add_zero] at placement
    rcases placement with ⟨lo, hi, placed⟩ | ⟨lo, hi, placed⟩ | ⟨lo, hi, placed⟩ | ⟨lo, hi, placed⟩
    · rw [placed, result0, result1, result2, result3]
      exact ShiftRightMath.srl_dispatch_0 bit0 bit1 bit2 bit3 lo hi ev01 ev012 ev0123
        lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 dec0 dec1 dec2 dec3
    · rw [placed, result1, result2, result3]
      exact ShiftRightMath.srl_dispatch_1 bit0 bit1 bit2 bit3 lo hi ev01 ev012 ev0123
        lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 dec0 dec1 dec2 dec3
    · rw [placed, result2, result3]
      exact ShiftRightMath.srl_dispatch_2 bit0 bit1 bit2 bit3 lo hi ev01 ev012 ev0123
        lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 dec0 dec1 dec2 dec3
    · rw [placed, result3]
      exact ShiftRightMath.srl_dispatch_3 bit0 bit1 bit2 bit3 lo hi ev01 ev012 ev0123
        lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 dec0 dec1 dec2 dec3
  constructor
  · intro srl
    rw [srl, hsrlw, add_zero, one_mul] at logicalSign
    exact srl_div_to_bitvec cols.a cols.adapter.op_b_memory.prev_value
      cols.adapter.op_c_memory.prev_value (logical logicalSign)
  · intro sra
    have sourceSign := (hmsb ⟨fun _ => hsrc 3, Or.inr sra⟩).2 sra
    have sourceBit := ShiftRightMath.toBitVec64_msb_eq_b3_ge hsrc
    by_cases negative : cols.adapter.op_b_memory.prev_value[3].val ≥ 32768
    · refine sra_div_to_bitvec_true cols.a cols.adapter.op_b_memory.prev_value
        cols.adapter.op_c_memory.prev_value (by rw [sourceBit]; simp [negative]) ?_
      have sign : cols.b_msb.msb = 1 := sourceSign.trans (ite_eq_left negative)
      have cast15 : (65535 : ZMod p) = ((65535 : ℕ) : ZMod p) := by push_cast; rfl
      rw [← Word.eta cols.adapter.op_b_memory.prev_value, shift]
      simp only [sub_eq_zero.mp fill, sign, one_mul] at placement
      rcases placement with ⟨lo, hi, placed⟩ | ⟨lo, hi, placed⟩ | ⟨lo, hi, placed⟩ | ⟨lo, hi, placed⟩
      · rw [placed, result0, result1, result2, result3, cast16]
        exact ShiftRightMath.sra_dispatch_0_msb1 bit0 bit1 bit2 bit3 lo hi ev01 ev012 ev0123
          lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 dec0 dec1 dec2 dec3
      · rw [placed, result1, result2, result3, cast16, cast15]
        exact ShiftRightMath.sra_dispatch_1_msb1 bit0 bit1 bit2 bit3 lo hi ev01 ev012 ev0123
          lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 dec0 dec1 dec2 dec3
      · rw [placed, result2, result3, cast16, cast15]
        exact ShiftRightMath.sra_dispatch_2_msb1 bit0 bit1 bit2 bit3 lo hi ev01 ev012 ev0123
          lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 dec0 dec1 dec2 dec3
      · rw [placed, result3, cast16, cast15]
        exact ShiftRightMath.sra_dispatch_3_msb1 bit0 bit1 bit2 bit3 lo hi ev01 ev012 ev0123
          lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 dec0 dec1 dec2 dec3
    · have sign : cols.b_msb.msb = 0 := sourceSign.trans (ite_eq_right negative)
      exact sra_div_to_bitvec_false cols.a cols.adapter.op_b_memory.prev_value
        cols.adapter.op_c_memory.prev_value (by rw [sourceBit]; simp [negative]) (logical sign)

end SP1Clean.ShiftRightChip
