module

public import SP1Clean.Proofs.Chips.ShiftRightChip.Core

import SP1Clean.Math.ShiftAmount

/-! # Right shifts by a symbolic number of bits

The low four bits determine how to split each 16-bit limb. The remaining
bits select a limb window. All four opcodes use the same power calculation,
including the negative sign-extension cases.
-/

public section

namespace SP1Clean.ShiftRightMath

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The factors multiply to one limb radix and the complementary power fits
in the field. These bounds suffice for every window and sign case. -/
private theorem rightFactors {cb0 cb1 cb2 cb3 v01 v012 v0123 : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1)) :
    ∃ s m n : ℕ, s ≤ 15 ∧ m * n = 65536 ∧ 0 < m ∧
      m = 2 ^ (16 - s) ∧ n = 2 ^ s ∧ m < p ∧
      cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p) + cb3 * 8 = (s : ZMod p) ∧
      v0123 = (m : ZMod p) := by
  obtain ⟨s, bound, inner, -, power⟩ := ShiftBounds.withinLimbPowers b_cb0 b_cb1 b_cb2 b_cb3
  refine ⟨s, 2 ^ (16 - s), 2 ^ s, bound, ?_, Nat.two_pow_pos _, rfl, rfl, ?_, inner, ?_⟩
  · rw [← pow_add, Nat.sub_add_cancel (by omega : s ≤ 16)]
    rfl
  · exact lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 16 - s < 17))
      (Fact.out (p := 2 ^ 17 < p))
  · rw [eq_v0123, eq_v012, eq_v01]
    exact power

/-- SRL (logical, 64-bit) limb offset 0. -/
lemma srl_dispatch_0
    {cb0 cb1 cb2 cb3 cb4 cb5 v01 v012 v0123 b0 b1 b2 b3 ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (hcb4 : cb4 = 0) (hcb5 : cb5 = 0)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_ll0 : ll0.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh0 : hl0.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll1 : ll1.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh1 : hl1.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll2 : ll2.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh2 : hl2.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll3 : ll3.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh3 : hl3.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (h_b0_dec : b0 * v0123 = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123)
    (h_b1_dec : b1 * v0123 = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123)
    (h_b2_dec : b2 * v0123 = hl2 * ((65536 : ℕ) : ZMod p) + ll2 * v0123)
    (h_b3_dec : b3 * v0123 = hl3 * ((65536 : ℕ) : ZMod p) + ll3 * v0123) :
    (Word.toBitVec64 #v[hl0 + ll1 * v0123, hl1 + ll2 * v0123, hl2 + ll3 * v0123, hl3]).toNat
    = (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val := by
  obtain ⟨s, m, n, bound, radix, pos, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  refine srl_close_su16_0_case (cb4 := cb4) (cb5 := cb5)
    s bound m n radix pos left right fits power inner ?_
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
  rw [hcb4, hcb5]
  push_cast at inner ⊢
  rw [← inner]
  ring

/-- SRL (logical, 64-bit) limb offset 1. -/
lemma srl_dispatch_1
    {cb0 cb1 cb2 cb3 cb4 cb5 v01 v012 v0123 b0 b1 b2 b3 ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (hcb4 : cb4 = 1) (hcb5 : cb5 = 0)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_ll0 : ll0.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh0 : hl0.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll1 : ll1.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh1 : hl1.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll2 : ll2.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh2 : hl2.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll3 : ll3.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh3 : hl3.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (h_b0_dec : b0 * v0123 = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123)
    (h_b1_dec : b1 * v0123 = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123)
    (h_b2_dec : b2 * v0123 = hl2 * ((65536 : ℕ) : ZMod p) + ll2 * v0123)
    (h_b3_dec : b3 * v0123 = hl3 * ((65536 : ℕ) : ZMod p) + ll3 * v0123) :
    (Word.toBitVec64 #v[hl1 + ll2 * v0123, hl2 + ll3 * v0123, hl3, 0]).toNat
    = (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val := by
  obtain ⟨s, m, n, bound, radix, pos, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  refine srl_close_su16_1_case (cb4 := cb4) (cb5 := cb5)
    s bound m n radix pos left right fits power inner ?_
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
  rw [hcb4, hcb5]
  push_cast at inner ⊢
  rw [← inner]
  ring

/-- SRL (logical, 64-bit) limb offset 2. -/
lemma srl_dispatch_2
    {cb0 cb1 cb2 cb3 cb4 cb5 v01 v012 v0123 b0 b1 b2 b3 ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (hcb4 : cb4 = 0) (hcb5 : cb5 = 1)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_ll0 : ll0.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh0 : hl0.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll1 : ll1.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh1 : hl1.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll2 : ll2.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh2 : hl2.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll3 : ll3.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh3 : hl3.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (h_b0_dec : b0 * v0123 = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123)
    (h_b1_dec : b1 * v0123 = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123)
    (h_b2_dec : b2 * v0123 = hl2 * ((65536 : ℕ) : ZMod p) + ll2 * v0123)
    (h_b3_dec : b3 * v0123 = hl3 * ((65536 : ℕ) : ZMod p) + ll3 * v0123) :
    (Word.toBitVec64 #v[hl2 + ll3 * v0123, hl3, 0, 0]).toNat
    = (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val := by
  obtain ⟨s, m, n, bound, radix, pos, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  refine srl_close_su16_2_case (cb4 := cb4) (cb5 := cb5)
    s bound m n radix pos left right fits power inner ?_
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
  rw [hcb4, hcb5]
  push_cast at inner ⊢
  rw [← inner]
  ring

/-- SRL (logical, 64-bit) limb offset 3. -/
lemma srl_dispatch_3
    {cb0 cb1 cb2 cb3 cb4 cb5 v01 v012 v0123 b0 b1 b2 b3 ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (hcb4 : cb4 = 1) (hcb5 : cb5 = 1)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_ll0 : ll0.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh0 : hl0.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll1 : ll1.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh1 : hl1.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll2 : ll2.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh2 : hl2.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll3 : ll3.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh3 : hl3.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (h_b0_dec : b0 * v0123 = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123)
    (h_b1_dec : b1 * v0123 = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123)
    (h_b2_dec : b2 * v0123 = hl2 * ((65536 : ℕ) : ZMod p) + ll2 * v0123)
    (h_b3_dec : b3 * v0123 = hl3 * ((65536 : ℕ) : ZMod p) + ll3 * v0123) :
    (Word.toBitVec64 #v[hl3, 0, 0, 0]).toNat
    = (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val := by
  obtain ⟨s, m, n, bound, radix, pos, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  refine srl_close_su16_3_case (cb4 := cb4) (cb5 := cb5)
    s bound m n radix pos left right fits power inner ?_
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
  rw [hcb4, hcb5]
  push_cast at inner ⊢
  rw [← inner]
  ring

/-- SRA (arithmetic, 64-bit) negative arm, limb offset 0. -/
lemma sra_dispatch_0_msb1
    {cb0 cb1 cb2 cb3 cb4 cb5 v01 v012 v0123 b0 b1 b2 b3 ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (hcb4 : cb4 = 0) (hcb5 : cb5 = 0)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_ll0 : ll0.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh0 : hl0.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll1 : ll1.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh1 : hl1.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll2 : ll2.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh2 : hl2.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll3 : ll3.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh3 : hl3.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (h_b0_dec : b0 * v0123 = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123)
    (h_b1_dec : b1 * v0123 = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123)
    (h_b2_dec : b2 * v0123 = hl2 * ((65536 : ℕ) : ZMod p) + ll2 * v0123)
    (h_b3_dec : b3 * v0123 = hl3 * ((65536 : ℕ) : ZMod p) + ll3 * v0123) :
    (Word.toBitVec64 #v[hl0 + ll1 * v0123, hl1 + ll2 * v0123,
        hl2 + ll3 * v0123, hl3 + (((65536 : ℕ) : ZMod p) - v0123)]).toNat
    = 2 ^ 64 - 1 - (2 ^ 64 - 1 - (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat)
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val := by
  obtain ⟨s, m, n, bound, radix, pos, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  refine sra_close_su16_0_case (cb4 := cb4) (cb5 := cb5)
    s bound m n radix pos left right fits power inner ?_
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
  rw [hcb4, hcb5]
  push_cast at inner ⊢
  rw [← inner]
  ring

/-- SRA (arithmetic, 64-bit) negative arm, limb offset 1. -/
lemma sra_dispatch_1_msb1
    {cb0 cb1 cb2 cb3 cb4 cb5 v01 v012 v0123 b0 b1 b2 b3 ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (hcb4 : cb4 = 1) (hcb5 : cb5 = 0)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_ll0 : ll0.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh0 : hl0.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll1 : ll1.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh1 : hl1.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll2 : ll2.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh2 : hl2.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll3 : ll3.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh3 : hl3.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (h_b0_dec : b0 * v0123 = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123)
    (h_b1_dec : b1 * v0123 = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123)
    (h_b2_dec : b2 * v0123 = hl2 * ((65536 : ℕ) : ZMod p) + ll2 * v0123)
    (h_b3_dec : b3 * v0123 = hl3 * ((65536 : ℕ) : ZMod p) + ll3 * v0123) :
    (Word.toBitVec64 #v[hl1 + ll2 * v0123, hl2 + ll3 * v0123,
        hl3 + (((65536 : ℕ) : ZMod p) - v0123), ((65535 : ℕ) : ZMod p)]).toNat
    = 2 ^ 64 - 1 - (2 ^ 64 - 1 - (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat)
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val := by
  obtain ⟨s, m, n, bound, radix, pos, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  refine sra_close_su16_1_case (cb4 := cb4) (cb5 := cb5)
    s bound m n radix pos left right fits power inner ?_
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
  rw [hcb4, hcb5]
  push_cast at inner ⊢
  rw [← inner]
  ring

/-- SRA (arithmetic, 64-bit) negative arm, limb offset 2. -/
lemma sra_dispatch_2_msb1
    {cb0 cb1 cb2 cb3 cb4 cb5 v01 v012 v0123 b0 b1 b2 b3 ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (hcb4 : cb4 = 0) (hcb5 : cb5 = 1)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_ll0 : ll0.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh0 : hl0.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll1 : ll1.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh1 : hl1.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll2 : ll2.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh2 : hl2.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll3 : ll3.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh3 : hl3.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (h_b0_dec : b0 * v0123 = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123)
    (h_b1_dec : b1 * v0123 = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123)
    (h_b2_dec : b2 * v0123 = hl2 * ((65536 : ℕ) : ZMod p) + ll2 * v0123)
    (h_b3_dec : b3 * v0123 = hl3 * ((65536 : ℕ) : ZMod p) + ll3 * v0123) :
    (Word.toBitVec64 #v[hl2 + ll3 * v0123, hl3 + (((65536 : ℕ) : ZMod p) - v0123),
        ((65535 : ℕ) : ZMod p), ((65535 : ℕ) : ZMod p)]).toNat
    = 2 ^ 64 - 1 - (2 ^ 64 - 1 - (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat)
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val := by
  obtain ⟨s, m, n, bound, radix, pos, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  refine sra_close_su16_2_case (cb4 := cb4) (cb5 := cb5)
    s bound m n radix pos left right fits power inner ?_
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
  rw [hcb4, hcb5]
  push_cast at inner ⊢
  rw [← inner]
  ring

/-- SRA (arithmetic, 64-bit) negative arm, limb offset 3. -/
lemma sra_dispatch_3_msb1
    {cb0 cb1 cb2 cb3 cb4 cb5 v01 v012 v0123 b0 b1 b2 b3 ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (hcb4 : cb4 = 1) (hcb5 : cb5 = 1)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_ll0 : ll0.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh0 : hl0.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll1 : ll1.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh1 : hl1.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll2 : ll2.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh2 : hl2.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll3 : ll3.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh3 : hl3.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (h_b0_dec : b0 * v0123 = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123)
    (h_b1_dec : b1 * v0123 = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123)
    (h_b2_dec : b2 * v0123 = hl2 * ((65536 : ℕ) : ZMod p) + ll2 * v0123)
    (h_b3_dec : b3 * v0123 = hl3 * ((65536 : ℕ) : ZMod p) + ll3 * v0123) :
    (Word.toBitVec64 #v[hl3 + (((65536 : ℕ) : ZMod p) - v0123),
        ((65535 : ℕ) : ZMod p), ((65535 : ℕ) : ZMod p), ((65535 : ℕ) : ZMod p)]).toNat
    = 2 ^ 64 - 1 - (2 ^ 64 - 1 - (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat)
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val := by
  obtain ⟨s, m, n, bound, radix, pos, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  refine sra_close_su16_3_case (cb4 := cb4) (cb5 := cb5)
    s bound m n radix pos left right fits power inner ?_
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
  rw [hcb4, hcb5]
  push_cast at inner ⊢
  rw [← inner]
  ring

/-- SRLW (logical word, 32-bit) limb offset 0. -/
lemma srlw_dispatch_0
    {cb0 cb1 cb2 cb3 cb4 v01 v012 v0123 b0 b1 ll0 ll1 hl0 hl1 : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (hcb4 : cb4 = 0)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_ll0 : ll0.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh0 : hl0.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll1 : ll1.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh1 : hl1.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (h_b0_dec : b0 * v0123 = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123)
    (h_b1_dec : b1 * v0123 = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123) :
    (HWord.toBitVec32 #v[hl0 + ll1 * v0123, hl1]).toNat
    = (HWord.toBitVec32 #v[b0, b1]).toNat
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16).val := by
  obtain ⟨s, m, n, bound, radix, pos, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  refine srlw_close_su16_0_case (cb4 := cb4)
    s bound m n radix pos left right fits power inner ?_
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 h_b0_dec h_b1_dec
  rw [hcb4]
  push_cast at inner ⊢
  rw [← inner]
  ring

/-- SRLW (logical word, 32-bit) limb offset 1. -/
lemma srlw_dispatch_1
    {cb0 cb1 cb2 cb3 cb4 v01 v012 v0123 b0 b1 ll0 ll1 hl0 hl1 : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (hcb4 : cb4 = 1)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_ll0 : ll0.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh0 : hl0.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll1 : ll1.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh1 : hl1.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (h_b0_dec : b0 * v0123 = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123)
    (h_b1_dec : b1 * v0123 = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123) :
    (HWord.toBitVec32 #v[hl1, 0]).toNat
    = (HWord.toBitVec32 #v[b0, b1]).toNat
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16).val := by
  obtain ⟨s, m, n, bound, radix, pos, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  refine srlw_close_su16_1_case (cb4 := cb4)
    s bound m n radix pos left right fits power inner ?_
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 h_b0_dec h_b1_dec
  rw [hcb4]
  push_cast at inner ⊢
  rw [← inner]
  ring

/-- SRAW (arithmetic word, 32-bit) negative arm, limb offset 0. -/
lemma sraw_dispatch_0_msb1
    {cb0 cb1 cb2 cb3 cb4 v01 v012 v0123 b0 b1 ll0 ll1 hl0 hl1 : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (hcb4 : cb4 = 0)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_ll0 : ll0.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh0 : hl0.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll1 : ll1.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh1 : hl1.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (h_b0_dec : b0 * v0123 = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123)
    (h_b1_dec : b1 * v0123 = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123) :
    (HWord.toBitVec32 #v[hl0 + ll1 * v0123, hl1 + (((65536 : ℕ) : ZMod p) - v0123)]).toNat
    = 2 ^ 32 - 1 - (2 ^ 32 - 1 - (HWord.toBitVec32 #v[b0, b1]).toNat)
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16).val := by
  obtain ⟨s, m, n, bound, radix, pos, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  refine sraw_close_su16_0_case_msb1 (cb4 := cb4)
    s bound m n radix pos left right fits power inner ?_
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 h_b0_dec h_b1_dec
  rw [hcb4]
  push_cast at inner ⊢
  rw [← inner]
  ring

/-- SRAW (arithmetic word, 32-bit) negative arm, limb offset 1. -/
lemma sraw_dispatch_1_msb1
    {cb0 cb1 cb2 cb3 cb4 v01 v012 v0123 b0 b1 ll0 ll1 hl0 hl1 : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (hcb4 : cb4 = 1)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_ll0 : ll0.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh0 : hl0.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (lt_ll1 : ll1.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8 : ZMod p).val)
    (lt_lh1 : hl1.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
      + cb3 * 8) : ZMod p).val)
    (h_b0_dec : b0 * v0123 = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123)
    (h_b1_dec : b1 * v0123 = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123) :
    (HWord.toBitVec32 #v[hl1 + (((65536 : ℕ) : ZMod p) - v0123), ((65535 : ℕ) : ZMod p)]).toNat
    = 2 ^ 32 - 1 - (2 ^ 32 - 1 - (HWord.toBitVec32 #v[b0, b1]).toNat)
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16).val := by
  obtain ⟨s, m, n, bound, radix, pos, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  refine sraw_close_su16_1_case_msb1 (cb4 := cb4)
    s bound m n radix pos left right fits power inner ?_
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 h_b0_dec h_b1_dec
  rw [hcb4]
  push_cast at inner ⊢
  rw [← inner]
  ring

end SP1Clean.ShiftRightMath
