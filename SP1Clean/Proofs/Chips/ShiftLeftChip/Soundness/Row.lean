/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Circuits.Gadgets.U16MSB
import SP1Clean.Math.ShiftAmount
public import SP1Clean.Math.ShiftBounds
public import SP1Clean.Native.Operations.ShiftLeftOperation.Core
import SP1Clean.Proofs.Chips.ShiftLeftChip.Core

/-! # Shared left-shift row proofs

The Byte lookups bound the reassembled limbs before the placement selectors choose
which limbs to write. SLLW additionally sign-extends its second result limb.
-/

public section

namespace SP1Clean.ShiftLeftChip

variable {p : ℕ}

section
variable [Fact (2 ^ 17 < p)]

/-- A reassembled `limb_result` entry `lr = ll·v + hl` is a `u16` (`ll < N`, `hl < M`, `v.val = M`,
`M·N = 65536`). -/
lemma lr_val_lt {M N : ℕ} (hMN : M * N = 65536) {ll hl v : ZMod p}
    (hv : v.val = M) (hll : ll.val < N) (hhl : hl.val < M) :
    (ll * v + hl).val < 2 ^ 16 := by
  rw [ShiftBounds.mul_v_add_val hMN hv hll hhl, Nat.add_comm]
  exact ShiftBounds.lo_hi_lt hMN hhl hll

/-- The low `limb_result` entry `lr0 = ll·v` is a `u16`. -/
lemma lr0_val_lt {M N : ℕ} (hMN : M * N = 65536) (hMpos : 0 < M) {ll v : ZMod p}
    (hv : v.val = M) (hll : ll.val < N) : (ll * v).val < 2 ^ 16 := by
  have := lr_val_lt hMN hv hll (show (0 : ZMod p).val < M by rw [ZMod.val_zero]; exact hMpos)
  rwa [add_zero] at this

end

/-- **SLL result range.** From the one-hot byte-shift selectors (`s_k` boolean, `Σ s_k = 1`), the 16
`is_sll`-collapsed placement asserts, and the four `limb_result` `u16` bounds, every result limb is a
`u16` (each `a_i` is `0` or one `lr_j`). -/
lemma sll_a_isU64 {a0 a1 a2 a3 s0 s1 s2 s3 lr0 lr1 lr2 lr3 : ZMod p}
    (hs0b : s0 = 0 ∨ s0 = 1) (hs1b : s1 = 0 ∨ s1 = 1)
    (hs2b : s2 = 0 ∨ s2 = 1)
    (hssum : s0 + s1 + s2 + s3 = 1)
    (hb0 : lr0.val < 2 ^ 16) (hb1 : lr1.val < 2 ^ 16)
    (hb2 : lr2.val < 2 ^ 16) (hb3 : lr3.val < 2 ^ 16)
    (h00 : s0 * (a0 - lr0) = 0) (h01 : s0 * (a1 - lr1) = 0)
    (h02 : s0 * (a2 - lr2) = 0) (h03 : s0 * (a3 - lr3) = 0)
    (h10 : s1 * a0 = 0) (h11 : s1 * (a1 - lr0) = 0)
    (h12 : s1 * (a2 - lr1) = 0) (h13 : s1 * (a3 - lr2) = 0)
    (h20 : s2 * a0 = 0) (h21 : s2 * a1 = 0)
    (h22 : s2 * (a2 - lr0) = 0) (h23 : s2 * (a3 - lr1) = 0)
    (h30 : s3 * a0 = 0) (h31 : s3 * a1 = 0)
    (h32 : s3 * a2 = 0) (h33 : s3 * (a3 - lr0) = 0) :
    a0.val < 2 ^ 16 ∧ a1.val < 2 ^ 16 ∧ a2.val < 2 ^ 16 ∧ a3.val < 2 ^ 16 := by
  have hz : (0 : ZMod p).val < 2 ^ 16 := by rw [ZMod.val_zero]; norm_num
  rcases hs0b with e0 | e0
  · rcases hs1b with e1 | e1
    · rcases hs2b with e2 | e2
      · -- s0 = s1 = s2 = 0 ⇒ s3 = 1
        have e3 : s3 = 1 := by simpa only [e0, e1, e2, zero_add] using hssum
        rw [e3, one_mul] at h30 h31 h32 h33
        exact ⟨by rw [h30]; exact hz, by rw [h31]; exact hz, by rw [h32]; exact hz,
          by rw [sub_eq_zero.mp h33]; exact hb0⟩
      · rw [e2, one_mul] at h20 h21 h22 h23
        exact ⟨by rw [h20]; exact hz, by rw [h21]; exact hz,
          by rw [sub_eq_zero.mp h22]; exact hb0, by rw [sub_eq_zero.mp h23]; exact hb1⟩
    · rw [e1, one_mul] at h10 h11 h12 h13
      exact ⟨by rw [h10]; exact hz, by rw [sub_eq_zero.mp h11]; exact hb0,
        by rw [sub_eq_zero.mp h12]; exact hb1, by rw [sub_eq_zero.mp h13]; exact hb2⟩
  · rw [e0, one_mul] at h00 h01 h02 h03
    exact ⟨by rw [sub_eq_zero.mp h00]; exact hb0, by rw [sub_eq_zero.mp h01]; exact hb1,
      by rw [sub_eq_zero.mp h02]; exact hb2, by rw [sub_eq_zero.mp h03]; exact hb3⟩

variable [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- **SLLW result range.** From the byte-shift selectors (`cb4 ∈ {0,1}`, so only `s0`/`s1` are hot), the
low-two placement asserts, the `lr0`/`lr1` `u16` bounds, and `msb` boolean (the sign fill `a2 = a3 =
msb·65535`), every result limb is a `u16`. -/
lemma sllw_a_isU64 {a0 a1 a2 a3 s0 s1 s2 s3 cb4 lr0 lr1 msb : ZMod p}
    (hcb4 : cb4 = 0 ∨ cb4 = 1)
    (hs0sel : s0 * (cb4 - 0) = 0) (hs1sel : s1 * (cb4 - 1) = 0)
    (hs2sel : s2 * (cb4 - 2) = 0) (hs3sel : s3 * (cb4 - 3) = 0)
    (hssum : s0 + s1 + s2 + s3 = 1)
    (hb0 : lr0.val < 2 ^ 16) (hb1 : lr1.val < 2 ^ 16)
    (hmsbb : msb = 0 ∨ msb = 1)
    (h00 : s0 * (a0 - lr0) = 0) (h01 : s0 * (a1 - lr1) = 0)
    (h10 : s1 * a0 = 0) (h11 : s1 * (a1 - lr0) = 0)
    (ha2 : a2 = msb * 65535) (ha3 : a3 = msb * 65535) :
    a0.val < 2 ^ 16 ∧ a1.val < 2 ^ 16 ∧ a2.val < 2 ^ 16 ∧ a3.val < 2 ^ 16 := by
  have bound := ShiftBounds.signFill_lt hmsbb
  have high : a2.val < 2 ^ 16 ∧ a3.val < 2 ^ 16 := by rw [ha2, ha3]; exact ⟨bound, bound⟩
  rcases ShiftBounds.wordSelector hcb4 hs0sel hs1sel hs2sel hs3sel hssum with
    ⟨-, hs0⟩ | ⟨-, hs1⟩
  · rw [hs0, one_mul] at h00 h01
    exact ⟨by rw [sub_eq_zero.mp h00]; exact hb0, by rw [sub_eq_zero.mp h01]; exact hb1, high⟩
  · rw [hs1, one_mul] at h10 h11
    exact ⟨by rw [h10, ZMod.val_zero]; norm_num, by rw [sub_eq_zero.mp h11]; exact hb0, high⟩

open ShiftBounds (withinLimb)

/-- The same four bits determine the shift factor and the complementary widths
of the two Byte lookups that authenticate each split source limb. -/
lemma CoreSpec.shiftPower {cols : Columns (ZMod p)} (hcore : CoreSpec cols) :
    ∃ S : ℕ, S ≤ 15 ∧ cols.v_0123.val = 2 ^ S ∧
      cols.c_bits[0] + cols.c_bits[1] * ((2 : ℕ) : ZMod p) +
        cols.c_bits[2] * ((4 : ℕ) : ZMod p) + cols.c_bits[3] * 8 = (S : ZMod p) ∧
      (withinLimb cols.c_bits).val = S ∧ (16 - withinLimb cols.c_bits).val = 16 - S := by
  obtain ⟨b0, b1, b2, b3, -, -, -, -, -, -, -, -, -, -, -, v01, v012, v0123, -⟩ := hcore
  obtain ⟨S, hS, power, bits⟩ := ShiftLeftCore.v0123_pow
    (bool_of_mul_pred b0) (bool_of_mul_pred b1) (bool_of_mul_pred b2) (bool_of_mul_pred b3)
    (sub_eq_zero.mp v01) (sub_eq_zero.mp v012) (sub_eq_zero.mp v0123)
  refine ⟨S, hS, power, bits, ?_⟩
  rw [ShiftBounds.withinLimb_eq]
  have small := hS.trans (by decide : 15 ≤ 16)
  exact ⟨ShiftBounds.inner_val small bits, ShiftBounds.inner_hi_val small bits⟩

/-- Every active left shift writes a word. The high part of the final source limb
is shifted out, so its lookup is only needed for the instruction semantics. -/
lemma CoreSpec.result_isU64 {cols : Columns (ZMod p)} (hcore : CoreSpec cols)
    (hmsb : U16MSBOperation.circuit.Assumptions ⟨cols.a[1], cols.sllw_msb, cols.is_sllw⟩ →
      U16MSBOperation.circuit.Spec ⟨cols.a[1], cols.sllw_msb, cols.is_sllw⟩)
    (hsll : cols.is_sll * (cols.is_sll - 1) = 0)
    (active : cols.is_sll + cols.is_sllw = 1)
    (hlo0 : ByteRowSpec ⟨6, cols.lower_limb[0], 16 - withinLimb cols.c_bits, 0⟩)
    (hhi0 : ByteRowSpec ⟨6, cols.higher_limb[0], withinLimb cols.c_bits, 0⟩)
    (hlo1 : ByteRowSpec ⟨6, cols.lower_limb[1], 16 - withinLimb cols.c_bits, 0⟩)
    (hhi1 : ByteRowSpec ⟨6, cols.higher_limb[1], withinLimb cols.c_bits, 0⟩)
    (hlo2 : ByteRowSpec ⟨6, cols.lower_limb[2], 16 - withinLimb cols.c_bits, 0⟩)
    (hhi2 : ByteRowSpec ⟨6, cols.higher_limb[2], withinLimb cols.c_bits, 0⟩)
    (hlo3 : ByteRowSpec ⟨6, cols.lower_limb[3], 16 - withinLimb cols.c_bits, 0⟩) :
    Word.isU64 cols.a := by
  obtain ⟨S, hS, power, -, width, complement⟩ := hcore.shiftPower
  obtain ⟨-, -, -, -, b4, -, s0w, s0b, s1w, s1b, s2w, s2b, s3w, -, onehot,
    -, -, -, -, -, -, -, lr0, lr1, lr2, lr3,
    p00, p01, p02, p03, p10, p11, p12, p13, p20, p21, p22, p23, p30, p31, p32, p33,
    w00, w01, w10, w11, w2, w3, -⟩ := hcore
  have lo0 := byteRowSpec_range_val hlo0
  have hi0 := byteRowSpec_range_val hhi0
  have lo1 := byteRowSpec_range_val hlo1
  have hi1 := byteRowSpec_range_val hhi1
  have lo2 := byteRowSpec_range_val hlo2
  have hi2 := byteRowSpec_range_val hhi2
  have lo3 := byteRowSpec_range_val hlo3
  rw [width] at hi0 hi1 hi2
  rw [complement] at lo0 lo1 lo2 lo3
  have product : 2 ^ S * 2 ^ (16 - S) = 65536 := by
    rw [← pow_add, Nat.add_sub_cancel' (show S ≤ 16 by omega)]
    norm_num
  have bound0 : cols.limb_result[0].val < 2 ^ 16 := by
    rw [sub_eq_zero.mp lr0]
    exact lr0_val_lt product (pow_pos (by decide) _) power lo0
  have bound1 : cols.limb_result[1].val < 2 ^ 16 := by
    rw [sub_eq_zero.mp lr1]
    exact lr_val_lt product power lo1 hi0
  rw [active, one_mul] at onehot
  have sum := sub_eq_zero.mp onehot
  suffices cols.a[0].val < 2 ^ 16 ∧ cols.a[1].val < 2 ^ 16 ∧
      cols.a[2].val < 2 ^ 16 ∧ cols.a[3].val < 2 ^ 16 by
    exact Word.isU64_of_cases this.1 this.2.1 this.2.2.1 this.2.2.2
  rcases bool_of_mul_pred hsll with full | full
  · have word : cols.is_sllw = 1 := by rwa [full, zero_add] at active
    simp only [full, mul_zero, add_zero] at s0w s1w s2w s3w
    rw [word, one_mul] at w00 w01 w10 w11 w2 w3
    have ha1 := ShiftLeftCore.sllw_a1_bound (2 ^ S) (2 ^ (16 - S)) product power
      (bool_of_mul_pred b4) s0w s1w s2w s3w sum (sub_eq_zero.mp lr0) (sub_eq_zero.mp lr1)
      lo0 hi0 lo1 w01 w11
    have bit := (hmsb ⟨fun _ => ha1, Or.inr word⟩).1
    exact sllw_a_isU64 (bool_of_mul_pred b4) s0w s1w s2w s3w sum bound0 bound1 bit
      w00 w01 w10 w11 (sub_eq_zero.mp w2).symm (sub_eq_zero.mp w3).symm
  · have bound2 : cols.limb_result[2].val < 2 ^ 16 := by
      rw [sub_eq_zero.mp lr2]
      exact lr_val_lt product power lo2 hi1
    have bound3 : cols.limb_result[3].val < 2 ^ 16 := by
      rw [sub_eq_zero.mp lr3]
      exact lr_val_lt product power lo3 hi2
    rw [full, one_mul] at p00 p01 p02 p03 p10 p11 p12 p13 p20 p21 p22 p23 p30 p31 p32 p33
    exact sll_a_isU64 (bool_of_mul_pred s0b) (bool_of_mul_pred s1b) (bool_of_mul_pred s2b)
      sum bound0 bound1 bound2 bound3 p00 p01 p02 p03 p10 p11 p12 p13 p20 p21 p22 p23 p30 p31 p32 p33

end SP1Clean.ShiftLeftChip
