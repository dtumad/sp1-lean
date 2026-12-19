/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Math.Word
import SP1Clean.Math.ShiftAmount
import SP1Clean.Math.ShiftBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Set
import Mathlib.Tactic.Use

/-! # Logical right shifts on packed words

Cancel the complementary power in each limb, prove one division identity
for the low four bits and move the output window in 16-bit steps.
-/

public section

namespace SP1Clean.ShiftRightMath

open SP1Clean
open SP1Clean.ShiftBounds

attribute [local instance] SP1Clean.neZero_of_limb_bound

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Cancellation when the input limb is zero. -/
lemma cancel_mul_65536_zero {b c x : ZMod p}
    (h_x_dvd : x.val ∣ 65536) (h_x_pos : 0 < x.val) :
    b * 65536 + c * x = 0 → b * (((65536 / x.val : ℕ) : ZMod p)) + c = 0 := by
  intro h_eq
  have := cancel_mul_65536 h_x_dvd h_x_pos (a := 0) (b := b) (c := c)
  rw [zero_mul] at this; symm; exact this h_eq.symm

/-- Right shift within each limb, before selecting the output window. Given the cancellation
decomposition `b_j = hl_j * N + ll_j` (with `hl_j < M`, `ll_j < N`, `M*N=65536`,
and `v0123.val = M`), the 4-limb output vector `[hl_j + ll_{j+1}·v0123, ..., hl_3]`
equals the input shifted right by `S = log2(N)` bits.

This is the SR mirror of `sll_within_byte_shift` (ShiftLeft/Common.lean:96).
The role of M/N is swapped from SLL: in SR, `v0123 = 2^(16-S) = M`, and the shift
factor is `N = 2^S`. The output composes `hl_j + ll_{j+1}·v0123` (carries down for
right-shift) instead of `ll_j·v0123 + hl_{j-1}` (carries up for left-shift). -/
lemma srl_within_byte_shift {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (M N : ℕ) (h_MN : M * N = 65536)
    {b0 b1 b2 b3 ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 v0123 : ZMod p}
    (h_v_val : v0123.val = M)
    (lt_ll0 : ll0.val < N) (lt_ll1 : ll1.val < N)
    (lt_ll2 : ll2.val < N) (lt_ll3 : ll3.val < N)
    (lt_lh0 : hl0.val < M) (lt_lh1 : hl1.val < M)
    (lt_lh2 : hl2.val < M) (lt_lh3 : hl3.val < M)
    (h_b0 : b0 = hl0 * ((N : ℕ) : ZMod p) + ll0)
    (h_b1 : b1 = hl1 * ((N : ℕ) : ZMod p) + ll1)
    (h_b2 : b2 = hl2 * ((N : ℕ) : ZMod p) + ll2)
    (h_b3 : b3 = hl3 * ((N : ℕ) : ZMod p) + ll3) :
    (Word.toBitVec64 #v[hl0 + ll1 * v0123, hl1 + ll2 * v0123,
                              hl2 + ll3 * v0123, hl3]).toNat
    = (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat / N := by
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_N_pos : 0 < N := N_pos h_MN
  -- b_j.val = hl_j.val * N + ll_j.val
  have h_b0_val : b0.val = hl0.val * N + ll0.val := by rw [h_b0]; exact hi_lo_val h_MN lt_lh0 lt_ll0
  have h_b1_val : b1.val = hl1.val * N + ll1.val := by rw [h_b1]; exact hi_lo_val h_MN lt_lh1 lt_ll1
  have h_b2_val : b2.val = hl2.val * N + ll2.val := by rw [h_b2]; exact hi_lo_val h_MN lt_lh2 lt_ll2
  have h_b3_val : b3.val = hl3.val * N + ll3.val := by rw [h_b3]; exact hi_lo_val h_MN lt_lh3 lt_ll3
  -- (hl_j + ll_{j+1} * v0123).val for j = 0, 1, 2
  have h_compose0_val : (hl0 + ll1 * v0123).val = hl0.val + ll1.val * M :=
    lo_hi_val h_MN h_v_val lt_lh0 lt_ll1
  have h_compose1_val : (hl1 + ll2 * v0123).val = hl1.val + ll2.val * M :=
    lo_hi_val h_MN h_v_val lt_lh1 lt_ll2
  have h_compose2_val : (hl2 + ll3 * v0123).val = hl2.val + ll3.val * M :=
    lo_hi_val h_MN h_v_val lt_lh2 lt_ll3
  unfold Word.toBitVec64
  simp only [BitVec.toNat_ofNat, Word.toNat_def, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  rw [h_compose0_val, h_compose1_val, h_compose2_val,
      h_b0_val, h_b1_val, h_b2_val, h_b3_val]
  -- Per-limb bounds (used for the final mod_eq_of_lt steps).
  have h_b0_lt : hl0.val * N + ll0.val < 65536 := hi_lo_lt h_MN lt_lh0 lt_ll0
  have h_b1_lt : hl1.val * N + ll1.val < 65536 := hi_lo_lt h_MN lt_lh1 lt_ll1
  have h_b2_lt : hl2.val * N + ll2.val < 65536 := hi_lo_lt h_MN lt_lh2 lt_ll2
  have h_b3_lt : hl3.val * N + ll3.val < 65536 := hi_lo_lt h_MN lt_lh3 lt_ll3
  have h_lhs0_lt : hl0.val + ll1.val * M < 65536 := lo_hi_lt h_MN lt_lh0 lt_ll1
  have h_lhs1_lt : hl1.val + ll2.val * M < 65536 := lo_hi_lt h_MN lt_lh1 lt_ll2
  have h_lhs2_lt : hl2.val + ll3.val * M < 65536 := lo_hi_lt h_MN lt_lh2 lt_ll3
  have h_lhs3_lt : hl3.val < 65536 := lt_65536_of_lt_M h_MN lt_lh3
  -- Both sides fit in 2^64.
  have h_B_lt : (hl0.val * N + ll0.val) + (hl1.val * N + ll1.val) * 2 ^ 16
              + (hl2.val * N + ll2.val) * 2 ^ 32 + (hl3.val * N + ll3.val) * 2 ^ 48 < 2 ^ 64 := by
    omega
  have h_L_lt : (hl0.val + ll1.val * M) + (hl1.val + ll2.val * M) * 2 ^ 16
              + (hl2.val + ll3.val * M) * 2 ^ 32 + hl3.val * 2 ^ 48 < 2 ^ 64 := by
    omega
  -- Key Nat identity: N * L_inner + ll0.val = B_inner.
  have h_key : N * ((hl0.val + ll1.val * M) + (hl1.val + ll2.val * M) * 2 ^ 16
                + (hl2.val + ll3.val * M) * 2 ^ 32 + hl3.val * 2 ^ 48) + ll0.val
            = (hl0.val * N + ll0.val) + (hl1.val * N + ll1.val) * 2 ^ 16
              + (hl2.val * N + ll2.val) * 2 ^ 32 + (hl3.val * N + ll3.val) * 2 ^ 48 := by
    linear_combination
      (ll1.val + ll2.val * 2 ^ 16 + ll3.val * 2 ^ 32) * h_MN
  -- Goal: L_inner % 2^64 = B_inner % 2^64 / N % 2^64.
  rw [Nat.mod_eq_of_lt h_L_lt, Nat.mod_eq_of_lt h_B_lt, ← h_key]
  -- Goal: L_inner = (N * L_inner + ll0.val) / N % 2^64.
  rw [Nat.add_comm (N * _) ll0.val, Nat.mul_comm N _,
      Nat.add_mul_div_right _ _ h_N_pos, Nat.div_eq_of_lt lt_ll0, Nat.zero_add]

/-- Moving the window by one limb discards the low sixteen bits. -/
private lemma dropLow {p : ℕ} [NeZero p] {a b c d : ZMod p}
    (ha : a.val < 65536) (hb : b.val < 65536) (hc : c.val < 65536) (hd : d.val < 65536) :
    (Word.toBitVec64 #v[b, c, d, 0]).toNat = (Word.toBitVec64 #v[a, b, c, d]).toNat / 2 ^ 16 := by
  simp only [Word.toBitVec64, BitVec.toNat_ofNat, Word.toNat_def, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, ZMod.val_zero]
  omega

/-- Shift by the low bits and discard one limb. -/
lemma srl_within_byte_shift_1 {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (M N : ℕ) (h_MN : M * N = 65536)
    {b0 b1 b2 b3 ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 v0123 : ZMod p}
    (h_v_val : v0123.val = M)
    (lt_ll0 : ll0.val < N) (lt_ll1 : ll1.val < N)
    (lt_ll2 : ll2.val < N) (lt_ll3 : ll3.val < N)
    (lt_lh0 : hl0.val < M) (lt_lh1 : hl1.val < M)
    (lt_lh2 : hl2.val < M) (lt_lh3 : hl3.val < M)
    (h_b0 : b0 = hl0 * ((N : ℕ) : ZMod p) + ll0)
    (h_b1 : b1 = hl1 * ((N : ℕ) : ZMod p) + ll1)
    (h_b2 : b2 = hl2 * ((N : ℕ) : ZMod p) + ll2)
    (h_b3 : b3 = hl3 * ((N : ℕ) : ZMod p) + ll3) :
    (Word.toBitVec64 #v[hl1 + ll2 * v0123, hl2 + ll3 * v0123, hl3, 0]).toNat
    = (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat / (N * 2 ^ 16) := by
  rw [← Nat.div_div_eq_div_mul,
    ← srl_within_byte_shift M N h_MN h_v_val lt_ll0 lt_ll1 lt_ll2 lt_ll3
      lt_lh0 lt_lh1 lt_lh2 lt_lh3 h_b0 h_b1 h_b2 h_b3]
  apply dropLow
  · rw [lo_hi_val h_MN h_v_val lt_lh0 lt_ll1]
    exact lo_hi_lt h_MN lt_lh0 lt_ll1
  · rw [lo_hi_val h_MN h_v_val lt_lh1 lt_ll2]
    exact lo_hi_lt h_MN lt_lh1 lt_ll2
  · rw [lo_hi_val h_MN h_v_val lt_lh2 lt_ll3]
    exact lo_hi_lt h_MN lt_lh2 lt_ll3
  · exact lt_65536_of_lt_M h_MN lt_lh3

/-- Shift by the low bits and discard two limbs. -/
lemma srl_within_byte_shift_2 {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (M N : ℕ) (h_MN : M * N = 65536)
    {b0 b1 b2 b3 ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 v0123 : ZMod p}
    (h_v_val : v0123.val = M)
    (lt_ll0 : ll0.val < N) (lt_ll1 : ll1.val < N)
    (lt_ll2 : ll2.val < N) (lt_ll3 : ll3.val < N)
    (lt_lh0 : hl0.val < M) (lt_lh1 : hl1.val < M)
    (lt_lh2 : hl2.val < M) (lt_lh3 : hl3.val < M)
    (h_b0 : b0 = hl0 * ((N : ℕ) : ZMod p) + ll0)
    (h_b1 : b1 = hl1 * ((N : ℕ) : ZMod p) + ll1)
    (h_b2 : b2 = hl2 * ((N : ℕ) : ZMod p) + ll2)
    (h_b3 : b3 = hl3 * ((N : ℕ) : ZMod p) + ll3) :
    (Word.toBitVec64 #v[hl2 + ll3 * v0123, hl3, 0, 0]).toNat
    = (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat / (N * 2 ^ 32) := by
  rw [show N * 2 ^ 32 = N * 2 ^ 16 * 2 ^ 16 by rw [Nat.mul_assoc]; rfl,
    ← Nat.div_div_eq_div_mul,
    ← srl_within_byte_shift_1 M N h_MN h_v_val lt_ll0 lt_ll1 lt_ll2 lt_ll3
      lt_lh0 lt_lh1 lt_lh2 lt_lh3 h_b0 h_b1 h_b2 h_b3]
  apply dropLow
  · rw [lo_hi_val h_MN h_v_val lt_lh1 lt_ll2]
    exact lo_hi_lt h_MN lt_lh1 lt_ll2
  · rw [lo_hi_val h_MN h_v_val lt_lh2 lt_ll3]
    exact lo_hi_lt h_MN lt_lh2 lt_ll3
  · exact lt_65536_of_lt_M h_MN lt_lh3
  · simp

/-- Shift by the low bits and discard three limbs. -/
lemma srl_within_byte_shift_3 {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (M N : ℕ) (h_MN : M * N = 65536)
    {b0 b1 b2 b3 ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 : ZMod p}
    (lt_ll0 : ll0.val < N) (lt_ll1 : ll1.val < N)
    (lt_ll2 : ll2.val < N) (lt_ll3 : ll3.val < N)
    (lt_lh0 : hl0.val < M) (lt_lh1 : hl1.val < M)
    (lt_lh2 : hl2.val < M) (lt_lh3 : hl3.val < M)
    (h_b0 : b0 = hl0 * ((N : ℕ) : ZMod p) + ll0)
    (h_b1 : b1 = hl1 * ((N : ℕ) : ZMod p) + ll1)
    (h_b2 : b2 = hl2 * ((N : ℕ) : ZMod p) + ll2)
    (h_b3 : b3 = hl3 * ((N : ℕ) : ZMod p) + ll3) :
    (Word.toBitVec64 #v[hl3, 0, 0, 0]).toNat
    = (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat / (N * 2 ^ 48) := by
  have h_v_val : (M : ZMod p).val = M :=
    ZMod.val_natCast_of_lt (N_lt_p (M := N) (by rw [Nat.mul_comm]; exact h_MN))
  rw [show N * 2 ^ 48 = N * 2 ^ 32 * 2 ^ 16 by rw [Nat.mul_assoc]; rfl,
    ← Nat.div_div_eq_div_mul,
    ← srl_within_byte_shift_2 M N h_MN h_v_val lt_ll0 lt_ll1 lt_ll2 lt_ll3
      lt_lh0 lt_lh1 lt_lh2 lt_lh3 h_b0 h_b1 h_b2 h_b3]
  apply dropLow
  · rw [lo_hi_val h_MN h_v_val lt_lh2 lt_ll3]
    exact lo_hi_lt h_MN lt_lh2 lt_ll3
  · exact lt_65536_of_lt_M h_MN lt_lh3
  · simp
  · simp

/-- Convenience wrapper for `spec.srl_common`'s `byte_shift=0` case (su160 = 1).
Combines `splitLimb`, bound normalization, and the `>>>`-to-`/` bridge
so each within-byte sub-case can be closed by providing only the cb_i substitution
facts and the numeric (S, M, N) triple.

Mirrors `sll_close_cb4cb5_zero_case` (ShiftLeft/Common.lean:185); the role-swap
between SLL and SR puts `M = 2^(16-S)` (the v0123 value) and `N = 2^S` (the shift
amount factor) — opposite of SLL where `M = 2^S` and `N = 2^(16-S)`. -/
lemma srl_close_su16_0_case {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (S : ℕ) (h_S_le : S ≤ 15) (M N : ℕ)
    (h_MN : M * N = 65536) (h_M_pos : 0 < M) (h_M_eq : M = 2 ^ (16 - S))
    (h_N_eq : N = 2 ^ S)
    {cb0 cb1 cb2 cb3 cb4 cb5 v0123 b0 b1 b2 b3
      ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 : ZMod p}
    (h_M_lt_p : M < p) (h_v0123_explicit : v0123 = ((M : ℕ) : ZMod p))
    (h_inner_eq : cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p) + cb3 * 8
                  = ((S : ℕ) : ZMod p))
    (h_total_eq : cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32
                  = ((S : ℕ) : ZMod p))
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
                              hl2 + ll3 * v0123, hl3]).toNat
    = (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val := by
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_v_val : v0123.val = M := by
    rw [h_v0123_explicit]; exact ZMod.val_natCast_of_lt h_M_lt_p
  -- Normalize bounds using h_inner_eq. For SR, ll < 2^S (the inner sum), hl < 2^(16-S).
  have h_inner_val := inner_val (by omega) h_inner_eq
  have h_inner_hi_val := inner_hi_val (by omega) h_inner_eq
  rw [h_inner_val] at lt_ll0 lt_ll1 lt_ll2 lt_ll3
  rw [h_inner_hi_val] at lt_lh0 lt_lh1 lt_lh2 lt_lh3
  -- Total shift = S.
  have h_total_val : (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val
                      = S := by
    rw [h_total_eq]; exact ZMod.val_natCast_of_lt (by omega)
  rw [h_total_val]
  have h_b0' := splitLimb h_MN h_M_pos h_v_val h_b0_dec
  have h_b1' := splitLimb h_MN h_M_pos h_v_val h_b1_dec
  have h_b2' := splitLimb h_MN h_M_pos h_v_val h_b2_dec
  have h_b3' := splitLimb h_MN h_M_pos h_v_val h_b3_dec
  -- Bridge `/ 2^S` to `/ N`.
  rw [show (2 : ℕ) ^ S = N from h_N_eq.symm]
  -- Convert bounds from `2^S`/`2^(16-S)` to `N`/`M`.
  have h_lt_ll0 : ll0.val < N := by rw [h_N_eq]; exact lt_ll0
  have h_lt_ll1 : ll1.val < N := by rw [h_N_eq]; exact lt_ll1
  have h_lt_ll2 : ll2.val < N := by rw [h_N_eq]; exact lt_ll2
  have h_lt_ll3 : ll3.val < N := by rw [h_N_eq]; exact lt_ll3
  have h_lt_lh0 : hl0.val < M := by rw [h_M_eq]; exact lt_lh0
  have h_lt_lh1 : hl1.val < M := by rw [h_M_eq]; exact lt_lh1
  have h_lt_lh2 : hl2.val < M := by rw [h_M_eq]; exact lt_lh2
  have h_lt_lh3 : hl3.val < M := by rw [h_M_eq]; exact lt_lh3
  exact srl_within_byte_shift M N h_MN h_v_val
    h_lt_ll0 h_lt_ll1 h_lt_ll2 h_lt_ll3 h_lt_lh0 h_lt_lh1 h_lt_lh2 h_lt_lh3
    h_b0' h_b1' h_b2' h_b3'

/-- Wrapper for `spec.srl_common`'s `byte_shift=1` case (su161 = 1, cb4=1, cb5=0).
Total shift = S + 16. -/
lemma srl_close_su16_1_case {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (S : ℕ) (h_S_le : S ≤ 15) (M N : ℕ)
    (h_MN : M * N = 65536) (h_M_pos : 0 < M) (h_M_eq : M = 2 ^ (16 - S))
    (h_N_eq : N = 2 ^ S)
    {cb0 cb1 cb2 cb3 cb4 cb5 v0123 b0 b1 b2 b3
      ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 : ZMod p}
    (h_M_lt_p : M < p) (h_v0123_explicit : v0123 = ((M : ℕ) : ZMod p))
    (h_inner_eq : cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p) + cb3 * 8
                  = ((S : ℕ) : ZMod p))
    (h_total_eq : cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32
                  = (((S + 16) : ℕ) : ZMod p))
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
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_v_val : v0123.val = M := by
    rw [h_v0123_explicit]; exact ZMod.val_natCast_of_lt h_M_lt_p
  have h_inner_val := inner_val (by omega) h_inner_eq
  have h_inner_hi_val := inner_hi_val (by omega) h_inner_eq
  rw [h_inner_val] at lt_ll0 lt_ll1 lt_ll2 lt_ll3
  rw [h_inner_hi_val] at lt_lh0 lt_lh1 lt_lh2 lt_lh3
  have h_total_val : (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val
                      = S + 16 := by
    rw [h_total_eq]; exact ZMod.val_natCast_of_lt (by omega)
  rw [h_total_val]
  have h_b0' := splitLimb h_MN h_M_pos h_v_val h_b0_dec
  have h_b1' := splitLimb h_MN h_M_pos h_v_val h_b1_dec
  have h_b2' := splitLimb h_MN h_M_pos h_v_val h_b2_dec
  have h_b3' := splitLimb h_MN h_M_pos h_v_val h_b3_dec
  -- Bridge `/ 2^(S+16)` to `/ (N * 2^16)`.
  rw [show (2 : ℕ) ^ (S + 16) = N * 2 ^ 16 from by rw [pow_add, h_N_eq]]
  have h_lt_ll0 : ll0.val < N := by rw [h_N_eq]; exact lt_ll0
  have h_lt_ll1 : ll1.val < N := by rw [h_N_eq]; exact lt_ll1
  have h_lt_ll2 : ll2.val < N := by rw [h_N_eq]; exact lt_ll2
  have h_lt_ll3 : ll3.val < N := by rw [h_N_eq]; exact lt_ll3
  have h_lt_lh0 : hl0.val < M := by rw [h_M_eq]; exact lt_lh0
  have h_lt_lh1 : hl1.val < M := by rw [h_M_eq]; exact lt_lh1
  have h_lt_lh2 : hl2.val < M := by rw [h_M_eq]; exact lt_lh2
  have h_lt_lh3 : hl3.val < M := by rw [h_M_eq]; exact lt_lh3
  exact srl_within_byte_shift_1 M N h_MN h_v_val
    h_lt_ll0 h_lt_ll1 h_lt_ll2 h_lt_ll3 h_lt_lh0 h_lt_lh1 h_lt_lh2 h_lt_lh3
    h_b0' h_b1' h_b2' h_b3'

/-- Wrapper for `spec.srl_common`'s `byte_shift=2` case (su162 = 1, cb4=0, cb5=1).
Total shift = S + 32. -/
lemma srl_close_su16_2_case {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (S : ℕ) (h_S_le : S ≤ 15) (M N : ℕ)
    (h_MN : M * N = 65536) (h_M_pos : 0 < M) (h_M_eq : M = 2 ^ (16 - S))
    (h_N_eq : N = 2 ^ S)
    {cb0 cb1 cb2 cb3 cb4 cb5 v0123 b0 b1 b2 b3
      ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 : ZMod p}
    (h_M_lt_p : M < p) (h_v0123_explicit : v0123 = ((M : ℕ) : ZMod p))
    (h_inner_eq : cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p) + cb3 * 8
                  = ((S : ℕ) : ZMod p))
    (h_total_eq : cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32
                  = (((S + 32) : ℕ) : ZMod p))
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
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_v_val : v0123.val = M := by
    rw [h_v0123_explicit]; exact ZMod.val_natCast_of_lt h_M_lt_p
  have h_inner_val := inner_val (by omega) h_inner_eq
  have h_inner_hi_val := inner_hi_val (by omega) h_inner_eq
  rw [h_inner_val] at lt_ll0 lt_ll1 lt_ll2 lt_ll3
  rw [h_inner_hi_val] at lt_lh0 lt_lh1 lt_lh2 lt_lh3
  have h_total_val : (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val
                      = S + 32 := by
    rw [h_total_eq]; exact ZMod.val_natCast_of_lt (by omega)
  rw [h_total_val]
  have h_b0' := splitLimb h_MN h_M_pos h_v_val h_b0_dec
  have h_b1' := splitLimb h_MN h_M_pos h_v_val h_b1_dec
  have h_b2' := splitLimb h_MN h_M_pos h_v_val h_b2_dec
  have h_b3' := splitLimb h_MN h_M_pos h_v_val h_b3_dec
  rw [show (2 : ℕ) ^ (S + 32) = N * 2 ^ 32 from by rw [pow_add, h_N_eq]]
  have h_lt_ll0 : ll0.val < N := by rw [h_N_eq]; exact lt_ll0
  have h_lt_ll1 : ll1.val < N := by rw [h_N_eq]; exact lt_ll1
  have h_lt_ll2 : ll2.val < N := by rw [h_N_eq]; exact lt_ll2
  have h_lt_ll3 : ll3.val < N := by rw [h_N_eq]; exact lt_ll3
  have h_lt_lh0 : hl0.val < M := by rw [h_M_eq]; exact lt_lh0
  have h_lt_lh1 : hl1.val < M := by rw [h_M_eq]; exact lt_lh1
  have h_lt_lh2 : hl2.val < M := by rw [h_M_eq]; exact lt_lh2
  have h_lt_lh3 : hl3.val < M := by rw [h_M_eq]; exact lt_lh3
  exact srl_within_byte_shift_2 M N h_MN h_v_val
    h_lt_ll0 h_lt_ll1 h_lt_ll2 h_lt_ll3 h_lt_lh0 h_lt_lh1 h_lt_lh2 h_lt_lh3
    h_b0' h_b1' h_b2' h_b3'

/-- Wrapper for `spec.srl_common`'s `byte_shift=3` case (su163 = 1, cb4=1, cb5=1).
Total shift = S + 48. -/
lemma srl_close_su16_3_case {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (S : ℕ) (h_S_le : S ≤ 15) (M N : ℕ)
    (h_MN : M * N = 65536) (h_M_pos : 0 < M) (h_M_eq : M = 2 ^ (16 - S))
    (h_N_eq : N = 2 ^ S)
    {cb0 cb1 cb2 cb3 cb4 cb5 v0123 b0 b1 b2 b3
      ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 : ZMod p}
    (h_M_lt_p : M < p) (h_v0123_explicit : v0123 = ((M : ℕ) : ZMod p))
    (h_inner_eq : cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p) + cb3 * 8
                  = ((S : ℕ) : ZMod p))
    (h_total_eq : cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32
                  = (((S + 48) : ℕ) : ZMod p))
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
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_v_val : v0123.val = M := by
    rw [h_v0123_explicit]; exact ZMod.val_natCast_of_lt h_M_lt_p
  have h_inner_val := inner_val (by omega) h_inner_eq
  have h_inner_hi_val := inner_hi_val (by omega) h_inner_eq
  rw [h_inner_val] at lt_ll0 lt_ll1 lt_ll2 lt_ll3
  rw [h_inner_hi_val] at lt_lh0 lt_lh1 lt_lh2 lt_lh3
  have h_total_val : (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val
                      = S + 48 := by
    rw [h_total_eq]; exact ZMod.val_natCast_of_lt (by omega)
  rw [h_total_val]
  have h_b0' := splitLimb h_MN h_M_pos h_v_val h_b0_dec
  have h_b1' := splitLimb h_MN h_M_pos h_v_val h_b1_dec
  have h_b2' := splitLimb h_MN h_M_pos h_v_val h_b2_dec
  have h_b3' := splitLimb h_MN h_M_pos h_v_val h_b3_dec
  rw [show (2 : ℕ) ^ (S + 48) = N * 2 ^ 48 from by rw [pow_add, h_N_eq]]
  have h_lt_ll0 : ll0.val < N := by rw [h_N_eq]; exact lt_ll0
  have h_lt_ll1 : ll1.val < N := by rw [h_N_eq]; exact lt_ll1
  have h_lt_ll2 : ll2.val < N := by rw [h_N_eq]; exact lt_ll2
  have h_lt_ll3 : ll3.val < N := by rw [h_N_eq]; exact lt_ll3
  have h_lt_lh0 : hl0.val < M := by rw [h_M_eq]; exact lt_lh0
  have h_lt_lh1 : hl1.val < M := by rw [h_M_eq]; exact lt_lh1
  have h_lt_lh2 : hl2.val < M := by rw [h_M_eq]; exact lt_lh2
  have h_lt_lh3 : hl3.val < M := by rw [h_M_eq]; exact lt_lh3
  exact srl_within_byte_shift_3 M N h_MN
    h_lt_ll0 h_lt_ll1 h_lt_ll2 h_lt_ll3 h_lt_lh0 h_lt_lh1 h_lt_lh2 h_lt_lh3
    h_b0' h_b1' h_b2' h_b3'

end SP1Clean.ShiftRightMath
