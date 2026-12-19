module

public import SP1Clean.Proofs.Chips.ShiftRightChip.Logical
import SP1Clean.Math.ShiftAmount
import SP1Clean.Math.ShiftBounds
public import SP1Clean.Math.HWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Set
import Mathlib.Tactic.Use

/-! # Arithmetic and word right shifts

Sign-fill converts the unsigned quotient into an arithmetic shift. The word
variants first restrict the numerator and shift count to their low bits.
-/

public section

namespace SP1Clean.ShiftRightMath

open SP1Clean
open SP1Clean.ShiftBounds

attribute [local instance] SP1Clean.neZero_of_limb_bound

/-! ## SRA chain (arithmetic right shift): sign-fill on top of the SRL division -/

/-- Bridge `(Word.toBitVec64 b).msb` to a Nat predicate on the high limb.
For a U64-bounded word, the 64-bit BitVec's msb (bit 63) sits in the high limb
`b[3]` (which occupies bit positions 48..63 of the combined Nat). Used by SRA/SRAW
proofs to bridge `BitVec.sshiftRight` semantics (case-splits on msb) to the
`U16MSBOperation` constraint on `b[3]` (case-splits on `b[3].val ≥ 32768 = 2^15`). -/
lemma toBitVec64_msb_eq_b3_ge {p : ℕ} [NeZero p]
    {b : Word (ZMod p)} (h_isU64 : Word.isU64 b) :
    (Word.toBitVec64 b).msb = decide (b[3].val ≥ 32768) := by
  have ⟨b0_16, b1_16, b2_16, b3_16⟩ := Word.lt_cases_of_isU64 h_isU64
  rw [BitVec.msb_eq_decide, Word.toBitVec64_toNat h_isU64, Word.toNat_def]
  -- Goal: decide (2^(64-1) ≤ b0+b1*2^16+b2*2^32+b3*2^48) = decide (b3 ≥ 32768)
  -- Substitute concrete numerics so omega can close.
  have e16 : (2 : ℕ) ^ 16 = 65536 := by decide
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by decide
  have e48 : (2 : ℕ) ^ 48 = 281474976710656 := by decide
  have e63 : (2 : ℕ) ^ (64 - 1) = 9223372036854775808 := by decide
  rw [e16, e32, e48, e63] at *
  congr 1; apply propext; omega

/-- The factors multiply to one limb radix and the complementary power fits
in the field. These bounds suffice for every window and sign case. -/
theorem rightFactors {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]
    {cb0 cb1 cb2 cb3 v01 v012 v0123 : ZMod p}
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

/-- Sign extension adds the high one bits above the shifted limb.
The low part is strictly below the complementary power. -/
private lemma sign_fill_limb_val {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (S : ℕ) (h_S_le : S ≤ 15) (M : ℕ) (h_M_eq : M = 2 ^ (16 - S))
    {cb0 cb1 cb2 cb3 v0123 hl : ZMod p}
    (h_v0123_explicit : v0123 = ((M : ℕ) : ZMod p))
    (h_inner_eq : cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p) + cb3 * 8
                  = ((S : ℕ) : ZMod p))
    (lt_hl : hl.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
                                  + cb3 * 8) : ZMod p).val) :
    (hl + (((65536 : ℕ) : ZMod p) - v0123)).val = hl.val + (65536 - M) := by
  have hp : 2 ^ 17 < p := Fact.out
  have bound : M ≤ 65536 := by
    rw [h_M_eq, show (65536 : ℕ) = 2 ^ 16 from rfl]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  rw [inner_hi_val (by omega) h_inner_eq, ← h_M_eq] at lt_hl
  have cast : hl + (((65536 : ℕ) : ZMod p) - v0123) =
      ((hl.val + (65536 - M) : ℕ) : ZMod p) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_sub bound, h_v0123_explicit]
  rw [cast, ZMod.val_natCast_of_lt (by omega)]

/-- Two complementary portions of adjacent limbs fit in one shifted limb. -/
lemma limb_result_lt {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    {cb0 cb1 cb2 cb3 v01 v012 v0123 hl ll : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_hl : hl.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
                                  + cb3 * 8) : ZMod p).val)
    (lt_ll : ll.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
                            + cb3 * 8 : ZMod p).val) :
    (hl + ll * v0123).val < 65536 := by
  obtain ⟨s, m, n, bound, radix, -, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  rw [inner_hi_val (by omega) inner, ← left] at lt_hl
  rw [inner_val (by omega) inner, ← right] at lt_ll
  have factor : v0123.val = m := by rw [power, ZMod.val_natCast_of_lt fits]
  rw [lo_hi_val radix factor lt_hl lt_ll]
  exact lo_hi_lt radix lt_hl lt_ll

/-- Filling in the high bits of a shifted negative limb preserves its range. -/
lemma sign_fill_lt {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    {cb0 cb1 cb2 cb3 v01 v012 v0123 hl : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_hl : hl.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
                                  + cb3 * 8) : ZMod p).val) :
    (hl + (((65536 : ℕ) : ZMod p) - v0123)).val < 65536 := by
  obtain ⟨s, m, n, bound, radix, -, left, -, -, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  rw [sign_fill_limb_val s bound m left power inner lt_hl]
  rw [inner_hi_val (by omega) inner, ← left] at lt_hl
  have le : m ≤ 65536 := Nat.le_of_dvd (by decide) ⟨n, radix.symm⟩
  omega

/-- A disabled high-limb split has no carry into the word result.
The split first cancels in the field, then lifts without wrap. -/
lemma higher_lower_zero {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    {cb0 cb1 cb2 cb3 v01 v012 v0123 hl ll : ZMod p}
    (b_cb0 : cb0 = 0 ∨ cb0 = 1) (b_cb1 : cb1 = 0 ∨ cb1 = 1)
    (b_cb2 : cb2 = 0 ∨ cb2 = 1) (b_cb3 : cb3 = 0 ∨ cb3 = 1)
    (eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1))
    (eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1))
    (eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1))
    (lt_hl : hl.val < 2 ^ (16 - (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
                                  + cb3 * 8) : ZMod p).val)
    (lt_ll : ll.val < 2 ^ (cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p)
                            + cb3 * 8 : ZMod p).val)
    (h_dec : hl * 65536 + ll * v0123 = 0) :
    hl = 0 ∧ ll = 0 := by
  obtain ⟨s, m, n, bound, radix, pos, left, right, fits, inner, power⟩ :=
    rightFactors b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
  rw [inner_hi_val (by omega) inner, ← left] at lt_hl
  rw [inner_val (by omega) inner, ← right] at lt_ll
  have factor : v0123.val = m := by rw [power, ZMod.val_natCast_of_lt fits]
  have split : (0 : ZMod p) = hl * (n : ZMod p) + ll :=
    splitLimb radix pos factor (by simpa using h_dec.symm)
  have zero := congrArg ZMod.val split
  rw [ZMod.val_zero, hi_lo_val radix lt_hl lt_ll] at zero
  have parts := Nat.add_eq_zero_iff.mp zero.symm
  exact ⟨(ZMod.val_eq_zero hl).mp ((Nat.mul_eq_zero.mp parts.1).resolve_right
    (N_pos radix).ne'), (ZMod.val_eq_zero ll).mp parts.2⟩

/-- For `X < 2^W` and `K ∣ 2^W`, `X / K + 2^W - 2^W/K = 2^W - 1 - (2^W - 1 - X) / K`.
Used by `sra_close_su16_*_case` (W=64) and `sraw_close_su16_*_case_msb1` (W=32) to
bridge the SRL/SRLW `B/N` form to the SRA/SRAW `2^W - 1 - (2^W-1-B)/N` form coming
from `BitVec.toNat_sshiftRight_of_msb_true`. -/
lemma sra_div_identity_w (W X K : ℕ) (h_X : X < 2 ^ W) (h_K_pos : 0 < K)
    (h_K_dvd : K ∣ 2 ^ W) :
    X / K + 2 ^ W - 2 ^ W / K = 2 ^ W - 1 - (2 ^ W - 1 - X) / K := by
  obtain ⟨Q, hQ⟩ := h_K_dvd
  have h_div_2_W : (2 : ℕ) ^ W / K = Q := by
    rw [hQ]; exact Nat.mul_div_cancel_left Q h_K_pos
  have h_KQ : K * Q = 2 ^ W := hQ.symm
  set q := X / K with hq_def
  set r := X % K with hr_def
  have h_X_dec : K * q + r = X := Nat.div_add_mod X K
  have h_r_lt : r < K := Nat.mod_lt X h_K_pos
  have h_q_lt : q < Q := by
    have h_qK_le_X : q * K ≤ X := Nat.div_mul_le_self X K
    have h_X_lt_KQ : X < K * Q := by rw [← hQ]; exact h_X
    have h_qK_lt_KQ : q * K < Q * K := by
      calc q * K ≤ X := h_qK_le_X
        _ < K * Q := h_X_lt_KQ
        _ = Q * K := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right h_qK_lt_KQ
  have h_q_succ_le_Q : q + 1 ≤ Q := h_q_lt
  have h_KQ_split : K * Q = K * q + K + K * (Q - q - 1) := by
    have h_Q_decomp : Q = (q + 1) + (Q - q - 1) := by omega
    calc K * Q = K * ((q + 1) + (Q - q - 1)) := by rw [← h_Q_decomp]
      _ = K * (q + 1) + K * (Q - q - 1) := by rw [Nat.mul_add]
      _ = K * q + K + K * (Q - q - 1) := by rw [Nat.mul_add, Nat.mul_one]
  have h_alg : 2 ^ W - 1 - X = K * (Q - q - 1) + (K - 1 - r) := by
    rw [← h_KQ]
    rw [h_KQ_split, ← h_X_dec]
    omega
  have h_div_eq : (2 ^ W - 1 - X) / K = Q - q - 1 := by
    rw [h_alg, Nat.mul_add_div h_K_pos]
    rw [Nat.div_eq_of_lt (by omega : K - 1 - r < K)]
    omega
  rw [h_div_2_W, h_div_eq]
  omega

/-- `2^S ∣ 2^W` when `S ≤ W`. -/
lemma sra_pow_dvd_w (W S : ℕ) (h_S : S ≤ W) : 2 ^ S ∣ 2 ^ W :=
  pow_dvd_pow 2 h_S

/-- `2^W / 2^S = 2^(W - S)` when `S ≤ W`. -/
lemma sra_pow_div_pow_w (W S : ℕ) (h_S : S ≤ W) : (2 : ℕ) ^ W / 2 ^ S = 2 ^ (W - S) := by
  rw [show (2 : ℕ) ^ W = 2 ^ S * 2 ^ (W - S) from by rw [← pow_add]; congr 1; omega]
  exact Nat.mul_div_cancel_left _ (by positivity)

/-- W=64 specialization of `sra_div_identity_w`. -/
lemma sra_div_identity_64 (X K : ℕ) (h_X : X < 2 ^ 64) (h_K_pos : 0 < K)
    (h_K_dvd : K ∣ 2 ^ 64) :
    X / K + 2 ^ 64 - 2 ^ 64 / K = 2 ^ 64 - 1 - (2 ^ 64 - 1 - X) / K :=
  sra_div_identity_w 64 X K h_X h_K_pos h_K_dvd

/-- W=32 specialization of `sra_div_identity_w`. -/
lemma sra_div_identity_32 (X K : ℕ) (h_X : X < 2 ^ 32) (h_K_pos : 0 < K)
    (h_K_dvd : K ∣ 2 ^ 32) :
    X / K + 2 ^ 32 - 2 ^ 32 / K = 2 ^ 32 - 1 - (2 ^ 32 - 1 - X) / K :=
  sra_div_identity_w 32 X K h_X h_K_pos h_K_dvd

/-- SRA byte_shift=0 (su160=1) close wrapper for the msb_b=1 arm.
Mirrors `srl_close_su16_0_case` but with the sign-extending output: the chip's
a3 = hl3 + (65536 - v0123) (correction baked in), and the conclusion is in the
signed-complement form from `BitVec.toNat_sshiftRight_of_msb_true`. -/
lemma sra_close_su16_0_case {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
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
                              hl2 + ll3 * v0123, hl3 + (((65536 : ℕ) : ZMod p) - v0123)]).toNat
    = 2 ^ 64 - 1 - (2 ^ 64 - 1 - (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat)
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val := by
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  -- Get the SRL identity for the unsigned-quotient direction
  have h_srl := srl_close_su16_0_case S h_S_le M N h_MN h_M_pos h_M_eq h_N_eq
    h_M_lt_p h_v0123_explicit h_inner_eq h_total_eq
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3
    h_b0_dec h_b1_dec h_b2_dec h_b3_dec
  -- The limb-3 sign-fill `val`, shared with the other byte-shift cases.
  have h_add3_val :=
    sign_fill_limb_val S h_S_le M h_M_eq h_v0123_explicit h_inner_eq lt_lh3
  -- cb-total val = S
  have h_total_val : (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val = S := by
    rw [h_total_eq]; exact ZMod.val_natCast_of_lt (by omega)
  -- Limb-3 bridge: SRA.toNat ≡ SRL.toNat + (65536 - M) * 2^48 (mod 2^64)
  have h_bridge : (Word.toBitVec64 #v[hl0 + ll1 * v0123, hl1 + ll2 * v0123,
                                            hl2 + ll3 * v0123,
                                            hl3 + (((65536 : ℕ) : ZMod p) - v0123)]).toNat
                = ((Word.toBitVec64 #v[hl0 + ll1 * v0123, hl1 + ll2 * v0123,
                                              hl2 + ll3 * v0123, hl3]).toNat
                   + (65536 - M) * 2 ^ 48) % 2 ^ 64 := by
    unfold Word.toBitVec64
    simp only [BitVec.toNat_ofNat, Word.toNat_def, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [h_add3_val, Nat.mod_add_mod]
    congr 1; ring
  rw [h_bridge, h_srl, h_total_val]
  -- Apply sra_div_identity_64 to bridge to the signed-complement form
  have h_B_lt : (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat < 2 ^ 64 :=
    (Word.toBitVec64 #v[b0, b1, b2, b3]).isLt
  have h_2S_pos : 0 < (2 : ℕ) ^ S := Nat.two_pow_pos S
  have h_2S_dvd : (2 : ℕ) ^ S ∣ 2 ^ 64 := sra_pow_dvd_w 64 S (by omega)
  have h_div_2W : (2 : ℕ) ^ 64 / 2 ^ S = 2 ^ (64 - S) := sra_pow_div_pow_w 64 S (by omega)
  have h_sra_id := sra_div_identity_64 _ _ h_B_lt h_2S_pos h_2S_dvd
  rw [h_div_2W] at h_sra_id
  -- (65536 - M) * 2^48 = 2^64 - 2^(64 - S)
  have h_M_2_48 : M * 2 ^ 48 = 2 ^ (64 - S) := by
    rw [h_M_eq, ← Nat.pow_add]; congr 1; omega
  have h_65536_2_48 : (65536 : ℕ) * 2 ^ 48 = 2 ^ 64 := by decide
  have h_fill_eq : (65536 - M) * 2 ^ 48 = 2 ^ 64 - 2 ^ (64 - S) := by
    rw [Nat.sub_mul, h_M_2_48, h_65536_2_48]
  -- 2^(64-S) ≤ 2^64
  have h_2S_le_64 : (2 : ℕ) ^ (64 - S) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  -- (B.toNat / 2^S + (65536 - M) * 2^48) = B.toNat/2^S + 2^64 - 2^(64-S), and that sum < 2^64
  rw [h_fill_eq]
  have h_div_lt : (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat / 2 ^ S < 2 ^ (64 - S) := by
    rw [Nat.div_lt_iff_lt_mul h_2S_pos,
        show (2 : ℕ) ^ (64 - S) * 2 ^ S = 2 ^ 64 from by rw [← Nat.pow_add]; congr 1; omega]
    exact h_B_lt
  have h_sum_lt : (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat / 2 ^ S
                  + (2 ^ 64 - 2 ^ (64 - S)) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h_sum_lt, ← Nat.add_sub_assoc h_2S_le_64]
  exact h_sra_id

/-- SRA byte_shift=1 (su161=1) close wrapper for the msb_b=1 arm. -/
lemma sra_close_su16_1_case {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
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
    (Word.toBitVec64 #v[hl1 + ll2 * v0123, hl2 + ll3 * v0123,
                              hl3 + (((65536 : ℕ) : ZMod p) - v0123),
                              ((65535 : ℕ) : ZMod p)]).toNat
    = 2 ^ 64 - 1 - (2 ^ 64 - 1 - (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat)
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val := by
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_srl := srl_close_su16_1_case S h_S_le M N h_MN h_M_pos h_M_eq h_N_eq
    h_M_lt_p h_v0123_explicit h_inner_eq h_total_eq
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3
    h_b0_dec h_b1_dec h_b2_dec h_b3_dec
  have h_65535_val : ((65535 : ℕ) : ZMod p).val = 65535 := ZMod.val_natCast_of_lt (by omega)
  have h_add3_val :=
    sign_fill_limb_val S h_S_le M h_M_eq h_v0123_explicit h_inner_eq lt_lh3
  have h_total_val : (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val
                      = S + 16 := by
    rw [h_total_eq]; exact ZMod.val_natCast_of_lt (by omega)
  -- Limb bridge: SRA.toNat ≡ SRL.toNat + ((65536-M)*2^32 + 65535*2^48) (mod 2^64).
  -- SRL output: #v[hl1+ll2*v0123, hl2+ll3*v0123, hl3, 0]
  -- SRA output: #v[hl1+ll2*v0123, hl2+ll3*v0123, hl3+(65536-v0123), 65535]
  have h_bridge : (Word.toBitVec64 #v[hl1 + ll2 * v0123, hl2 + ll3 * v0123,
                                            hl3 + (((65536 : ℕ) : ZMod p) - v0123),
                                            ((65535 : ℕ) : ZMod p)]).toNat
                = ((Word.toBitVec64 #v[hl1 + ll2 * v0123, hl2 + ll3 * v0123,
                                              hl3, 0]).toNat
                   + ((65536 - M) * 2 ^ 32 + 65535 * 2 ^ 48)) % 2 ^ 64 := by
    unfold Word.toBitVec64
    simp only [BitVec.toNat_ofNat, Word.toNat_def, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
      ZMod.val_zero]
    rw [h_add3_val, h_65535_val]; omega
  rw [h_bridge, h_srl, h_total_val]
  have h_B_lt : (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat < 2 ^ 64 :=
    (Word.toBitVec64 #v[b0, b1, b2, b3]).isLt
  have h_K_pos : 0 < (2 : ℕ) ^ (S + 16) := Nat.two_pow_pos (S + 16)
  have h_K_dvd : (2 : ℕ) ^ (S + 16) ∣ 2 ^ 64 := sra_pow_dvd_w 64 (S + 16) (by omega)
  have h_div_K : (2 : ℕ) ^ 64 / 2 ^ (S + 16) = 2 ^ (48 - S) := by
    rw [sra_pow_div_pow_w 64 (S + 16) (by omega)]; congr 1; omega
  have h_sra_id := sra_div_identity_64 _ _ h_B_lt h_K_pos h_K_dvd
  rw [h_div_K] at h_sra_id
  -- Fill identity: (65536-M)*2^32 + 65535*2^48 = 2^64 - 2^(48-S)
  have h_M_2_32 : M * 2 ^ 32 = 2 ^ (48 - S) := by
    rw [h_M_eq, ← Nat.pow_add]; congr 1; omega
  have h_65536_2_32 : (65536 : ℕ) * 2 ^ 32 = 2 ^ 48 := by decide
  have h_65535_2_48 : (65535 : ℕ) * 2 ^ 48 = 2 ^ 64 - 2 ^ 48 := by decide
  have h_fill_eq : (65536 - M) * 2 ^ 32 + 65535 * 2 ^ 48 = 2 ^ 64 - 2 ^ (48 - S) := by
    rw [Nat.sub_mul, h_M_2_32, h_65536_2_32, h_65535_2_48]
    have h_pow_le : (2 : ℕ) ^ (48 - S) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h_K_le_64 : (2 : ℕ) ^ (48 - S) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [h_fill_eq]
  have h_div_lt : (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat / 2 ^ (S + 16) < 2 ^ (48 - S) := by
    rw [Nat.div_lt_iff_lt_mul h_K_pos,
        show (2 : ℕ) ^ (48 - S) * 2 ^ (S + 16) = 2 ^ 64 from by rw [← Nat.pow_add]; congr 1; omega]
    exact h_B_lt
  have h_sum_lt : (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat / 2 ^ (S + 16)
                  + (2 ^ 64 - 2 ^ (48 - S)) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h_sum_lt, ← Nat.add_sub_assoc h_K_le_64]
  exact h_sra_id

/-- SRA byte_shift=2 (su162=1) close wrapper for the msb_b=1 arm. -/
lemma sra_close_su16_2_case {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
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
    (Word.toBitVec64 #v[hl2 + ll3 * v0123, hl3 + (((65536 : ℕ) : ZMod p) - v0123),
                              ((65535 : ℕ) : ZMod p), ((65535 : ℕ) : ZMod p)]).toNat
    = 2 ^ 64 - 1 - (2 ^ 64 - 1 - (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat)
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val := by
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_srl := srl_close_su16_2_case S h_S_le M N h_MN h_M_pos h_M_eq h_N_eq
    h_M_lt_p h_v0123_explicit h_inner_eq h_total_eq
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3
    h_b0_dec h_b1_dec h_b2_dec h_b3_dec
  have h_65535_val : ((65535 : ℕ) : ZMod p).val = 65535 := ZMod.val_natCast_of_lt (by omega)
  have h_add3_val :=
    sign_fill_limb_val S h_S_le M h_M_eq h_v0123_explicit h_inner_eq lt_lh3
  have h_total_val : (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val
                      = S + 32 := by
    rw [h_total_eq]; exact ZMod.val_natCast_of_lt (by omega)
  -- SRL output: #v[hl2+ll3*v0123, hl3, 0, 0]
  -- SRA output: #v[hl2+ll3*v0123, hl3+(65536-v0123), 65535, 65535]
  -- Fill = (65536-M)*2^16 + 65535*2^32 + 65535*2^48 = 2^64 - 2^(32-S)
  have h_bridge : (Word.toBitVec64 #v[hl2 + ll3 * v0123,
                                            hl3 + (((65536 : ℕ) : ZMod p) - v0123),
                                            ((65535 : ℕ) : ZMod p),
                                            ((65535 : ℕ) : ZMod p)]).toNat
                = ((Word.toBitVec64 #v[hl2 + ll3 * v0123, hl3, 0, 0]).toNat
                   + ((65536 - M) * 2 ^ 16 + 65535 * 2 ^ 32 + 65535 * 2 ^ 48)) % 2 ^ 64 := by
    unfold Word.toBitVec64
    simp only [BitVec.toNat_ofNat, Word.toNat_def, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
      ZMod.val_zero]
    rw [h_add3_val, h_65535_val]; omega
  rw [h_bridge, h_srl, h_total_val]
  have h_B_lt : (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat < 2 ^ 64 :=
    (Word.toBitVec64 #v[b0, b1, b2, b3]).isLt
  have h_K_pos : 0 < (2 : ℕ) ^ (S + 32) := Nat.two_pow_pos (S + 32)
  have h_K_dvd : (2 : ℕ) ^ (S + 32) ∣ 2 ^ 64 := sra_pow_dvd_w 64 (S + 32) (by omega)
  have h_div_K : (2 : ℕ) ^ 64 / 2 ^ (S + 32) = 2 ^ (32 - S) := by
    rw [sra_pow_div_pow_w 64 (S + 32) (by omega)]; congr 1; omega
  have h_sra_id := sra_div_identity_64 _ _ h_B_lt h_K_pos h_K_dvd
  rw [h_div_K] at h_sra_id
  -- Fill identity: (65536-M)*2^16 + 65535*2^32 + 65535*2^48 = 2^64 - 2^(32-S)
  have h_M_2_16 : M * 2 ^ 16 = 2 ^ (32 - S) := by
    rw [h_M_eq, ← Nat.pow_add]; congr 1; omega
  have h_65536_2_16 : (65536 : ℕ) * 2 ^ 16 = 2 ^ 32 := by decide
  have h_fill_eq : (65536 - M) * 2 ^ 16 + 65535 * 2 ^ 32 + 65535 * 2 ^ 48 = 2 ^ 64 - 2 ^ (32 - S) := by
    rw [Nat.sub_mul, h_M_2_16, h_65536_2_16]
    have h_pow_le : (2 : ℕ) ^ (32 - S) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
    have e1 : (65535 : ℕ) * 2 ^ 32 = 2 ^ 48 - 2 ^ 32 := by decide
    have e2 : (65535 : ℕ) * 2 ^ 48 = 2 ^ 64 - 2 ^ 48 := by decide
    omega
  have h_K_le_64 : (2 : ℕ) ^ (32 - S) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [h_fill_eq]
  have h_div_lt : (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat / 2 ^ (S + 32) < 2 ^ (32 - S) := by
    rw [Nat.div_lt_iff_lt_mul h_K_pos,
        show (2 : ℕ) ^ (32 - S) * 2 ^ (S + 32) = 2 ^ 64 from by rw [← Nat.pow_add]; congr 1; omega]
    exact h_B_lt
  have h_sum_lt : (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat / 2 ^ (S + 32)
                  + (2 ^ 64 - 2 ^ (32 - S)) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h_sum_lt, ← Nat.add_sub_assoc h_K_le_64]
  exact h_sra_id

/-- SRA byte_shift=3 (su163=1) close wrapper for the msb_b=1 arm. -/
lemma sra_close_su16_3_case {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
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
    (Word.toBitVec64 #v[hl3 + (((65536 : ℕ) : ZMod p) - v0123),
                              ((65535 : ℕ) : ZMod p), ((65535 : ℕ) : ZMod p),
                              ((65535 : ℕ) : ZMod p)]).toNat
    = 2 ^ 64 - 1 - (2 ^ 64 - 1 - (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat)
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val := by
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_srl := srl_close_su16_3_case S h_S_le M N h_MN h_M_pos h_M_eq h_N_eq
    h_M_lt_p h_v0123_explicit h_inner_eq h_total_eq
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3
    h_b0_dec h_b1_dec h_b2_dec h_b3_dec
  have h_65535_val : ((65535 : ℕ) : ZMod p).val = 65535 := ZMod.val_natCast_of_lt (by omega)
  have h_add3_val :=
    sign_fill_limb_val S h_S_le M h_M_eq h_v0123_explicit h_inner_eq lt_lh3
  have h_total_val : (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32).val
                      = S + 48 := by
    rw [h_total_eq]; exact ZMod.val_natCast_of_lt (by omega)
  -- SRL output: #v[hl3, 0, 0, 0]
  -- SRA output: #v[hl3+(65536-v0123), 65535, 65535, 65535]
  -- Fill = (65536-M) + 65535*2^16 + 65535*2^32 + 65535*2^48 = 2^64 - 2^(16-S)
  have h_bridge : (Word.toBitVec64 #v[hl3 + (((65536 : ℕ) : ZMod p) - v0123),
                                            ((65535 : ℕ) : ZMod p),
                                            ((65535 : ℕ) : ZMod p),
                                            ((65535 : ℕ) : ZMod p)]).toNat
                = ((Word.toBitVec64 #v[hl3, 0, 0, 0]).toNat
                   + ((65536 - M) + 65535 * 2 ^ 16 + 65535 * 2 ^ 32 + 65535 * 2 ^ 48)) % 2 ^ 64 := by
    unfold Word.toBitVec64
    simp only [BitVec.toNat_ofNat, Word.toNat_def, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
      ZMod.val_zero]
    rw [h_add3_val, h_65535_val]; omega
  rw [h_bridge, h_srl, h_total_val]
  have h_B_lt : (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat < 2 ^ 64 :=
    (Word.toBitVec64 #v[b0, b1, b2, b3]).isLt
  have h_K_pos : 0 < (2 : ℕ) ^ (S + 48) := Nat.two_pow_pos (S + 48)
  have h_K_dvd : (2 : ℕ) ^ (S + 48) ∣ 2 ^ 64 := sra_pow_dvd_w 64 (S + 48) (by omega)
  have h_div_K : (2 : ℕ) ^ 64 / 2 ^ (S + 48) = 2 ^ (16 - S) := by
    rw [sra_pow_div_pow_w 64 (S + 48) (by omega)]; congr 1; omega
  have h_sra_id := sra_div_identity_64 _ _ h_B_lt h_K_pos h_K_dvd
  rw [h_div_K] at h_sra_id
  -- Fill identity: (65536-M) + 65535*2^16 + 65535*2^32 + 65535*2^48 = 2^64 - 2^(16-S)
  have h_fill_eq : (65536 - M) + 65535 * 2 ^ 16 + 65535 * 2 ^ 32 + 65535 * 2 ^ 48
                  = 2 ^ 64 - 2 ^ (16 - S) := by
    rw [h_M_eq]
    have h_pow_le : (2 : ℕ) ^ (16 - S) ≤ 65536 := by
      rw [show (65536 : ℕ) = 2 ^ 16 from by decide]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have e1 : (65535 : ℕ) * 2 ^ 16 = 2 ^ 32 - 2 ^ 16 := by decide
    have e2 : (65535 : ℕ) * 2 ^ 32 = 2 ^ 48 - 2 ^ 32 := by decide
    have e3 : (65535 : ℕ) * 2 ^ 48 = 2 ^ 64 - 2 ^ 48 := by decide
    omega
  have h_K_le_64 : (2 : ℕ) ^ (16 - S) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [h_fill_eq]
  have h_div_lt : (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat / 2 ^ (S + 48) < 2 ^ (16 - S) := by
    rw [Nat.div_lt_iff_lt_mul h_K_pos,
        show (2 : ℕ) ^ (16 - S) * 2 ^ (S + 48) = 2 ^ 64 from by rw [← Nat.pow_add]; congr 1; omega]
    exact h_B_lt
  have h_sum_lt : (Word.toBitVec64 #v[b0, b1, b2, b3]).toNat / 2 ^ (S + 48)
                  + (2 ^ 64 - 2 ^ (16 - S)) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h_sum_lt, ← Nat.add_sub_assoc h_K_le_64]
  exact h_sra_id

/-! ## SRLW / SRAW chain (low-32 word variants): a 32-bit `HWord` shift, sign-extended to 64. -/

-- This used to be the single declaration in the file that did not fit the default budget: measured
-- floor (250000, 320000] against a declared 1600000. The earlier note named the cause correctly --
-- the eleven `nlinarith` calls in the preamble -- but the fix was never applied: `Math/ShiftBounds`
-- already proves every one of those goals once over abstract `ℕ` radices (Clean fix pattern 9), and
-- this lemma was hand-rolling all of them inside a context carrying `ZMod p`, its instances and a
-- dozen `have`s, so each `nlinarith` re-searched that whole context. Replacing them with the
-- `ShiftBounds.{N_lt_p, N_pos, mul_v_val, mul_N_val, hi_lo_val, lo_hi_val, hi_lo_lt, lo_hi_lt,
-- lt_65536_of_lt_M}` one-liners drops the floor below 10000 -- >25x -- so the ceiling is gone.
-- (`sra_close_su16_3_case`, once mis-attributed as the binding site, was never the owner.)
private lemma srlw_within_byte_shift {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (M N : ℕ) (h_MN : M * N = 65536)
    {b0 b1 ll0 ll1 hl0 hl1 v0123 : ZMod p}
    (h_v_val : v0123.val = M)
    (lt_ll0 : ll0.val < N) (lt_ll1 : ll1.val < N)
    (lt_lh0 : hl0.val < M) (lt_lh1 : hl1.val < M)
    (h_b0 : b0 = hl0 * ((N : ℕ) : ZMod p) + ll0)
    (h_b1 : b1 = hl1 * ((N : ℕ) : ZMod p) + ll1) :
    (HWord.toBitVec32 #v[hl0 + ll1 * v0123, hl1]).toNat
    = (HWord.toBitVec32 #v[b0, b1]).toNat / N := by
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_N_lt_p : N < p := ShiftBounds.N_lt_p h_MN
  have h_N_val : ((N : ℕ) : ZMod p).val = N := ZMod.val_natCast_of_lt h_N_lt_p
  have h_NM : N * M = 65536 := by rw [Nat.mul_comm]; exact h_MN
  have h_N_pos : 0 < N := ShiftBounds.N_pos h_MN
  -- val_mul bridges
  have h_ll1_mul : (ll1 * v0123).val = ll1.val * M :=
    ShiftBounds.mul_v_val h_MN h_v_val lt_ll1
  have h_hl0_mul : (hl0 * ((N : ℕ) : ZMod p)).val = hl0.val * N :=
    ShiftBounds.mul_N_val h_MN lt_lh0
  have h_hl1_mul : (hl1 * ((N : ℕ) : ZMod p)).val = hl1.val * N :=
    ShiftBounds.mul_N_val h_MN lt_lh1
  -- b_j.val = hl_j.val * N + ll_j.val
  have h_b0_val : b0.val = hl0.val * N + ll0.val := by
    rw [h_b0]; exact ShiftBounds.hi_lo_val h_MN lt_lh0 lt_ll0
  have h_b1_val : b1.val = hl1.val * N + ll1.val := by
    rw [h_b1]; exact ShiftBounds.hi_lo_val h_MN lt_lh1 lt_ll1
  have h_compose0_val : (hl0 + ll1 * v0123).val = hl0.val + ll1.val * M :=
    ShiftBounds.lo_hi_val h_MN h_v_val lt_lh0 lt_ll1
  unfold HWord.toBitVec32
  simp only [BitVec.toNat_ofNat, HWord.toNat, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  rw [h_compose0_val, h_b0_val, h_b1_val]
  -- Per-byte bounds.
  have h_b0_lt : hl0.val * N + ll0.val < 65536 := ShiftBounds.hi_lo_lt h_MN lt_lh0 lt_ll0
  have h_b1_lt : hl1.val * N + ll1.val < 65536 := ShiftBounds.hi_lo_lt h_MN lt_lh1 lt_ll1
  have h_lhs0_lt : hl0.val + ll1.val * M < 65536 := ShiftBounds.lo_hi_lt h_MN lt_lh0 lt_ll1
  have h_lhs1_lt : hl1.val < 65536 := ShiftBounds.lt_65536_of_lt_M h_MN lt_lh1
  -- Both sides fit in 2^32.
  have h_B_lt : (hl0.val * N + ll0.val) + (hl1.val * N + ll1.val) * 2 ^ 16 < 2 ^ 32 := by
    omega
  have h_L_lt : (hl0.val + ll1.val * M) + hl1.val * 2 ^ 16 < 2 ^ 32 := by omega
  -- Key Nat identity: N * L + ll0 = B.
  have h_key : N * ((hl0.val + ll1.val * M) + hl1.val * 2 ^ 16) + ll0.val
            = (hl0.val * N + ll0.val) + (hl1.val * N + ll1.val) * 2 ^ 16 := by
    linear_combination ll1.val * h_MN
  rw [Nat.mod_eq_of_lt h_L_lt, Nat.mod_eq_of_lt h_B_lt, ← h_key]
  rw [Nat.add_comm (N * _) ll0.val, Nat.mul_comm N _,
      Nat.add_mul_div_right _ _ h_N_pos, Nat.div_eq_of_lt lt_ll0, Nat.zero_add]

/-- 32-bit HWord byte_shift=1 variant. Total shift = S+16, divisor = N * 2^16.
The output `[hl1, 0]` is `b / (N * 2^16) = hl1` when the b1 decomposition holds. -/
lemma srlw_within_byte_shift_1 {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (M N : ℕ) (h_MN : M * N = 65536) (h_M_pos : 0 < M)
    {b0 b1 ll0 ll1 hl0 hl1 : ZMod p}
    (lt_ll0 : ll0.val < N) (lt_ll1 : ll1.val < N)
    (lt_lh0 : hl0.val < M) (lt_lh1 : hl1.val < M)
    (h_b0 : b0 = hl0 * ((N : ℕ) : ZMod p) + ll0)
    (h_b1 : b1 = hl1 * ((N : ℕ) : ZMod p) + ll1) :
    (HWord.toBitVec32 #v[hl1, 0]).toNat
    = (HWord.toBitVec32 #v[b0, b1]).toNat / (N * 2 ^ 16) := by
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_N_lt_p : N < p := by nlinarith [h_MN]
  have h_N_val : ((N : ℕ) : ZMod p).val = N := ZMod.val_natCast_of_lt h_N_lt_p
  have h_NM : N * M = 65536 := by linarith [h_MN, Nat.mul_comm M N]
  have h_N_pos : 0 < N := by nlinarith [h_MN, h_M_pos]
  have h_hl0_mul : (hl0 * ((N : ℕ) : ZMod p)).val = hl0.val * N := by
    rw [ZMod.val_mul_of_lt, h_N_val]; rw [h_N_val]; nlinarith [lt_lh0, h_MN, h_NM]
  have h_hl1_mul : (hl1 * ((N : ℕ) : ZMod p)).val = hl1.val * N := by
    rw [ZMod.val_mul_of_lt, h_N_val]; rw [h_N_val]; nlinarith [lt_lh1, h_MN, h_NM]
  have h_b0_val : b0.val = hl0.val * N + ll0.val := by
    rw [h_b0, ZMod.val_add_of_lt]
    · rw [h_hl0_mul]
    · rw [h_hl0_mul]; nlinarith [lt_ll0, lt_lh0, h_MN, h_NM]
  have h_b1_val : b1.val = hl1.val * N + ll1.val := by
    rw [h_b1, ZMod.val_add_of_lt]
    · rw [h_hl1_mul]
    · rw [h_hl1_mul]; nlinarith [lt_ll1, lt_lh1, h_MN, h_NM]
  unfold HWord.toBitVec32
  simp only [BitVec.toNat_ofNat, HWord.toNat, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, ZMod.val_zero,
    zero_mul, add_zero]
  rw [h_b0_val, h_b1_val]
  have h_b0_lt : hl0.val * N + ll0.val < 65536 := hi_lo_lt h_MN lt_lh0 lt_ll0
  have h_b1_lt : hl1.val * N + ll1.val < 65536 := hi_lo_lt h_MN lt_lh1 lt_ll1
  have h_hl1_lt : hl1.val < 65536 := lt_65536_of_lt_M h_MN lt_lh1
  have h_B_lt : (hl0.val * N + ll0.val) + (hl1.val * N + ll1.val) * 2 ^ 16 < 2 ^ 32 := by
    omega
  have h_L_lt : hl1.val < 2 ^ 32 := by omega
  have h_rem_lt : (hl0.val * N + ll0.val) + 2 ^ 16 * ll1.val < N * 2 ^ 16 := by
    omega
  have h_NM16_pos : 0 < N * 2 ^ 16 := Nat.mul_pos h_N_pos (by omega)
  -- Key Nat identity: (N * 2^16) * hl1 + (b0 + 2^16 * ll1) = B.
  have h_key : (N * 2 ^ 16) * hl1.val + ((hl0.val * N + ll0.val) + 2 ^ 16 * ll1.val)
            = (hl0.val * N + ll0.val) + (hl1.val * N + ll1.val) * 2 ^ 16 := by
    ring
  rw [Nat.mod_eq_of_lt h_L_lt, Nat.mod_eq_of_lt h_B_lt, ← h_key]
  rw [Nat.add_comm ((N * 2 ^ 16) * _) _, Nat.mul_comm (N * 2 ^ 16) _,
      Nat.add_mul_div_right _ _ h_NM16_pos, Nat.div_eq_of_lt h_rem_lt, Nat.zero_add]

/-- Wrapper for `spec.srlw`/`spec.srliw`'s `cb4=0` byte-shift case
(byte_shift=0, S ≤ 15). The shift amount is the 5-bit sum `cb0+cb1*2+cb2*4+cb3*8+cb4*16`
(no cb5 because SRLW shift is 5-bit). Combines `splitLimb`, bound
normalization, and the 32-bit shift identity. -/
lemma srlw_close_su16_0_case {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (S : ℕ) (h_S_le : S ≤ 15) (M N : ℕ)
    (h_MN : M * N = 65536) (h_M_pos : 0 < M) (h_M_eq : M = 2 ^ (16 - S))
    (h_N_eq : N = 2 ^ S)
    {cb0 cb1 cb2 cb3 cb4 v0123 b0 b1 ll0 ll1 hl0 hl1 : ZMod p}
    (h_M_lt_p : M < p) (h_v0123_explicit : v0123 = ((M : ℕ) : ZMod p))
    (h_inner_eq : cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p) + cb3 * 8
                  = ((S : ℕ) : ZMod p))
    (h_total_eq : cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16
                  = ((S : ℕ) : ZMod p))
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
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_v_val : v0123.val = M := by
    rw [h_v0123_explicit]; exact ZMod.val_natCast_of_lt h_M_lt_p
  have h_inner_val := inner_val (by omega) h_inner_eq
  have h_inner_hi_val := inner_hi_val (by omega) h_inner_eq
  rw [h_inner_val] at lt_ll0 lt_ll1
  rw [h_inner_hi_val] at lt_lh0 lt_lh1
  have h_total_val : (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16).val = S := by
    rw [h_total_eq]; exact ZMod.val_natCast_of_lt (by omega)
  rw [h_total_val]
  have h_b0' := splitLimb h_MN h_M_pos h_v_val h_b0_dec
  have h_b1' := splitLimb h_MN h_M_pos h_v_val h_b1_dec
  rw [show (2 : ℕ) ^ S = N from h_N_eq.symm]
  have h_lt_ll0 : ll0.val < N := by rw [h_N_eq]; exact lt_ll0
  have h_lt_ll1 : ll1.val < N := by rw [h_N_eq]; exact lt_ll1
  have h_lt_lh0 : hl0.val < M := by rw [h_M_eq]; exact lt_lh0
  have h_lt_lh1 : hl1.val < M := by rw [h_M_eq]; exact lt_lh1
  exact srlw_within_byte_shift M N h_MN h_v_val
    h_lt_ll0 h_lt_ll1 h_lt_lh0 h_lt_lh1 h_b0' h_b1'

/-- Wrapper for `spec.srlw`/`spec.srliw`'s `cb4=1` byte-shift case
(byte_shift=1, S ∈ [16, 31]). The shift amount is `S + 16`; the 32-bit output is
`[hl1, 0]` because the high byte slides into bit position 0. -/
lemma srlw_close_su16_1_case {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (S : ℕ) (h_S_le : S ≤ 15) (M N : ℕ)
    (h_MN : M * N = 65536) (h_M_pos : 0 < M) (h_M_eq : M = 2 ^ (16 - S))
    (h_N_eq : N = 2 ^ S)
    {cb0 cb1 cb2 cb3 cb4 v0123 b0 b1 ll0 ll1 hl0 hl1 : ZMod p}
    (h_M_lt_p : M < p) (h_v0123_explicit : v0123 = ((M : ℕ) : ZMod p))
    (h_inner_eq : cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p) + cb3 * 8
                  = ((S : ℕ) : ZMod p))
    (h_total_eq : cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16
                  = (((S + 16) : ℕ) : ZMod p))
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
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_v_val : v0123.val = M := by
    rw [h_v0123_explicit]; exact ZMod.val_natCast_of_lt h_M_lt_p
  have h_inner_val := inner_val (by omega) h_inner_eq
  have h_inner_hi_val := inner_hi_val (by omega) h_inner_eq
  rw [h_inner_val] at lt_ll0 lt_ll1
  rw [h_inner_hi_val] at lt_lh0 lt_lh1
  have h_total_val : (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16).val
                      = S + 16 := by
    rw [h_total_eq]; exact ZMod.val_natCast_of_lt (by omega)
  rw [h_total_val]
  have h_b0' := splitLimb h_MN h_M_pos h_v_val h_b0_dec
  have h_b1' := splitLimb h_MN h_M_pos h_v_val h_b1_dec
  rw [show (2 : ℕ) ^ (S + 16) = N * 2 ^ 16 from by rw [pow_add, h_N_eq]]
  have h_lt_ll0 : ll0.val < N := by rw [h_N_eq]; exact lt_ll0
  have h_lt_ll1 : ll1.val < N := by rw [h_N_eq]; exact lt_ll1
  have h_lt_lh0 : hl0.val < M := by rw [h_M_eq]; exact lt_lh0
  have h_lt_lh1 : hl1.val < M := by rw [h_M_eq]; exact lt_lh1
  exact srlw_within_byte_shift_1 M N h_MN h_M_pos
    h_lt_ll0 h_lt_ll1 h_lt_lh0 h_lt_lh1 h_b0' h_b1'

/-- SRAW byte_shift=0 (su160=1) close wrapper for the msb_b=1 arm. 32-bit version
of `sra_close_su16_0_case`. The chip's a1 = hl1 + (65536 - v0123) (sign-extension
correction), and the conclusion uses the signed-complement form from
`BitVec.toNat_sshiftRight_of_msb_true` at width 32. -/
lemma sraw_close_su16_0_case_msb1 {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (S : ℕ) (h_S_le : S ≤ 15) (M N : ℕ)
    (h_MN : M * N = 65536) (h_M_pos : 0 < M) (h_M_eq : M = 2 ^ (16 - S))
    (h_N_eq : N = 2 ^ S)
    {cb0 cb1 cb2 cb3 cb4 v0123 b0 b1 ll0 ll1 hl0 hl1 : ZMod p}
    (h_M_lt_p : M < p) (h_v0123_explicit : v0123 = ((M : ℕ) : ZMod p))
    (h_inner_eq : cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p) + cb3 * 8
                  = ((S : ℕ) : ZMod p))
    (h_total_eq : cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16
                  = ((S : ℕ) : ZMod p))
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
    (HWord.toBitVec32 #v[hl0 + ll1 * v0123,
                                hl1 + (((65536 : ℕ) : ZMod p) - v0123)]).toNat
    = 2 ^ 32 - 1 - (2 ^ 32 - 1 - (HWord.toBitVec32 #v[b0, b1]).toNat)
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16).val := by
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_srlw := srlw_close_su16_0_case S h_S_le M N h_MN h_M_pos h_M_eq h_N_eq
    h_M_lt_p h_v0123_explicit h_inner_eq h_total_eq
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 h_b0_dec h_b1_dec
  have h_add1_val :=
    sign_fill_limb_val S h_S_le M h_M_eq h_v0123_explicit h_inner_eq lt_lh1
  have h_total_val : (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16).val = S := by
    rw [h_total_eq]; exact ZMod.val_natCast_of_lt (by omega)
  -- Limb-1 bridge: SRAW.toNat ≡ SRLW.toNat + (65536 - M) * 2^16 (mod 2^32).
  have h_bridge : (HWord.toBitVec32 #v[hl0 + ll1 * v0123,
                                              hl1 + (((65536 : ℕ) : ZMod p) - v0123)]).toNat
                = ((HWord.toBitVec32 #v[hl0 + ll1 * v0123, hl1]).toNat
                   + (65536 - M) * 2 ^ 16) % 2 ^ 32 := by
    unfold HWord.toBitVec32
    simp only [BitVec.toNat_ofNat, HWord.toNat, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [h_add1_val]; omega
  rw [h_bridge, h_srlw, h_total_val]
  have h_B_lt : (HWord.toBitVec32 #v[b0, b1]).toNat < 2 ^ 32 :=
    (HWord.toBitVec32 #v[b0, b1]).isLt
  have h_2S_pos : 0 < (2 : ℕ) ^ S := Nat.two_pow_pos S
  have h_2S_dvd : (2 : ℕ) ^ S ∣ 2 ^ 32 := sra_pow_dvd_w 32 S (by omega)
  have h_div_2W : (2 : ℕ) ^ 32 / 2 ^ S = 2 ^ (32 - S) := sra_pow_div_pow_w 32 S (by omega)
  have h_sra_id := sra_div_identity_32 _ _ h_B_lt h_2S_pos h_2S_dvd
  rw [h_div_2W] at h_sra_id
  -- Fill: (65536 - M) * 2^16 = 2^32 - 2^(32 - S)
  have h_M_2_16 : M * 2 ^ 16 = 2 ^ (32 - S) := by
    rw [h_M_eq, ← Nat.pow_add]; congr 1; omega
  have h_65536_2_16 : (65536 : ℕ) * 2 ^ 16 = 2 ^ 32 := by decide
  have h_fill_eq : (65536 - M) * 2 ^ 16 = 2 ^ 32 - 2 ^ (32 - S) := by
    rw [Nat.sub_mul, h_M_2_16, h_65536_2_16]
  have h_2S_le_32 : (2 : ℕ) ^ (32 - S) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [h_fill_eq]
  have h_div_lt : (HWord.toBitVec32 #v[b0, b1]).toNat / 2 ^ S < 2 ^ (32 - S) := by
    rw [Nat.div_lt_iff_lt_mul h_2S_pos,
        show (2 : ℕ) ^ (32 - S) * 2 ^ S = 2 ^ 32 from by rw [← Nat.pow_add]; congr 1; omega]
    exact h_B_lt
  have h_sum_lt : (HWord.toBitVec32 #v[b0, b1]).toNat / 2 ^ S
                  + (2 ^ 32 - 2 ^ (32 - S)) < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h_sum_lt, ← Nat.add_sub_assoc h_2S_le_32]
  exact h_sra_id

/-- SRAW byte_shift=1 (su161=1) close wrapper for the msb_b=1 arm. -/
lemma sraw_close_su16_1_case_msb1 {p : ℕ} [Fact (Nat.Prime p)] [Fact (2 ^ 17 < p)]
    (S : ℕ) (h_S_le : S ≤ 15) (M N : ℕ)
    (h_MN : M * N = 65536) (h_M_pos : 0 < M) (h_M_eq : M = 2 ^ (16 - S))
    (h_N_eq : N = 2 ^ S)
    {cb0 cb1 cb2 cb3 cb4 v0123 b0 b1 ll0 ll1 hl0 hl1 : ZMod p}
    (h_M_lt_p : M < p) (h_v0123_explicit : v0123 = ((M : ℕ) : ZMod p))
    (h_inner_eq : cb0 + cb1 * ((2 : ℕ) : ZMod p) + cb2 * ((4 : ℕ) : ZMod p) + cb3 * 8
                  = ((S : ℕ) : ZMod p))
    (h_total_eq : cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16
                  = (((S + 16) : ℕ) : ZMod p))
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
    (HWord.toBitVec32 #v[hl1 + (((65536 : ℕ) : ZMod p) - v0123),
                                ((65535 : ℕ) : ZMod p)]).toNat
    = 2 ^ 32 - 1 - (2 ^ 32 - 1 - (HWord.toBitVec32 #v[b0, b1]).toNat)
        / 2 ^ (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16).val := by
  have hp : 2 ^ 17 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have h_srlw := srlw_close_su16_1_case S h_S_le M N h_MN h_M_pos h_M_eq h_N_eq
    h_M_lt_p h_v0123_explicit h_inner_eq h_total_eq
    lt_ll0 lt_lh0 lt_ll1 lt_lh1 h_b0_dec h_b1_dec
  have h_65535_val : ((65535 : ℕ) : ZMod p).val = 65535 := ZMod.val_natCast_of_lt (by omega)
  have h_add1_val :=
    sign_fill_limb_val S h_S_le M h_M_eq h_v0123_explicit h_inner_eq lt_lh1
  have h_total_val : (cb0 + cb1 * (2 : ZMod p) + cb2 * 4 + cb3 * 8 + cb4 * 16).val = S + 16 := by
    rw [h_total_eq]; exact ZMod.val_natCast_of_lt (by omega)
  -- SRLW output: #v[hl1, 0]. SRAW output: #v[hl1 + (65536-v0123), 65535].
  -- Fill = (65536 - M) + 65535 * 2^16 = 2^32 - 2^(16 - S).
  have h_bridge : (HWord.toBitVec32 #v[hl1 + (((65536 : ℕ) : ZMod p) - v0123),
                                              ((65535 : ℕ) : ZMod p)]).toNat
                = ((HWord.toBitVec32 #v[hl1, 0]).toNat
                   + ((65536 - M) + 65535 * 2 ^ 16)) % 2 ^ 32 := by
    unfold HWord.toBitVec32
    simp only [BitVec.toNat_ofNat, HWord.toNat, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
      ZMod.val_zero]
    rw [h_add1_val, h_65535_val]; omega
  rw [h_bridge, h_srlw, h_total_val]
  have h_B_lt : (HWord.toBitVec32 #v[b0, b1]).toNat < 2 ^ 32 :=
    (HWord.toBitVec32 #v[b0, b1]).isLt
  have h_K_pos : 0 < (2 : ℕ) ^ (S + 16) := Nat.two_pow_pos (S + 16)
  have h_K_dvd : (2 : ℕ) ^ (S + 16) ∣ 2 ^ 32 := sra_pow_dvd_w 32 (S + 16) (by omega)
  have h_div_K : (2 : ℕ) ^ 32 / 2 ^ (S + 16) = 2 ^ (16 - S) := by
    rw [sra_pow_div_pow_w 32 (S + 16) (by omega)]; congr 1; omega
  have h_sra_id := sra_div_identity_32 _ _ h_B_lt h_K_pos h_K_dvd
  rw [h_div_K] at h_sra_id
  -- Fill identity: (65536 - M) + 65535 * 2^16 = 2^32 - 2^(16 - S)
  have h_fill_eq : (65536 - M) + 65535 * 2 ^ 16 = 2 ^ 32 - 2 ^ (16 - S) := by
    rw [h_M_eq]
    have h_pow_le : (2 : ℕ) ^ (16 - S) ≤ 65536 := by
      rw [show (65536 : ℕ) = 2 ^ 16 from by decide]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have e1 : (65535 : ℕ) * 2 ^ 16 = 2 ^ 32 - 2 ^ 16 := by decide
    omega
  have h_K_le_32 : (2 : ℕ) ^ (16 - S) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [h_fill_eq]
  have h_div_lt : (HWord.toBitVec32 #v[b0, b1]).toNat / 2 ^ (S + 16) < 2 ^ (16 - S) := by
    rw [Nat.div_lt_iff_lt_mul h_K_pos,
        show (2 : ℕ) ^ (16 - S) * 2 ^ (S + 16) = 2 ^ 32 from by rw [← Nat.pow_add]; congr 1; omega]
    exact h_B_lt
  have h_sum_lt : (HWord.toBitVec32 #v[b0, b1]).toNat / 2 ^ (S + 16)
                  + (2 ^ 32 - 2 ^ (16 - S)) < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h_sum_lt, ← Nat.add_sub_assoc h_K_le_32]
  exact h_sra_id

end SP1Clean.ShiftRightMath
