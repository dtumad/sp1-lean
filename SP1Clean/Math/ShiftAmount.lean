/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Math.Word
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Shift counts and limb factors

Both shift chips decompose a source word into a six-bit count and a
quotient. The low four bits determine complementary powers of two for
splitting a limb, and the high bits select the output window.
-/

public section

namespace SP1Clean.ShiftBounds

/-- Appending a single high bit doubles the available range.
Reducing modulo the original radix recovers the low part. -/
lemma appendBit {p radix : ℕ} {low bit : ZMod p}
    (small : low.val < radix) (binary : bit = 0 ∨ bit = 1) (room : 2 * radix ≤ p) :
    (low + bit * radix).val < 2 * radix ∧ (low + bit * radix).val % radix = low.val := by
  rcases binary with rfl | rfl
  · rw [zero_mul, add_zero, Nat.mod_eq_of_lt small]
    exact ⟨by omega, rfl⟩
  · have fits : (radix : ZMod p).val = radix := ZMod.val_natCast_of_lt (by omega)
    rw [one_mul, ZMod.val_add_of_lt (by rw [fits]; omega), fits,
      Nat.add_mod_right, Nat.mod_eq_of_lt small]
    exact ⟨by omega, rfl⟩

variable {p : ℕ} [Fact p.Prime]

/-- Cancel the limb factor in the field. Only the factor and its exact
complement need a natural-number interpretation. -/
lemma cancel_mul_65536 {a b c x : ZMod p}
    (divides : x.val ∣ 65536) (positive : 0 < x.val)
    (eq : a * x = b * 65536 + c * x) : a = b * (((65536 / x.val : ℕ) : ZMod p)) + c := by
  have nonzero : x ≠ 0 := fun zero => by simp [zero] at positive
  have product : ((65536 / x.val : ℕ) : ZMod p) * x = 65536 := by
    have cast := congrArg (Nat.cast : ℕ → ZMod p) (Nat.div_mul_cancel divides)
    simpa using cast
  apply mul_right_cancel₀ nonzero
  rw [eq, add_mul, mul_assoc, product]

/-- Cancel the limb factor and recover the quotient and remainder
decomposition at the complementary radix. -/
lemma splitLimb {M N : ℕ} (h_MN : M * N = 65536) (h_M_pos : 0 < M)
    {b hl ll v : ZMod p} (h_v_val : v.val = M)
    (h_dec : b * v = hl * ((65536 : ℕ) : ZMod p) + ll * v) :
    b = hl * ((N : ℕ) : ZMod p) + ll := by
  have hdvd : v.val ∣ 65536 := by rw [h_v_val]; exact ⟨N, h_MN.symm⟩
  have hpos : 0 < v.val := by rw [h_v_val]; exact h_M_pos
  have h := cancel_mul_65536 hdvd hpos h_dec
  rwa [h_v_val, show (65536 : ℕ) / M = N from by
    rw [← h_MN]; exact Nat.mul_div_cancel_left N h_M_pos] at h

/-- A binary selector contributes either its own power of two or one.
Complementing the selector exchanges the two contributions. -/
private lemma powerFactor {bit : ZMod p} (binary : bit = 0 ∨ bit = 1) (k : ℕ) :
    bit.val ≤ 1 ∧
    bit * (2 ^ k - 1) + 1 = (2 : ZMod p) ^ (bit.val * k) ∧
    (1 + -bit) * (2 ^ k - 1) + 1 = (2 : ZMod p) ^ (k - bit.val * k) := by
  rcases binary with rfl | rfl <;> simp [ZMod.val_one]

/-- The same four selector bits encode the distance within a limb, the
left-shift factor and the complementary right-shift factor. The extra
factor two on the right changes the complement from 15 to 16. -/
lemma withinLimbPowers {a b c d : ZMod p}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    ∃ s : ℕ, s ≤ 15 ∧
      a + b * ((2 : ℕ) : ZMod p) + c * ((4 : ℕ) : ZMod p) + d * 8 = (s : ZMod p) ∧
      (a + 1) * (b * 3 + 1) * (c * 15 + 1) * (d * 255 + 1) = ((2 ^ s : ℕ) : ZMod p) ∧
      ((1 + -a + 1) * 2 * ((1 + -b) * 3 + 1)) * ((1 + -c) * 15 + 1) *
        ((1 + -d) * 255 + 1) = ((2 ^ (16 - s) : ℕ) : ZMod p) := by
  obtain ⟨a₁, la, ra⟩ := powerFactor ha 1
  obtain ⟨b₁, lb, rb⟩ := powerFactor hb 2
  obtain ⟨c₁, lc, rc⟩ := powerFactor hc 4
  obtain ⟨d₁, ld, rd⟩ := powerFactor hd 8
  norm_num at la lb lc ld ra rb rc rd
  let s := a.val + b.val * 2 + c.val * 4 + d.val * 8
  refine ⟨s, by unfold s; omega, ?_, ?_, ?_⟩
  · simp [s]
  · rw [la, lb, lc, ld, ← pow_add, ← pow_add, ← pow_add, Nat.cast_pow, Nat.cast_ofNat]
  · have complement : (1 - a.val) + 1 + (2 - b.val * 2) +
        (4 - c.val * 4) + (8 - d.val * 8) = 16 - s := by unfold s; omega
    rw [ra, rb, rc, rd, ← complement, Nat.cast_pow, Nat.cast_ofNat]
    simp only [pow_add, pow_one]

variable [Fact (2 ^ 17 < p)]

/-- A canonical count and the bounded quotient uniquely determine the
source modulo 64. Their weighted sum fits even without a source bound. -/
lemma is_mod_64 {c0 m : ZMod p} (small : m.val < 64)
    (bounded : ((c0 - m) * (64 : ZMod p)⁻¹).val < 1024) : c0.val % 64 = m.val := by
  have hp : 2 ^ 17 < p := Fact.out
  have nz : (64 : ZMod p) ≠ 0 := by
    intro zero
    have h : (64 : ZMod p).val = 64 := val_64_zmod_p
    simp [zero] at h
  let k := (c0 - m) * (64 : ZMod p)⁻¹
  have bound : k.val < 1024 := bounded
  have eq : c0 = ((m.val + k.val * 64 : ℕ) : ZMod p) := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, k]
    field_simp
    ring
  rw [eq, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- Canonical distances within a limb and their complements do not wrap. -/
lemma inner_val {s : ℕ} (small : s ≤ 16) {x : ZMod p} (eq : x = (s : ZMod p)) : x.val = s := by
  have hp : 2 ^ 17 < p := Fact.out
  rw [eq, ZMod.val_natCast_of_lt (by omega)]

lemma inner_hi_val {s : ℕ} (small : s ≤ 16) {x : ZMod p} (eq : x = (s : ZMod p)) :
    (16 - x).val = 16 - s := by
  apply inner_val (by omega)
  rw [eq, Nat.cast_sub small, Nat.cast_ofNat]

/-- The low four bits of a shift count stay inside one limb. -/
lemma lowCount_lt {a b c d : ZMod p}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    (a + b * 2 + c * 4 + d * 8).val < 16 := by
  obtain ⟨s, bound, bits, -⟩ := withinLimbPowers ha hb hc hd
  push_cast at bits
  rw [inner_val (by omega : s ≤ 16) bits]
  omega

/-- Extend the within-limb displacement by the two window bits. One range
check on the quotient recovers both the RV64 count and its word projection. -/
lemma countModuli {x low b4 b5 : ZMod p}
    (small : low.val < 16) (bit4 : b4 = 0 ∨ b4 = 1) (bit5 : b5 = 0 ∨ b5 = 1)
    (bounded : ((x - (low + b4 * 16 + b5 * 32)) * (64 : ZMod p)⁻¹).val < 1024) :
    x.val % 64 = (low + b4 * 16 + b5 * 32).val ∧ x.val % 32 = (low + b4 * 16).val := by
  have hp : 2 ^ 17 < p := Fact.out
  have five := (appendBit small bit4 (by omega)).1
  push_cast at five
  obtain ⟨six, lower⟩ := appendBit (radix := 32) five bit5 (by omega)
  push_cast at six lower
  have full := is_mod_64 six bounded
  exact ⟨full, by omega⟩

end SP1Clean.ShiftBounds
