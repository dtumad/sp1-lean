/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Math.SP1Field
public import Mathlib.Basic.ENNReal.Inv

/-! # Public error budgets for the two byte-ledger checks

The reference check scans all channels. The combined check scans the non-byte
channels and runs an interactive check on the byte ledger. The bounds below use
a public upper bound on each scan degree and the entire padded byte capacity.
They account for the algebraic errors. A commitment's binding term is separate.

The integer comparisons avoid rounding the error or the field size. They also show
where the displayed upper bounds cease to imply a target when a round is removed.
-/

public section

namespace SP1Clean.Export.BootTables.Errors

open scoped ENNReal

/-- Reduce a dyadic error target to a natural-number comparison after clearing
a positive denominator. -/
theorem dyadic_iff {e : ℝ≥0∞} {den num : ℕ} (bits : ℕ) (hd : den ≠ 0)
    (clear : e * den = num) :
    e ≤ 1 / 2 ^ bits ↔ num * 2 ^ bits ≤ den := by
  have hd' : (den : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
  have htwo : (2 : ℝ≥0∞) ^ bits ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [ENNReal.le_div_iff_mul_le (Or.inl htwo) (Or.inr ENNReal.one_ne_top),
    ← ENNReal.mul_le_mul_iff_left hd' (ENNReal.natCast_ne_top den),
    mul_right_comm, clear, one_mul]
  norm_cast

/-- An exact test for a repeated ratio bound. -/
theorem ratio_iff {p : ℕ} (hp : p ≠ 0) (a rounds bits : ℕ) :
    ((a : ℝ≥0∞) / p) ^ rounds ≤ 1 / 2 ^ bits ↔ a ^ rounds * 2 ^ bits ≤ p ^ rounds := by
  refine dyadic_iff bits (pow_ne_zero _ hp) ?_
  rw [Nat.cast_pow, Nat.cast_pow, ← mul_pow, ENNReal.div_mul_cancel
    (by exact_mod_cast hp) (ENNReal.natCast_ne_top p)]

/-- A common denominator for two independently repeated checks over the same field.
The two error bounds can be added without assuming the failure events independent. -/
theorem sum_ratio_iff {p : ℕ} (hp : p ≠ 0) (a b r t bits : ℕ) :
    ((a : ℝ≥0∞) / p) ^ r + ((b : ℝ≥0∞) / p) ^ t ≤ 1 / 2 ^ bits ↔
      (a ^ r * p ^ t + b ^ t * p ^ r) * 2 ^ bits ≤ p ^ (r + t) := by
  have scale (x i j : ℕ) :
      ((x : ℝ≥0∞) / p) ^ i * (p : ℝ≥0∞) ^ (i + j) =
        ((x ^ i * p ^ j : ℕ) : ℝ≥0∞) := by
    rw [pow_add, ← mul_assoc, ← mul_pow, ENNReal.div_mul_cancel
      (by exact_mod_cast hp) (ENNReal.natCast_ne_top p), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  refine dyadic_iff bits (pow_ne_zero _ hp) ?_
  rw [Nat.cast_pow, add_mul, scale, Nat.add_comm r t, scale, Nat.cast_add]

private theorem card : Fintype.card SP1Field = SP1Prime := ZMod.card _

/-- At degrees up to 25,003, eight scan rounds give an error bound of `2⁻¹³¹`. -/
theorem reference_bits {B bits : ℕ} (degree : B ≤ 25_003) (target : bits ≤ 131) :
    ((B : ℝ≥0∞) / Fintype.card SP1Field) ^ 8 ≤ 1 / 2 ^ bits := by
  rw [card, ratio_iff (NeZero.ne SP1Prime)]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left degree 8)
    (Nat.pow_le_pow_right (by decide : 0 < 2) target)).trans (by decide)

/-- Seven scan rounds and nine interactive trials suffice with a public cap of
32,768 slots in the byte ledger. -/
theorem combined_bits {B k bits : ℕ} (degree : B ≤ 5_055) (room : k ≤ 2 ^ 15)
    (target : bits ≤ 130) :
    ((B : ℝ≥0∞) / Fintype.card SP1Field) ^ 7 +
      (((2 * k + 6 * 15 : ℕ) : ℝ≥0∞) / Fintype.card SP1Field) ^ 9 ≤ 1 / 2 ^ bits := by
  rw [card, sum_ratio_iff (NeZero.ne SP1Prime)]
  have size : 2 * k + 6 * 15 ≤ 2 * 2 ^ 15 + 6 * 15 :=
    Nat.add_le_add (Nat.mul_le_mul_left _ room) le_rfl
  exact (Nat.mul_le_mul
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left degree 7))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size 9)))
    (Nat.pow_le_pow_right (by decide : 0 < 2) target)).trans (by decide)

theorem reference {B : ℕ} (degree : B ≤ 25_003) :
    ((B : ℝ≥0∞) / Fintype.card SP1Field) ^ 8 ≤ 1 / 2 ^ 128 :=
  reference_bits degree (by decide)

theorem combined {B k : ℕ} (degree : B ≤ 5_055) (room : k ≤ 2 ^ 15) :
    ((B : ℝ≥0∞) / Fintype.card SP1Field) ^ 7 +
      (((2 * k + 6 * 15 : ℕ) : ℝ≥0∞) / Fintype.card SP1Field) ^ 9 ≤ 1 / 2 ^ 128 :=
  combined_bits degree room (by decide)

private theorem finite_target : (1 : ℝ≥0∞) / 2 ^ 128 ≠ ∞ :=
  ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero _ (by norm_num))

/-- The same bound in the real-valued inequality that also charges commitment binding. -/
theorem reference_real {B : ℕ} (degree : B ≤ 25_003) :
    (((B : ℝ≥0∞) / Fintype.card SP1Field) ^ 8).toReal ≤ 1 / 2 ^ 128 := by
  simpa using ENNReal.toReal_mono finite_target (reference degree)

/-- Only the two algebraic terms are combined here. The binding term is unchanged. -/
theorem combined_real {B k : ℕ} (degree : B ≤ 5_055) (room : k ≤ 2 ^ 15) :
    (((B : ℝ≥0∞) / Fintype.card SP1Field) ^ 7).toReal +
      ((((2 * k + 6 * 15 : ℕ) : ℝ≥0∞) / Fintype.card SP1Field) ^ 9).toReal ≤
        1 / 2 ^ 128 := by
  have h := combined degree room
  have fin := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top finite_target h)
  rw [← ENNReal.toReal_add fin.1 fin.2]
  simpa using ENNReal.toReal_mono finite_target h

/-! ## Sharpness of the numerical estimates at the public caps -/

/-- The reference expression misses 132 bits at eight rounds and 128 bits at seven. -/
theorem reference_sharp :
    (1 : ℝ≥0∞) / 2 ^ 132 < (((25_003 : ℕ) : ℝ≥0∞) / Fintype.card SP1Field) ^ 8 ∧
    (1 : ℝ≥0∞) / 2 ^ 128 < (((25_003 : ℕ) : ℝ≥0∞) / Fintype.card SP1Field) ^ 7 := by
  rw [card]
  constructor <;> rw [← not_le, ratio_iff (NeZero.ne SP1Prime)] <;> decide

/-- At the combined caps the sum exceeds `2⁻¹³¹`. Deleting either one scan round or
one interactive trial raises the respective term alone above `2⁻¹²⁸`. -/
theorem combined_sharp :
    (1 : ℝ≥0∞) / 2 ^ 131 <
      (((5_055 : ℕ) : ℝ≥0∞) / Fintype.card SP1Field) ^ 7 +
        (((2 * 2 ^ 15 + 6 * 15 : ℕ) : ℝ≥0∞) / Fintype.card SP1Field) ^ 9 ∧
    (1 : ℝ≥0∞) / 2 ^ 128 < (((5_055 : ℕ) : ℝ≥0∞) / Fintype.card SP1Field) ^ 6 ∧
    (1 : ℝ≥0∞) / 2 ^ 128 <
      (((2 * 2 ^ 15 + 6 * 15 : ℕ) : ℝ≥0∞) / Fintype.card SP1Field) ^ 8 := by
  rw [card]
  refine ⟨?_, ?_, ?_⟩
  · rw [← not_le, sum_ratio_iff (NeZero.ne SP1Prime)]
    decide
  all_goals
    rw [← not_le, ratio_iff (NeZero.ne SP1Prime)]
    decide

end SP1Clean.Export.BootTables.Errors
