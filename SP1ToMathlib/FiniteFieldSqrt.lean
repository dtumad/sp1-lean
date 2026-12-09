module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! # Executable square roots in odd finite fields

Mathlib characterizes squares by the cardinality of the field. A known two-adic root of
unity also gives an executable Tonelli–Shanks search using field operations alone.
The loop halves the exponent of the remaining correction at each step.
-/

@[expose] public section

namespace FiniteField.TonelliShanks

variable {F : Type*} [Field F] [DecidableEq F]

/-- Remove the remaining two-power part of the square-root correction. -/
def correct : ℕ → F → F → F → F
  | 0, _, _, r => r
  | k + 1, c, t, r =>
    let c' := c ^ 2
    if t ^ (2 ^ k) = 1 then correct k c' t r else correct k c' (t * c') (r * c)

private theorem correct_sq (a : F) (k : ℕ) (c t r : F)
    (hc : c ^ (2 ^ k) = -1) (ht : t ^ (2 ^ k) = 1) (hr : r ^ 2 = a * t) :
    (correct k c t r) ^ 2 = a := by
  induction k generalizing c t r with
  | zero =>
    simp only [pow_zero,pow_one] at ht
    simpa [correct,ht] using hr
  | succ k ih =>
    have hc' : (c ^ 2) ^ (2 ^ k) = -1 := by rwa [← pow_mul, ← pow_succ']
    simp only [correct]
    split_ifs with h
    · exact ih _ _ _ hc' h hr
    · have ht' : (t ^ (2 ^ k)) ^ 2 = 1 := by rwa [← pow_mul, ← pow_succ]
      have hn := (sq_eq_one_iff.mp ht').resolve_left h
      apply ih _ _ _ hc'
      · rw [mul_pow,hn,hc',neg_one_mul,neg_neg]
      · rw [mul_pow,hr]
        ring

/-- Extract a square root using the factorization `#F - 1 = (2m+1) · 2^(k+1)`
and a supplied primitive two-power root `c`. The final square check always enforces soundness. -/
def sqrt? (m k : ℕ) (c a : F) : Option F :=
  if a = 0 then some 0 else
    let b := a ^ m
    let r := a * b
    let y := correct k c (r * b) r
    if y ^ 2 = a then some y else none

theorem sq_of_sqrt? {m k : ℕ} {c a y : F} (found : sqrt? m k c a = some y) : y ^ 2 = a := by
  unfold sqrt? at found
  split at found
  · obtain rfl := Option.some.inj found
    simp_all
  · dsimp only at found
    split at found <;> simp_all

/-- With the stated factorization and root, the algorithm succeeds on every square. -/
theorem isSome_sqrt?_iff [Fintype F] (m k : ℕ) (c a : F)
    (order : 2 * (2*m+1) * 2^k = Fintype.card F - 1) (root : c ^ (2 ^ k) = -1) :
    (sqrt? m k c a).isSome = true ↔ IsSquare a := by
  constructor
  · intro ok
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨y, by simpa only [pow_two] using (sq_of_sqrt? hy).symm⟩
  · rintro ⟨s, rfl⟩
    by_cases zero : s = 0
    · simp [sqrt?,zero]
    let a := s * s
    let b := a ^ m
    let r := a * b
    have ht : (r*b) ^ (2 ^ k) = 1 := by
      have h : r*b = (s ^ 2) ^ (2*m+1) := by
        dsimp [r,b,a]
        rw [pow_succ, mul_comm 2 m, pow_mul, pow_two s, pow_two]
        ring
      rw [h,← pow_mul,← pow_mul,← Nat.mul_assoc,order]
      exact FiniteField.pow_card_sub_one_eq_one s zero
    have hr : r ^ 2 = a * (r*b) := by dsimp [r]; ring
    have done := correct_sq a k c (r*b) r root ht hr
    simpa [sqrt?, mul_ne_zero zero zero, a, b, r] using
      (show (if (correct k c (r*b) r)^2 = a then some (correct k c (r*b) r) else none).isSome = true by simp [done])

end FiniteField.TonelliShanks
