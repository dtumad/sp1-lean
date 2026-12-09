module

public import SP1Clean.Math.SepticField
public import SP1ToMathlib.FiniteFieldSqrt
import Mathlib.Tactic.ReduceModChar

/-! # Canonical receive roots for the released global curve

SP1 uses the highest coefficient of a square root to choose its sign. Some nonzero
coefficients around the midpoint are exceptional too. This selection depends only on the
square, so the executable root finder can differ from the released Rust algorithm.
-/

@[expose] public section

namespace SP1Clean.Septic

open CompPoly.Extension

/-- SP1's positive range for the highest coefficient of a receive point. -/
def Receive (y : K) : Prop :=
  let top := (Ext.coeff y ⟨6,by decide⟩).val
  1 ≤ top ∧ top ≤ 63 * 2^24

instance (y : K) : Decidable (Receive y) := inferInstanceAs (Decidable (_ ∧ _))

theorem not_receive_neg {y : K} (hy : Receive y) : ¬ Receive (-y) := by
  unfold Receive at *
  simp only [Ext.coeff_neg, ZMod.neg_val]
  have pos := hy.1
  have limit := hy.2
  change _ ≤ 1056964608 at limit
  intro ⟨a,b⟩
  split at b
  · rename_i zero
    simp [zero] at pos
  · change SP1Prime - _ ≤ 1056964608 at b
    unfold SP1Prime at b
    omega

/-- The cofactor of 2²⁴ in the multiplicative group order is `2 * rootExponent + 1`. -/
def rootExponent : Nat := ((SP1Prime^7 - 1) / 2^24 - 1) / 2

/-- The base field's primitive 2²⁴-th root of unity embedded into the odd-degree extension. -/
def twoPowerRoot : K := algebraMap KoalaBear.Field K 1791270792

private theorem root_order : twoPowerRoot ^ (2^23) = -1 := by
  have base : (1791270792 : ZMod SP1Prime) ^ (2^23) = -1 := by
    reduce_mod_char
  rw [twoPowerRoot, ← map_pow, base, map_neg, map_one]

private theorem group_order : 2 * (2 * rootExponent + 1) * 2^23 = Fintype.card K - 1 := by
  have numeric : 2 * (2 * rootExponent + 1) * 2^23 = params.q ^ params.d - 1 := by decide
  exact numeric.trans (congrArg (fun n : Nat => n - 1) (Ext.card_ext (P := params)).symm)

/-- Select the unique receive-oriented root, if either sign lies in the released interval. -/
def receiveRoot? (a : K) : Option K := do
  let y ← FiniteField.TonelliShanks.sqrt? rootExponent 23 twoPowerRoot a
  if Receive y then some y else if Receive (-y) then some (-y) else none

theorem receiveRoot?_eq_some_iff (a y : K) : receiveRoot? a = some y ↔ y ^ 2 = a ∧ Receive y := by
  constructor
  · intro found
    obtain ⟨z,hz,orient⟩ := Option.bind_eq_some_iff.mp found
    have sq := FiniteField.TonelliShanks.sq_of_sqrt? hz
    split at orient
    · cases Option.some.inj orient
      exact ⟨sq,by assumption⟩
    · split at orient
      · cases Option.some.inj orient
        exact ⟨by simpa using sq,by assumption⟩
      · contradiction
  · rintro ⟨sq,sign⟩
    have has := (FiniteField.TonelliShanks.isSome_sqrt?_iff rootExponent 23 twoPowerRoot a group_order root_order).mpr
      ⟨y,by simpa [pow_two] using sq.symm⟩
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp has
    have same := (sq_eq_sq_iff_eq_or_eq_neg.mp ((FiniteField.TonelliShanks.sq_of_sqrt? hz).trans sq.symm))
    rcases same with rfl | rfl <;> simp [receiveRoot?,hz,sign,not_receive_neg sign]

end SP1Clean.Septic
