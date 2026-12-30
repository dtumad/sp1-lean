/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Path.Charge
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.InformationTheory.Coding.Kraft

/-!
# Kraft's inequality for deterministic runs

At each request `a`, a block of `c a` symbols distinguishes the replies on a family of inputs.
The request may depend on earlier replies. Each run concatenates its blocks in order, paying
for repeated requests each time. A reply fixed across the family can use an empty block.

## Main statements

* `PFunctor.FreeM.Path.ofHandler_eq_of_replyCode_prefix` shows that runs with comparable
  codewords follow the same path.
* `PFunctor.FreeM.Path.kraft_le_one_of_injective` bounds the Kraft sum of the charges when
  distinct inputs yield distinct outputs.
* `PFunctor.FreeM.Path.card_le_pow_of_injective` bounds the number of such inputs given a
  uniform charge bound. `PFunctor.FreeM.Path.mul_card_le_sum_charge_add_pow` bounds their
  total charge from below for binary codes.

Clean byte readers use this counting bound on the pinned PolyFun release. Delete
this module when PolyFun supplies the prefix-free code of a completed path.
-/

public section

universe u v w

namespace PFunctor.FreeM.Path

variable {P : PFunctor.{u, v}} {α : Type w} {X σ : Type*}
  (p : FreeM P α) (h : X → (a : P.A) → P.B a) (c : P.A → ℕ)

section

variable (code : (a : P.A) → X → Vector σ (c a))

/-- Concatenate the reply blocks along the run on `x`, in the order of the requests. -/
@[expose] def replyCode (x : X) : List σ :=
  (positions p (ofHandler (h x) p)).flatMap fun a => (code a x).toList

/-- Each visited request contributes its declared width to the length of the codeword. -/
theorem length_replyCode (x : X) :
    (replyCode p h c code x).length = charge c p (ofHandler (h x) p) := by
  simp only [replyCode, List.length_flatMap, Vector.length_toList, positions,
    TraceList.positions, List.map_map, Function.comp_def, charge_eq_traceList_charge,
    TraceList.charge]

/-- Comparable codewords select the same path. Each common request fixes the width of the
next block, and equal blocks determine equal replies on this family. -/
theorem ofHandler_eq_of_replyCode_prefix
    (sep : ∀ a x y, code a x = code a y → h x a = h y a) {x y : X}
    (pref : replyCode p h c code x <+: replyCode p h c code y) :
    ofHandler (h x) p = ofHandler (h y) p := by
  induction p using FreeM.rec with
  | pure => rfl
  | liftBind a next ih =>
    change (code a x).toList ++ replyCode (next (h x a)) h c code x <+:
      (code a y).toList ++ replyCode (next (h y a)) h c code y at pref
    have widths : (code a x).toList.length = (code a y).toList.length := by simp
    obtain ⟨head, tail⟩ := (List.prefix_append_inj_of_length_eq widths).mp pref
    have same := sep a x y (Vector.toList_inj.mp head)
    rw [same] at tail
    rw [ofHandler_liftBind, ofHandler_liftBind, same, ih _ tail]

variable [Fintype X] [Fintype σ] [Nonempty σ]

/-- Kraft's inequality for the charges of an injective family of outputs. The codes need
only distinguish replies on the family, even if some answer types are infinite. -/
theorem kraft_le_one_of_injective
    (sep : ∀ a x y, code a x = code a y → h x a = h y a)
    (inj : Function.Injective fun x => output p (ofHandler (h x) p)) :
    ∑ x, (1 / (Fintype.card σ : ℝ)) ^ charge c p (ofHandler (h x) p) ≤ 1 := by
  classical
  let word := replyCode p h c code
  have same {x y : X} (pref : word x <+: word y) : x = y :=
    inj (congrArg (output p) (ofHandler_eq_of_replyCode_prefix p h c code sep pref))
  have embeds : Function.Injective word := by
    intro x y e
    exact same ⟨[], (List.append_nil _).trans e⟩
  have pf : InformationTheory.IsPrefixFree (↑(Finset.univ.image word) : Set (List σ)) := by
    intro a ha b hb pref
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    exact congrArg word (same pref)
  have kraft := pf.finsetSum_one_div_card_pow_length_le_one
  rw [Finset.sum_image embeds.injOn] at kraft
  simpa only [word, length_replyCode] using kraft

/-- A budget of `b` symbols allows at most `card σ ^ b` distinct outputs. Only the paths
selected by the inputs in the family have to fit the budget. -/
theorem card_le_pow_of_injective
    (sep : ∀ a x y, code a x = code a y → h x a = h y a)
    (inj : Function.Injective fun x => output p (ofHandler (h x) p)) {b : ℕ}
    (bound : ∀ x, charge c p (ofHandler (h x) p) ≤ b) :
    Fintype.card X ≤ Fintype.card σ ^ b := by
  have one : 1 ≤ (Fintype.card σ : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card σ from Fintype.card_pos)
  have pos := lt_of_lt_of_le zero_lt_one one
  have low : ∑ _ : X, (1 / (Fintype.card σ : ℝ)) ^ b ≤ 1 :=
    (Finset.sum_le_sum fun x _ => pow_le_pow_of_le_one
      (div_nonneg zero_le_one pos.le) ((div_le_one pos).mpr one) (bound x)).trans
      (kraft_le_one_of_injective p h c code sep inj)
  have ratio : (Fintype.card X : ℝ) / (Fintype.card σ : ℝ) ^ b ≤ 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv,
      one_mul, inv_pow] using low
  exact_mod_cast (div_le_one (pow_pos pos b)).mp ratio

end

private theorem binary_length_le (k b : ℕ) :
    (k : ℝ) + 1 ≤ (b : ℝ) + 2 ^ k * (1 / 2) ^ b := by
  by_cases hb : b ≤ k
  · rw [one_div, inv_pow, ← pow_sub₀ (2 : ℝ) two_ne_zero hb]
    have step : k - b < 2 ^ (k - b) := Nat.lt_two_pow_self
    exact_mod_cast (show k + 1 ≤ b + 2 ^ (k - b) by omega)
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (pow_nonneg zero_le_two _)
      (pow_nonneg (div_nonneg zero_le_one zero_le_two) _))
    exact_mod_cast (show k + 1 ≤ b by omega)

/-- A lower bound on the total number of bits across the family. For five inputs,
`k = 3` requires at least twelve bits even if some runs finish earlier than others. -/
theorem mul_card_le_sum_charge_add_pow [Fintype X]
    (code : (a : P.A) → X → Vector Bool (c a))
    (sep : ∀ a x y, code a x = code a y → h x a = h y a)
    (inj : Function.Injective fun x => output p (ofHandler (h x) p)) (k : ℕ) :
    (k + 1) * Fintype.card X ≤ (∑ x, charge c p (ofHandler (h x) p)) + 2 ^ k := by
  let cost (x : X) := charge c p (ofHandler (h x) p)
  have kraft := kraft_le_one_of_injective p h c code sep inj
  rw [Fintype.card_bool, Nat.cast_ofNat] at kraft
  have bound : ((k : ℝ) + 1) * Fintype.card X ≤ (∑ x, (cost x : ℝ)) + 2 ^ k := by
    calc
      _ = ∑ _ : X, ((k : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x, ((cost x : ℝ) + 2 ^ k * (1 / 2) ^ cost x) :=
        Finset.sum_le_sum fun x _ => binary_length_le k (cost x)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add le_rfl (mul_le_of_le_one_right (pow_nonneg zero_le_two _) kraft)
  exact_mod_cast bound

end PFunctor.FreeM.Path
