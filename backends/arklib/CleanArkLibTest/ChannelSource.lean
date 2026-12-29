module

import ToClean.Air.NeutralScan
import CleanArkLib.LogUp.Ledger

/-! # The counts and selectors must be fixed by the opening

The two distinct keys have multiplicities `a` and `-1`. No value of `a`
balances this ledger. In a family of challenges the numerator is `a - t`,
so the order in which the prover and verifier move matters. Also, a mask
that disables both entries hides the bad ledger even from the prefix
equations. The executable masked verifier derives the mask from the weights.
-/

namespace CleanArkLibTest.ChannelSource
open Clean Air.Flat.LogUpCircuit Fingerprint
variable {F : Type} [FiniteField F]

private def ledger (a : F) : Input 1 2 F := (#v[#v[0], #v[1]], #v[a, -1])

private def draw (t : F) : Fin 2 → F := ![t, t - 1]

private theorem unbalanced (a : F) : ¬ Balanced (ledger a) := by
  have ne : (#v[0] : Vector F 1) ≠ #v[1] := fun h =>
    zero_ne_one (congrArg (fun v => v[0]) h)
  intro h
  have bad := h 1
  rw [Fin.sum_univ_two] at bad
  change (if (#v[0] : Vector F 1) = #v[1] then a else 0) +
    (if (#v[1] : Vector F 1) = #v[1] then -1 else 0) = 0 at bad
  simp [ne] at bad

-- Exact tuple encoding detects this difference. A compression that identifies
-- the two keys makes their opposite weights cancel in ArkLib's sum.
open CleanArkLib.LogUp in
example : logDerivative (ledger (1 : F)) ≠ 0 ∧
    RatFunc.logDerivSum (terms (RingHom.id F) (fun _ => 0) (ledger 1)) = 0 := by
  refine ⟨mt (logDerivative_eq_zero_iff _).mp (unbalanced _), ?_⟩
  rw [RatFunc.logDerivSum_eq_zero_iff]
  intro a
  by_cases h : 0 = a <;> simp [terms, List.ofFn_succ, List.netMult_cons, ledger, h]

private theorem numerator (a t : F) : check (ledger a) (draw t) = a - t := by
  simp [check, Fin.foldl_succ_last, ledger, step, linear, draw]
  ring

-- A counter chosen after the challenge always has an accepting value.
example (t : F) : ∃ a, ¬ Balanced (ledger a) ∧ check (ledger a) (draw t) = 0 :=
  ⟨t, unbalanced _, by rw [numerator, sub_self]⟩

-- A counter chosen beforehand passes exactly one challenge in this family.
example (a t : F) : check (ledger a) (draw t) = 0 ↔ a = t := by
  rw [numerator, sub_eq_zero]

-- The low-level flagged assertion is conditional on the disabled weights
-- being zero. A Boolean vector alone does not establish that premise.
example (r : Fin 2 → F) :
    ∃ t, (Neutral.flagged (F := F) 1 2).Spec
      (Vector.ofFn (fun _ => 0), Vector.ofFn r, ledger 1, t) := by
  apply (Neutral.flagged_iff _ (fun _ => 0) r).mpr
  simp [Neutral.scan, Fin.foldl_succ_last, step, ledger]

-- The checked selector rejects this submission on the indicated challenge.
example :
    ¬ ∃ t, (Neutral.circuit (F := F) 1 2).Spec
      (Vector.ofFn (draw 0), ledger 1, t) := by
  rw [Neutral.exists_prefix]
  simp [Neutral.scan, Neutral.enable, Fin.foldl_succ_last, step, ledger, linear, draw]

end CleanArkLibTest.ChannelSource
