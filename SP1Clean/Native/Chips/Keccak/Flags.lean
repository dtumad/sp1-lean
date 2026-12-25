module

public import SP1Clean.Native.Chips.Keccak.Lanes
public import ToClean.Circuit.ExpressionSum

/-! # One-hot round flags on every SP1 Keccak row, including padding -/

@[expose] public section

open Clean

namespace SP1Clean.Native.Keccak.Flags

open Circuit
variable {p : ℕ} [Fact p.Prime]

theorem oneHot_of_sum (hp : 24 < p) (flags : Vector (F p) 24)
    (binary : ∀ r : Fin 24, IsBool flags[r]) (sum : ∑ r : Fin 24, flags[r] = 1) :
    ∃ r : Fin 24, flags = oneHot r := by
  let selected := Finset.univ.filter fun r : Fin 24 => flags[r] = 1
  have value (r : Fin 24) : flags[r] = if r ∈ selected then 1 else 0 := by
    have h := binary r
    simp only [Fin.getElem_fin] at h ⊢
    rcases h with h | h <;> simp [selected, h]
  have count : (selected.card : F p) = 1 := by
    simpa [value, Finset.sum_ite_mem] using sum
  have small : selected.card < p := lt_of_le_of_lt
    (show selected.card ≤ 24 by simpa using Finset.card_le_univ selected) hp
  have single : selected.card = 1 := by
    simpa [ZMod.val_natCast_of_lt small, ZMod.val_one, Nat.mod_eq_of_lt (show 1 < p by omega)] using congrArg ZMod.val count
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp single
  exact ⟨r, by ext i hi; simpa only [oneHot, Vector.getElem_ofFn, hr, Finset.mem_singleton, Fin.getElem_fin] using value ⟨i, hi⟩⟩

/-- Require 24 binary selectors whose sum is one. -/
def main (flags : Var (fields 24) (F p)) : Circuit (F p) Unit := do
  Circuit.forEach flags assertBool
  Expression.sum flags === 1

/-- Verified selection of exactly one Keccak round. -/
def circuit [large : Fact (2 ^ 16 < p)] : FormalAssertion (F p) (fields 24) where
  main
  Spec flags := ∃ r : Fin 24, flags = oneHot r
  soundness := by
    circuit_proof_start
    apply oneHot_of_sum (by have := large.elim; omega) input
    · intro r
      simpa only [Fin.getElem_fin] using h_holds.1 r
    · exact h_holds.2
  completeness := by
    circuit_proof_start
    obtain ⟨r, rfl⟩ := h_spec
    constructor
    · intro i
      by_cases h : i = r <;> simp [oneHot, IsBool, h]
    · simp [oneHot]

end SP1Clean.Native.Keccak.Flags
