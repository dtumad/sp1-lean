module

public import SP1Clean.Native.Chips.Keccak.Lanes
public import ToClean.Circuit.ExpressionSum
import SP1Clean.Math.Gate

/-! # One-hot round flags on every SP1 Keccak row, including padding -/

@[expose] public section

open Clean

namespace SP1Clean.Native.Keccak.Flags

open Circuit
variable {p : ℕ} [Fact p.Prime]

theorem oneHot_of_sum (hp : 24 < p) (flags : Vector (F p) 24)
    (binary : ∀ r : Fin 24, IsBool flags[r]) (sum : ∑ r : Fin 24, flags[r] = 1) :
    ∃ r : Fin 24, flags = oneHot r := by
  have total := val_sum_of_bool (fun i : Fin 24 => flags[i])
    (by simpa only [Fintype.card_fin] using hp) binary
  rw [sum, ZMod.val_one] at total
  obtain ⟨r, active, inactive⟩ := oneHot_of_sum_val_eq_one (fun i : Fin 24 => flags[i]) total.symm
  refine ⟨r, ?_⟩
  ext i hi
  rw [oneHot, Vector.getElem_ofFn]
  split
  next => subst r; exact active
  next ne => exact inactive ⟨i, hi⟩ ne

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
