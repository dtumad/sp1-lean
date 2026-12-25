module

public import Clean.Gadgets.Bits
public import Mathlib.Data.Nat.Log

/-! # An inclusive constant bound on a field representative

Clean's bit-range assertion handles powers of two. This extension checks any inclusive
natural ceiling using one selector and one range assertion. The two selectable intervals
cover exactly the permitted values, including zero and ceilings above the characteristic.
-/

@[expose] public section

open Clean

namespace Gadgets.BoundedNatural
open Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2 < p)]

/-- Largest canonical field representative admitted by the public bound. -/
def ceiling (p bound : ℕ) := min bound (p - 1)
/-- Number of low bits in either interval. -/
def width (cap : ℕ) := Nat.log 2 cap
/-- Number of consecutive natural values in each interval. -/
def block (cap : ℕ) := 2 ^ width cap
/-- Lower endpoint of the upper interval. -/
def shift (cap : ℕ) := cap + 1 - block cap

private theorem block_bounds (cap : ℕ) :
    0 < block cap ∧ block cap ≤ max 1 cap ∧ shift cap ≤ block cap ∧ block cap + shift cap = cap + 1 := by
  by_cases zero : cap = 0
  · simp [zero,block,width,shift]
  · have lo := Nat.pow_log_le_self 2 zero
    have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) cap
    rw [pow_succ] at hi
    have positive : 0 < 2 ^ Nat.log 2 cap := Nat.two_pow_pos _
    simp only [block,width,shift]
    omega

omit [Fact p.Prime] in
/-- The bit decomposition never reaches the field characteristic. -/
theorem fits (bound : ℕ) : block (ceiling p bound) < p := by
  have upper := (block_bounds (ceiling p bound)).2.1
  have small : ceiling p bound ≤ p - 1 := min_le_right ..
  have prime := Fact.out (p := 2 < p)
  omega

/-- Choose the lower interval for values below its width, and the upper interval for
the rest. The selector is witnessed in Clean's exportable witness IR. -/
def main (bound : ℕ) (count : Expression (ZMod p)) : Circuit (ZMod p) Unit := do
  let cap := ceiling p bound
  let upper ← witnessField (.ite (.flt (.expr count) (.const (block cap : ℕ))) 0 1)
  assertion assertBool upper
  assertion (ToBits.rangeCheck (width cap) (fits bound)) (count - upper * .const (shift cap : ℕ))

omit [Fact (2 < p)] in
private theorem bounded_of_interval {cap : ℕ} (small : cap < p) (value upper : ZMod p) (bit : IsBool upper)
    (residual : (value - upper * (shift cap : ℕ)).val < block cap) : value.val ≤ cap := by
  obtain ⟨_,_,_,cover⟩ := block_bounds cap
  rcases bit with rfl | rfl
  · simp only [zero_mul,sub_zero] at residual
    omega
  · simp only [one_mul] at residual
    let r : ZMod p := value - (shift cap : ℕ)
    have eq : ((r.val + shift cap : ℕ) : ZMod p) = value := by
      rw [Nat.cast_add,ZMod.natCast_zmod_val]
      exact sub_add_cancel ..
    have exactValue := congrArg ZMod.val eq
    change r.val < block cap at residual
    have noWrap : r.val + shift cap < p := by omega
    rw [ZMod.val_natCast_of_lt noWrap] at exactValue
    change value.val ≤ cap
    omega

omit [Fact (2 < p)] in
private theorem encoded_interval {cap : ℕ} (small : cap < p) (value : ZMod p) (within : value.val ≤ cap) :
    (value - (if value.val < block cap then 0 else 1) * (shift cap : ℕ)).val < block cap := by
  obtain ⟨_,_,offset,cover⟩ := block_bounds cap
  split
  next lo => simpa only [zero_mul,sub_zero] using lo
  next hi =>
    simp only [one_mul]
    have sub := Nat.cast_sub (R := ZMod p) (by omega : shift cap ≤ value.val)
    rw [← ZMod.natCast_zmod_val value,← sub,ZMod.val_natCast_of_lt (by omega)]
    omega

/-- The checked value's ordinary representative is at most the given natural ceiling. -/
def circuit (bound : ℕ) : FormalAssertion (ZMod p) field where
  main := main bound
  Spec value := value.val ≤ bound
  soundness := by
    circuit_proof_start [ToBits.rangeCheck]
    obtain ⟨bit,residual⟩ := h_holds
    have small : ceiling p bound < p := lt_of_le_of_lt (min_le_right ..) (Nat.sub_lt (NeZero.pos p) (by decide))
    exact (bounded_of_interval small _ _ bit residual).trans (min_le_left ..)
  completeness := by
    circuit_proof_start [ToBits.rangeCheck]
    have within : input.val ≤ ceiling p bound := le_min h_spec (by have := input.val_lt; omega)
    have small : ceiling p bound < p := lt_of_le_of_lt (min_le_right ..) (Nat.sub_lt (NeZero.pos p) (by decide))
    rw [ZMod.val_natCast_of_lt (fits bound)] at h_env
    rw [h_env]
    exact ⟨by split <;> simp [IsBool],encoded_interval small _ within⟩

end Gadgets.BoundedNatural
