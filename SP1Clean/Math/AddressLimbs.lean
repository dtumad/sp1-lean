/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Math.Address

/-! # Zero in a three-limb address field

The explicit cells used by circuit expressions agree with the zero vector used by encoders.
-/

namespace SP1Clean.Address

/-- A literal all-zero address represents the zero vector over any field of cells. -/
public theorem zero_limbs {F : Type} [Zero F] : (#v[0,0,0] : fields 3 F) = 0 := by
  ext i h
  rw [Vector.getElem_zero]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> rfl

end SP1Clean.Address
