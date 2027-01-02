module

public import Clean.Gadgets.Boolean

/-! # Boolean gates in the normal forms used by AIR constraints

Clean provides a NOT gate as an arithmetic expression. Its complementary
selector form and the rule for guarded zero constraints are also useful when
the gate is already a column of the circuit.
-/

public section

namespace IsBool

/-- The complement of a boolean selector is boolean. -/
theorem one_sub {α : Type*} [AddGroupWithOne α] {x : α} (hx : IsBool x) :
    IsBool (1 - x) := by
  rcases hx with rfl | rfl <;> simp [IsBool]

/-- To discharge a gated zero constraint it suffices to check the active case. -/
theorem mul_eq_zero_of_active {α : Type*} [MulZeroOneClass α] {x y : α}
    (hx : IsBool x) (active : x = 1 → y = 0) : x * y = 0 := by
  rcases hx with h | h
  · rw [h, zero_mul]
  · rw [active h, mul_zero]

end IsBool
