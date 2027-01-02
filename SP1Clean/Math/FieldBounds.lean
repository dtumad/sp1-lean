/-
Authors: Devon Tuma
-/
module

public import Mathlib.Basic.Logic.Basic
public import Mathlib.Data.Nat.Basic

/-! # Field-size hypotheses for native SP1 circuits

The machine bound implies the arithmetic chip bound, which implies the limb
bound. The named projections below work without primality. Only the bit-gadget
instance is scoped to the SP1 namespace.
-/

public section

namespace SP1Clean

variable {p : ℕ}

/-- A constant no larger than the limb bound embeds without wraparound. -/
theorem lt_of_limb_bound {k : ℕ} [Fact (2 ^ 17 < p)] (h : k ≤ 2 ^ 17) : k < p :=
  Nat.lt_of_le_of_lt h Fact.out

/-- The limb bound covers every bit width up to seventeen. -/
theorem pow_lt_of_limb_bound {n : ℕ} [Fact (2 ^ 17 < p)] (h : n ≤ 17) : 2 ^ n < p :=
  lt_of_limb_bound (Nat.pow_le_pow_right (by decide) h)

/-- A limb bound suffices for modular arithmetic without assuming primality.
Activate this instance locally where the bound is the intended premise.
Using it globally would add the bound to definitions that only assume primality. -/
theorem neZero_of_limb_bound [Fact (2 ^ 17 < p)] : NeZero p :=
  ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (Fact.out : 2 ^ 17 < p))⟩

/-- SP1's limb bound supplies the field-size requirement of Clean's bit gadgets.
Keep this local to the SP1 vocabulary. -/
scoped instance instFactTwoLtOfLimbBound [Fact (2 ^ 17 < p)] : Fact (p > 2) :=
  ⟨lt_of_limb_bound (by decide)⟩

/-- The `Mul`/`DivRem`/capstone strong field bound subsumes the project-standard `2^17` bound. -/
instance instFact_2_17_of_2_24 [Fact (2 ^ 24 < p)] : Fact (2 ^ 17 < p) :=
  ⟨Nat.lt_of_le_of_lt (by decide : 2 ^ 17 ≤ (2 : ℕ) ^ 24) Fact.out⟩

/-- The engine's machine-level bound (state axis `2^24+256`, memory axis `2^25+2^17`) subsumes
the strong chip bound. Consumed by the timed grounding engine and the capstone layer, which
carry `Fact (2 ^ 25 < p)`. -/
instance instFact_2_24_of_2_25 [Fact (2 ^ 25 < p)] : Fact (2 ^ 24 < p) :=
  ⟨Nat.lt_of_le_of_lt (by decide : 2 ^ 24 ≤ (2 : ℕ) ^ 25) Fact.out⟩

end SP1Clean
