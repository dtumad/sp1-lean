module

public import SP1Clean.FormalModel.Contracts.AddressOrder
public import Clean.Gadgets.IsZeroField
public import Clean.Gadgets.Bits

/-! # Strict and inclusive comparisons of bounded addresses

Select the highest unequal limb, or the low limb if the upper two agree, and range-check its
nonnegative difference. Input bounds rule out field wrap. All twenty auxiliary cells are produced
by Clean's standard zero-test and bit-decomposition witness programs. Fixed-table providers can
therefore compare endpoints without adding demands to the instruction ensemble's Byte ledger.
-/

public section

open Clean

namespace SP1Clean.AddressOrder

open Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Subtracting one in the strict case turns a single bounded difference check into
the corresponding unsigned comparison. The input limbs bound the signed difference
strictly inside the field's unambiguous range. -/
private theorem gap_iff (strict : Bool) (lower upper : ZMod p)
    (l : lower.val < 2^16) (u : upper.val < 2^16) :
    (if strict then upper - lower - 1 else upper - lower).val < 2^16 ↔
      (if strict then lower.val < upper.val else lower.val ≤ upper.val) := by
  have hp := Fact.out (p := 2^17 < p)
  cases strict with
  | false =>
    change (upper - lower).val < 2^16 ↔ lower.val ≤ upper.val
    constructor
    · intro small
      have sum : upper = lower + (upper - lower) := by ring
      have val := congrArg ZMod.val sum
      rw [ZMod.val_add_of_lt (by omega)] at val
      omega
    · intro le
      rw [ZMod.val_sub le]
      omega
  | true =>
    change (upper - lower - 1).val < 2^16 ↔ lower.val < upper.val
    have addOne : (lower + 1).val = lower.val + 1 := by
      rw [ZMod.val_add_of_lt,ZMod.val_one p]
      simpa only [ZMod.val_one p] using (show lower.val + 1 < p by omega)
    rw [show upper - lower - 1 = upper - (lower + 1) by ring]
    constructor
    · intro small
      have sum : upper = (lower + 1) + (upper - (lower + 1)) := by ring
      have val := congrArg ZMod.val sum
      rw [ZMod.val_add_of_lt (by omega),addOne] at val
      omega
    · intro lt
      rw [ZMod.val_sub (by omega),addOne]
      omega

/-- Strict order checks the difference minus one. Non-strict order checks the difference. -/
@[expose] def adjusted {F : Type} [Sub F] [One F] (strict : Bool) (gap : F) : F :=
  if strict then gap - 1 else gap

omit [Fact (2 ^ 17 < p)] in
private theorem eval_adjusted (strict : Bool) (env : Environment (ZMod p)) (gap : Expression (ZMod p)) :
    env (adjusted strict gap) = adjusted strict (env gap) := by
  cases strict <;> simp [adjusted, circuit_norm]

/-- Select the highest differing limb and range-check its ordered difference. -/
@[expose, circuit_norm] def orderMain (strict : Bool) (input : Var Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  let sameHigh ← Gadgets.IsZeroField.circuit (input.lower[2] - input.upper[2])
  let sameMiddle ← Gadgets.IsZeroField.circuit (input.lower[1] - input.upper[1])
  let gap := ((1 : Expression (ZMod p)) - sameHigh) * (input.upper[2] - input.lower[2]) +
    sameHigh * (((1 : Expression (ZMod p)) - sameMiddle) * (input.upper[1] - input.lower[1]) +
      sameMiddle * (input.upper[0] - input.lower[0]))
  assertion (Gadgets.ToBits.rangeCheck 16 (by have := Fact.out (p := 2 ^ 17 < p); omega)) (adjusted strict gap)

instance orderElaborated (strict : Bool) :
    ElaboratedCircuit (ZMod p) Inputs unit (orderMain strict) := by
  unfold orderMain
  elaborate_circuit

omit [Fact (2 ^ 17 < p)] in
private theorem ordered_iff (strict : Bool) (lo hi : fields 3 (ZMod p)) (l : Bounded lo) (u : Bounded hi) :
    let cmp := fun a b : ℕ => if strict then a < b else a ≤ b
    cmp (value lo) (value hi) ↔
      if lo[2] = hi[2] then
        if lo[1] = hi[1] then cmp lo[0].val hi[0].val else cmp lo[1].val hi[1].val
      else cmp lo[2].val hi[2].val := by
  have l0 : lo[0].val < 2^16 := l 0
  have l1 : lo[1].val < 2^16 := l 1
  have u0 : hi[0].val < 2^16 := u 0
  have u1 : hi[1].val < 2^16 := u 1
  dsimp only [value,Address.toNat]
  by_cases high : lo[2] = hi[2]
  · by_cases middle : lo[1] = hi[1]
    · cases strict <;> simp [high,middle]
    · have ne : lo[1].val ≠ hi[1].val := fun eq => middle (ZMod.val_injective p eq)
      cases strict <;> simp [high,middle] <;> omega
  · have ne : lo[2].val ≠ hi[2].val := fun eq => high (ZMod.val_injective p eq)
    cases strict <;> simp [high] <;> omega

private theorem check_iff (strict : Bool) (lo hi : fields 3 (ZMod p)) (l : Bounded lo) (u : Bounded hi) :
    let top : ZMod p := if lo[2] = hi[2] then 1 else 0
    let mid : ZMod p := if lo[1] = hi[1] then 1 else 0
    let low := ((1 : ZMod p) - mid) * (hi[1] - lo[1]) + mid * (hi[0] - lo[0])
    let gap := ((1 : ZMod p) - top) * (hi[2] - lo[2]) + top * low
    (adjusted strict gap).val < 2^16 ↔
      if strict then value lo < value hi else value lo ≤ value hi := by
  have order := ordered_iff strict lo hi l u
  dsimp only at order
  rw [order]
  dsimp only
  by_cases high : lo[2] = hi[2]
  · by_cases middle : lo[1] = hi[1]
    · simpa [adjusted,high,middle] using gap_iff strict lo[0] hi[0] (l 0) (u 0)
    · simpa [adjusted,high,middle] using gap_iff strict lo[1] hi[1] (l 1) (u 1)
  · simpa [adjusted,high] using gap_iff strict lo[2] hi[2] (l 2) (u 2)

/-- Native strict or inclusive order of three bounded unsigned limbs. -/
@[expose] def orderCircuit (strict : Bool) : FormalAssertion (ZMod p) Inputs where
  main := orderMain strict
  elaborated := orderElaborated strict
  Assumptions
  Spec input := if strict then value input.lower < value input.upper else value input.lower ≤ value input.upper
  computableWitnesses := by cases strict <;> computable_witnesses [orderMain,adjusted]
  soundness := by
    circuit_proof_start [orderMain,eval_adjusted,Assumptions,Gadgets.IsZeroField.circuit,Gadgets.ToBits.rangeCheck]
    obtain ⟨sameHigh,sameMiddle,gap⟩ := h_holds
    simp only [sub_eq_zero] at sameHigh sameMiddle
    rw [sameHigh,sameMiddle] at gap
    exact (check_iff strict _ _ h_assumptions.1 h_assumptions.2).mp gap
  completeness := by
    circuit_proof_start [orderMain,eval_adjusted,Assumptions,Gadgets.IsZeroField.circuit,Gadgets.ToBits.rangeCheck]
    obtain ⟨sameHigh,sameMiddle⟩ := h_env
    simp only [sub_eq_zero] at sameHigh sameMiddle
    rw [sameHigh,sameMiddle]
    exact (check_iff strict _ _ h_assumptions.1 h_assumptions.2).mpr h_spec

/-- The existing address layout uses the inclusive comparison. -/
abbrev main := orderMain (p := p) false

/-- The elaborated inclusive address row. -/
abbrev elaborated := orderElaborated (p := p) false

/-- Address order relies entirely on its local witnesses and carries no guarantee channels. -/
@[circuit_norm] theorem channelsWithGuarantees :
    ElaboratedCircuit.channelsWithGuarantees (Input := Inputs) (Output := unit) (main (p := p)) = [] := rfl

/-- Inclusive native comparison for address intervals. -/
@[expose] def circuit : FormalAssertion (ZMod p) Inputs where
  main
  elaborated
  Assumptions
  Spec
  soundness := (orderCircuit false).soundness
  completeness := (orderCircuit false).completeness
  computableWitnesses := (orderCircuit false).computableWitnesses

end SP1Clean.AddressOrder
