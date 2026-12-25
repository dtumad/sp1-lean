module

public import Clean.Gadgets.Equality
public import ToClean.Circuit.ComputableWitnesses
import ToClean.Circuit.SubcircuitProjection

/-! # Constraints and computability of equality assertions

Scalar equality contributes its difference at every offset. The constraint membership lemma
lets a parent proof use that fact without unfolding the assertion.

An equality assertion has no witnesses, so its computability
requires no input-locality proof. This law lets the upstream tactic retain that small boundary
instead of transporting large assertion expressions. Intended for `Clean/Gadgets/Equality`.
-/

@[expose] public section

open Clean

namespace Gadgets.Equality

/-- Scalar equality contributes the difference of its arguments at any offset. -/
theorem sub_mem_constraints {F : Type} [FiniteField F] (x y : Expression F) (offset : ℕ) :
    x - y ∈ ((main (M := field) (x, y)).operations offset).constraints := by
  simp [main, Circuit.forEach.operations_eq, circuit_norm]

/-- The scalar `===` assertion retains the difference across its subcircuit boundary. -/
theorem sub_mem_assertion_constraints {F : Type} [FiniteField F] (x y : Expression F) (offset : ℕ) :
    x - y ∈ ((x === y).operations offset).constraints := by
  simpa only [HasAssertEq.assert_eq, Expression.assertEquals, assertion,
    Circuit.operations, Operations.constraints_subcircuit,
    Operations.constraints_nil, List.append_nil, FormalAssertion.toSubcircuit_constraints,
    circuit] using sub_mem_constraints x y offset

/-- Recover a scalar equality from the exact constraints of the assertion. -/
theorem eq_of_constraintsHold {F : Type} [FiniteField F] (env : Environment F)
    (left right : Expression F) (offset : ℕ)
    (holds : ((left === right).operations offset).ConstraintsHold env) :
    env left = env right := by
  have difference := holds.1 _ (sub_mem_assertion_constraints left right offset)
  simpa only [eval_sub, sub_eq_zero] using difference

variable {F : Type} [FiniteField F] {M : TypeMap} [ProvableType M]

section
/-- Match the instance captured by the polymorphic equality bundle. -/
local instance (priority := high + 1) equalityFieldPair : ProvableType (ProvablePair field field) :=
  ProvablePair.instance

/-- Field-specialized metadata key for literal pairs of expressions. -/
@[circuit_norm ↓] theorem field_localLength (left right : Expression F) :
    (circuit field (F := F)).localLength (left, right) = 0 := rfl

/-- Field-specialized guarantee metadata for the same pair instance. -/
@[circuit_norm ↓] theorem field_channelsWithGuarantees :
    (circuit field (F := F)).channelsWithGuarantees = [] := rfl

/-- Field-specialized requirement metadata for the same pair instance. -/
@[circuit_norm ↓] theorem field_channelsWithRequirements :
    (circuit field (F := F)).channelsWithRequirements = [] := rfl

end

/-- An equality assertion generates no witnesses, independently of its inputs. -/
@[computable_witnesses ↓] theorem toSubcircuit_computableWitnesses
    (n : ℕ) (input : Var (ProvablePair M M) F) (env env' : ProverEnvironment F) :
    ((circuit M).toSubcircuit n input).ComputableWitnesses n env env' := by
  rcases input with ⟨left, right⟩
  simp only [Subcircuit.ComputableWitnesses, FormalAssertion.toSubcircuit,
    circuit, circuit_norm, Operations.forAll_toFlat_iff]
  change Operations.forAll n _ ((main (left, right)).operations n)
  simp only [main, circuit_norm]

end Gadgets.Equality
