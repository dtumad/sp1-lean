module

public import Clean.Circuit.Subcircuit
public import Clean.Utils.Tactics.CircuitProofStart

/-! # Conjunction of bundled Clean assertions

A verifier may install a finite registry of assertions with different witness
lengths. The combined assertion preserves each child's semantic assumptions,
specification, channel requirements and local witness computation.
-/

@[expose] public section

namespace FormalAssertion
open Circuit

variable {F : Type} [FiniteField F] {I : TypeMap} [ProvableType I]

/-- Check both assertions on the same input. -/
def conjunction (a b : FormalAssertion F I) : FormalAssertion F I where
  main input := do
    assertion a input
    assertion b input
  channelsWithRequirements := a.channelsWithRequirements ++ b.channelsWithRequirements
  Assumptions input := a.Assumptions input ∧ b.Assumptions input
  Spec input := a.Spec input ∧ b.Spec input
  soundness := by
    circuit_proof_start
    subst input
    exact ⟨⟨h_holds.1 h_assumptions.1, h_holds.2 h_assumptions.2⟩, Or.inr h_assumptions.1, Or.inr h_assumptions.2⟩
  completeness := by
    circuit_proof_start
    subst input
    exact ⟨⟨h_assumptions.1, h_spec.1⟩, h_assumptions.2, h_spec.2⟩

/-- Run every assertion in order, including the empty conjunction. -/
def all : List (FormalAssertion F I) → FormalAssertion F I
  | [] => {
    main := fun _ => pure ()
    Spec := fun _ => True
    soundness := by circuit_proof_start
    completeness := by circuit_proof_start }
  | a :: rest => conjunction a (all rest)

theorem all_spec (as : List (FormalAssertion F I)) (input : I F) :
    (all as).Spec input ↔ ∀ a ∈ as, a.Spec input := by
  induction as <;> simp [all, conjunction, *]

theorem all_assumptions (as : List (FormalAssertion F I)) (input : I F) :
    (all as).Assumptions input ↔ ∀ a ∈ as, a.Assumptions input := by
  induction as <;> simp [all, conjunction, *]

end FormalAssertion
