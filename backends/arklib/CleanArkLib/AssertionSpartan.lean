/-
Authors: Devon Tuma
-/
module

public import CleanArkLib.Assertion
public import CleanArkLib.Spartan

/-! # Spartan's interactive protocol for a Clean assertion

The verifier compiles the assertion once, fixes a public prefix, and runs ArkLib's
Spartan protocol on the resulting matrices. The source semantics give both the
honest witness and the false-statement bound. -/

@[expose] public section

open Clean

namespace CleanArkLib.AssertionR1CS
open OracleComp

variable {F : Type} [FiniteField F] {I : TypeMap} [ProvableType I] {c : FormalAssertion F I}
variable (system : AssertionR1CS c) {x : Nat} (inside : x ≤ ProvableType.size I)
local notation "w" => system.signals - (x + 1)
local notation "sz" => CleanArkLib.size system.rows.length x w

/-- The typed source language at this public prefix is exactly Spartan's input language. -/
theorem spartan_language_iff (pub : Fin x → F)
    (admissible : ∀ value, assertionPrefix value inside = pub → c.Assumptions value) :
    (∃ value, assertionPrefix value inside = pub ∧ c.Spec value) ↔
      ∃ padded, (spartanStatement system.rows pub w, padded) ∈
        Spartan.r1csRelation F (Spartan.PublicParams.forSize sz) :=
  (system.language_iff pub inside admissible).trans
    (CleanArkLib.spartan_language_iff system.rows pub (system.inRange x))

/-- Every satisfying typed input provides a witness for which all honest runs accept.
Only its chosen prefix is public. -/
theorem perfectCompleteness (value : I F) (assumptions : c.Assumptions value) (spec : c.Spec value) :
    ∃ wit : Fin w → F, HonestSpartan system.rows (assertionPrefix value inside) wit := by
  obtain ⟨out, _, length, ok⟩ := system.check_of_spec value x inside assumptions spec
  have existsWit : ∃ wit : Fin w → F, check system.rows (assertionPrefix value inside) wit = true := by
    rw [← length]
    exact ⟨_, ok⟩
  obtain ⟨wit, checked⟩ := existsWit
  exact ⟨wit, spartan_perfectCompleteness system.rows _ wit checked⟩

/-- When no typed input with this public prefix satisfies the assertion, every prover
is subject to ArkLib's fixed-statement bound at the compiled matrix dimensions. -/
theorem falseAcceptance [Fintype F] [SampleableType F] (pub : Fin x → F)
    (admissible : ∀ value, assertionPrefix value inside = pub → c.Assumptions value)
    (impossible : ¬ ∃ value, assertionPrefix value inside = pub ∧ c.Spec value) :
    SpartanBound system.rows pub w := by
  apply spartan_falseStatement system.rows pub (system.inRange x)
  intro wit
  exact Bool.eq_false_iff.mpr (fun ok => impossible ((system.language_iff pub inside admissible).mpr ⟨wit, ok⟩))

end CleanArkLib.AssertionR1CS
