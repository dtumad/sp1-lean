/-
Authors: Devon Tuma
-/
module

public import CleanArkLib.Assertion
public import CleanArkLib.Spartan

/-! # Spartan's interactive protocol for a Clean assertion

The verifier compiles the assertion once, fixes a public prefix, and runs ArkLib's
Spartan reduction on the resulting matrices. The source semantics give both the
honest witness and the false-statement bound. -/

@[expose] public section

open Clean

namespace CleanArkLib.AssertionR1CS
open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ENNReal ProbabilityTheory

variable {F : Type} [FiniteField F] {I : TypeMap} [ProvableType I] {c : FormalAssertion F I}
variable (system : AssertionR1CS c) {x : Nat} (inside : x ≤ ProvableType.size I)
local notation "w" => system.signals - (x + 1)
local notation "sz" => CleanArkLib.size system.rows.length x w

/-- The typed source language at this public prefix is exactly Spartan's input language. -/
theorem spartan_language_iff (pub : Fin x → F)
    (admissible : ∀ value, assertionPrefix value inside = pub → c.Assumptions value) :
    (∃ value, assertionPrefix value inside = pub ∧ c.Spec value) ↔
      spartanStatement system.rows pub w ∈ (Spartan.WitnessAttachment.relIn (R := F) sz).language := by
  exact (system.language_iff pub inside admissible).trans
    ((exists_congr fun wit => (spartanStatement_iff system.rows pub (system.inRange x) wit).symm).trans
      (Set.mem_language_iff (Spartan.WitnessAttachment.relIn (R := F) sz) (spartanStatement system.rows pub w)).symm)

variable [SampleableType F] {ι σ : Type} (oSpec : OracleSpec.{0,0} ι)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

local instance : ∀ i, OracleInterface (R1CS.OracleStatement F sz i) :=
  Spartan.WitnessAttachment.sourceOracleInterface sz
local notation "protocol" => Spartan.oracleReduction (R := F) sz oSpec
local notation "params" => Spartan.PublicParams.forSize sz

/-- Every satisfying typed input provides an honest Spartan witness with acceptance
probability one. Only its chosen prefix is passed as the public statement. -/
theorem perfectCompleteness (value : I F) (assumptions : c.Assumptions value) (spec : c.Spec value) :
    ∃ wit : Fin w → F,
      runProbability oSpec init impl (protocol).toReduction (spartanStatement system.rows (assertionPrefix value inside) w)
        wit (fun claimed out verified => (verified, out) ∈ Spartan.Terminal.relOut params ∧ claimed = verified) = 1 := by
  obtain ⟨out, _, length, ok⟩ := system.check_of_spec value x inside assumptions spec
  have existsWit : ∃ wit : Fin w → F, check system.rows (assertionPrefix value inside) wit = true := by
    rw [← length]
    exact ⟨_, ok⟩
  obtain ⟨wit, checked⟩ := existsWit
  exact ⟨wit, spartan_perfectCompleteness system.rows _ oSpec init impl wit checked⟩

/-- When no typed input with this public prefix satisfies the assertion, every prover
is subject to ArkLib's Spartan error for the compiled matrix dimensions. -/
theorem falseAcceptance [Fintype F] (pub : Fin x → F)
    (admissible : ∀ value, assertionPrefix value inside = pub → c.Assumptions value)
    (impossible : ¬ ∃ value, assertionPrefix value inside = pub ∧ c.Spec value)
    {Aux : Type} (aux : Aux) (prover : Prover oSpec _ Aux _ Unit (Spartan.pSpec (R := F) sz)) :
    runProbability oSpec init impl (Reduction.mk prover (protocol).verifier.toVerifier)
      (spartanStatement system.rows pub w) aux (fun _ out verified => (verified, out) ∈ Spartan.Terminal.relOut params) ≤
      Spartan.totalError (params).ℓ_m (params).ℓ_n (Fintype.card F) := by
  apply spartan_falseStatement system.rows pub oSpec init impl (system.inRange x) _ aux prover
  intro wit
  exact Bool.eq_false_iff.mpr (fun ok => impossible ((system.language_iff pub inside admissible).mpr ⟨wit, ok⟩))

end CleanArkLib.AssertionR1CS
