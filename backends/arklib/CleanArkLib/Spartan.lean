module

public import CleanArkLib.Sparse
public import ArkLib.ProofSystem.Spartan.Basic
public import ArkLib.OracleReduction.Security.UnboundedExtraction

/-! # Spartan's polynomial IOP for verifier-owned Clean constraints

The public prefix is fixed before the prover. The matrices are determined by the
in-range Clean triples. The honest protocol accepts any satisfying assignment with
probability one. If no private assignment completes that prefix, every prover succeeds
with probability at most the upstream Spartan error in the oracle model.
-/

@[expose] public section

namespace CleanArkLib
open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ENNReal ProbabilityTheory

variable {F : Type} [Field F] [DecidableEq F] {x w : Nat}
variable (rows : List (SparseRow F)) (pub : Fin x → F)

local notation "sz" => size rows.length x w

/-- The two verifier-owned inputs to Spartan, including the constant-one wire. -/
def spartanStatement (w : Nat) : R1CS.Statement F (size rows.length x w) ×
    ((i : R1CS.MatrixIdx) → R1CS.OracleStatement F (size rows.length x w) i) :=
  (statement pub, matrices rows)

/-- A witness for this Spartan input is exactly a private completion accepted by
the executable sparse Clean checker. Index bounds are verified during setup. -/
theorem spartanStatement_iff (bound : inRange (sz).n rows = true) (wit : Fin w → F) :
    (spartanStatement rows pub w, wit) ∈ Spartan.WitnessAttachment.relIn sz ↔
      check rows pub wit = true := by
  rw [check_iff]
  simp only [ofConstraints?, bound, ↓reduceIte, Option.some.injEq, exists_eq_left']
  rfl

variable [Fintype F] [SampleableType F] {ι σ : Type} (oSpec : OracleSpec.{0, 0} ι)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

local instance : ∀ i, OracleInterface (R1CS.OracleStatement F sz i) :=
  Spartan.WitnessAttachment.sourceOracleInterface sz

local notation "protocol" => Spartan.oracleReduction (R := F) sz oSpec
local notation "params" => Spartan.PublicParams.forSize sz
/-- Probability of an output event in the upstream reduction game with fresh
uniform challenges and the supplied ambient oracle implementation. -/
noncomputable def runProbability {n : Nat} {spec : ProtocolSpec n} [∀ i, SampleableType (spec.Challenge i)]
    {S W T V : Type} (r : Reduction oSpec S W T V spec) (s : S) (witness : W) (event : T → V → T → Prop) : ℝ≥0∞ :=
  let pImpl : QueryImpl (oSpec + [spec.Challenge]ₒ) (StateT σ ProbComp) := impl.addLift challengeQueryImpl
  Pr{let ⟨⟨_, (claimed, out)⟩, verified⟩ ← OptionT.mk do
      (simulateQ pImpl (r.run s witness).run).run' (← init)}[event claimed out verified]

omit [Fintype F] in
/-- Run ArkLib's honest prover and verifier on a checked Clean witness. -/
theorem spartan_perfectCompleteness (wit : Fin w → F) (ok : check rows pub wit = true) :
    runProbability oSpec init impl (protocol).toReduction (spartanStatement rows pub w) wit
      (fun claimed out verified => (verified, out) ∈ Spartan.Terminal.relOut params ∧ claimed = verified) = 1 := by
  have bound := ((relation_iff rows pub wit).mp ((check_iff rows pub wit).mp ok)).1
  have valid := (spartanStatement_iff rows pub bound wit).mpr ok
  exact (Reduction.perfectCompleteness_eq_prob_one init impl).mp
    (Spartan.perfectCompleteness (R := F) sz oSpec init impl) _ _ valid

/-- Every adversarial prover of an unsatisfiable Clean input faces ArkLib's Spartan
knowledge-error bound, for the exact public input and verifier matrices. -/
theorem spartan_falseStatement (bound : inRange (sz).n rows = true)
    (impossible : ∀ wit : Fin w → F, check rows pub wit = false) {Aux : Type} (aux : Aux)
    (prover : Prover oSpec _ Aux _ Unit (Spartan.pSpec (R := F) sz)) :
    runProbability oSpec init impl (Reduction.mk prover (protocol).verifier.toVerifier)
      (spartanStatement rows pub w) aux (fun _ out verified => (verified, out) ∈ Spartan.Terminal.relOut params) ≤
      Spartan.totalError (params).ℓ_m (params).ℓ_n (Fintype.card F) := by
  have bad : spartanStatement rows pub w ∉ (Spartan.WitnessAttachment.relIn sz).language := by
    rw [Set.not_mem_language_iff]
    intro wit satisfied
    exact Bool.noConfusion (((spartanStatement_iff rows pub bound wit).mp satisfied).symm.trans (impossible wit))
  exact Verifier.relationSoundness_of_knowledgeSoundnessWith init impl
    (Spartan.knowledgeSoundnessWith_straightlineExtractor (R := F) sz oSpec init impl) Aux _ bad aux prover

end CleanArkLib
