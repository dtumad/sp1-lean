module

public import CleanArkLib.Sparse
public import ArkLib.ProofSystem.Spartan.Security

/-! # Spartan on verifier-owned sparse Clean constraints

The verifier fixes the public prefix and the three sparse matrices. Spartan pads
the public and private blocks independently. Projecting an arbitrary padded
witness back to the original coordinates preserves satisfaction in both directions.
The protocol claims use ArkLib's honest support and its fixed-statement game with
private prover coins and uniform challenges.
-/

@[expose] public section

namespace CleanArkLib

open Interactive Interaction PFunctor FreeM OracleComp
open scoped NNReal ENNReal MeasureTheory

variable {F : Type} [Field F] [DecidableEq F] {x : Nat}
variable (rows : List (SparseRow F)) (pub : Fin x → F) (w : Nat)

local notation "sz" => size rows.length x w
local notation "params" => Spartan.PublicParams.forSize sz

/-- Encode the public prefix and the verifier-owned matrices at the protocol's dimensions. -/
noncomputable def spartanStatement :
    R1CS.Statement F (params).toSizeR1CS × (Spartan.matrixOracle F params (params).ℓ_m).Data :=
  (Spartan.embedStatement sz (statement pub),
   Spartan.encodeMatrices (pp := params) (Spartan.embedMatrices sz (matrices rows)))

variable {w}

/-- Even a witness chosen directly in the padded space gives a checked private suffix. -/
theorem spartanStatement_iff (bound : inRange (sz).n rows = true)
    (padded : R1CS.Witness F (params).toSizeR1CS) :
    (spartanStatement rows pub w, padded) ∈ Spartan.r1csRelation F params ↔
      check (w := w) rows pub (Spartan.pullbackWitness sz padded) = true := by
  rw [spartanStatement, Spartan.r1csRelation_encodeMatrices, Spartan.embedding_relation_iff]
  refine Iff.trans ?_ (check_iff (w := w) rows pub (Spartan.pullbackWitness sz padded)).symm
  simp only [ofConstraints?, bound, ↓reduceIte, Option.some.injEq, exists_eq_left']

/-- A checked private suffix extends to a padded witness with the same public statement. -/
theorem spartanStatement_of_check (wit : Fin w → F) (ok : check rows pub wit = true) :
    (spartanStatement rows pub w, (Spartan.embedWitness sz wit)) ∈ Spartan.r1csRelation F params := by
  have bound := ((relation_iff rows pub wit).mp ((check_iff rows pub wit).mp ok)).1
  apply (spartanStatement_iff rows pub bound _).mpr
  exact (congrArg (check (w := w) rows pub) (Spartan.pullback_embedWitness sz wit)).trans ok

/-- Feasibility for the submitted public prefix is invariant under padding. -/
theorem spartan_language_iff (bound : inRange (sz).n rows = true) :
    (∃ wit : Fin w → F, check rows pub wit = true) ↔
      ∃ padded, (spartanStatement rows pub w, padded) ∈ Spartan.r1csRelation F params := by
  constructor
  · rintro ⟨wit, checked⟩
    exact ⟨_, spartanStatement_of_check rows pub wit checked⟩
  · rintro ⟨padded, accepted⟩
    exact ⟨_, (spartanStatement_iff rows pub bound padded).mp accepted⟩

/-- Honest executions accept and agree on the output, for every supported observation. -/
def HonestSpartan (wit : Fin w → F) : Prop :=
  let q := spartanStatement rows pub w
  ∀ obs ∈ support (Choreo.jointRun (Spartan.spartan F params) q.1 q.2 (Spartan.embedWitness sz wit)),
    obs.2.2 = some obs.2.1.1

/-- A satisfying private assignment makes every honest run accept. -/
theorem spartan_perfectCompleteness (wit : Fin w → F) (ok : check rows pub wit = true) :
    HonestSpartan rows pub wit := by
  intro obs seen
  exact (Spartan.spartan_perfectlyComplete F params _ _
    (spartanStatement_of_check rows pub wit ok) obs seen).1

variable (w) [Fintype F] [SampleableType F]

/-- The fixed-statement error bound for a uniform challenge at every round.
The prover chooses its private randomness and strategy. -/
def SpartanBound : Prop :=
  let q := spartanStatement rows pub w
  let protocol := Spartan.spartanProtocolSpec F params
  let draw : StatefulOracle unifSpec (challengeSpec oracleRoles protocol) :=
    .ofStateless ⟨Choreo.uniformDraw protocol⟩
  let verifier := Choreo.oracleVerifier (Spartan.spartan F params)
  ∀ P : OracleTranscript protocol → Type,
    letI : MeasurableSpace (Outcome oracleRoles protocol P
      (OracleVerifier.Output Unit OracleBundle.empty)) := ⊤
    ∀ prover : OracleProverStrategy unifSpec protocol P,
      𝒟[draw.experiment (verifier.run q.1 q.2 prover)]
        {⟨_, _, decision⟩ : Outcome oracleRoles protocol P (OracleVerifier.Output Unit OracleBundle.empty) |
          ∃ out, decision = some out} ≤
      (((4 * (params).ℓ_m + 2 * (params).ℓ_n + 1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)

variable {w}

/-- If the sparse checker rejects every completion of this prefix, ArkLib's
non-adaptive soundness theorem applies to its padded encoding. -/
theorem spartan_falseStatement (bound : inRange (sz).n rows = true)
    (impossible : ∀ wit : Fin w → F, check rows pub wit = false) :
    SpartanBound rows pub w := by
  have bad : spartanStatement rows pub w ∉ (Spartan.r1csRelation F params).language := by
    rw [Set.mem_language_iff, ← spartan_language_iff rows pub bound]
    simp [impossible]
  intro P prover
  have received := (OracleVerifier.nonAdaptiveSoundness_iff ..).mp
    (Spartan.spartan_nonAdaptiveSoundness F params) P (spartanStatement rows pub w) bad prover
  simpa only [Set.mem_univ, and_true] using received

end CleanArkLib
