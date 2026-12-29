module

public import CleanArkLib.LogUp.Interactive
public import CleanArkLib.LogUp.Decision

/-! # The executable interactive experiment

The dense implementation uses the same message and challenge protocol as
ArkLib. Its decision can be substituted inside the exact probabilistic
program, including the state returned to the next trial.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open Interactive Interaction OracleComp
open scoped ENNReal ProbabilityTheory

variable {F S T : Type} [FiniteField F] [SampleableType F] {w k n : ℕ}

/-- Run the same interaction with the dense verifier. The formal
coefficient expansion of the input oracle is absent from this code. -/
def Play.denseRun (p : Play F n S) (q : Claim F n) : ProbComp (Bool × S) :=
  (challenges F n).experiment do
    let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run (moves F n)
      (p.prover.simulate (QueryImpl.ofLift unifSpec
        (OracleComp (unifSpec + challengeSpec oracleRoles (moves F n)))))
      (sampler oracleRoles (moves F n) (QueryImpl.ofLift (challengeSpec oracleRoles (moves F n))
        (OracleComp (unifSpec + challengeSpec oracleRoles (moves F n)))))
    pure (q.verifyTranscript 0 tr, p.next tr out)

/-- Replacing ArkLib's oracle verifier by the dense verifier preserves the
whole experiment, including the transcript-dependent private output. -/
theorem Play.denseRun_eq (p : Play F n S) (q : Claim F n) :
    p.denseRun q = p.run q := by
  rw [run, ← StatefulOracle.experiment_map,
    OracleVerifier.run_eq (Choreo.oracleVerifier (script F n)) (0, ()) q.input p.prover,
    _root_.map_bind]
  unfold denseRun QueryImpl.ofLift
  congr 1
  refine bind_congr ?_
  rintro ⟨tr, out, _⟩
  rw [map_pure]
  exact congrArg (fun b => pure (b, p.next tr out)) (q.decisionOn_eq 0 tr).symm

/-- Use the dense verifier for every statement selected in a trial. -/
def denseStage (helper : S → (Fin (w + 1) → F) → ProbComp (Column F n × T))
    (play : T → Claim F n → Play F n S) : Stage F w n S T where
  auxiliary := helper
  finish t q := (play t q).denseRun q

/-- Rewriting the stage transfers the repeated protocol's soundness bound
to the executable implementation without any change to the error. -/
theorem denseStage_eq (helper : S → (Fin (w + 1) → F) → ProbComp (Column F n × T))
    (play : T → Claim F n → Play F n S) :
    denseStage helper play = checkedStage helper play := by
  simp only [denseStage, checkedStage, Play.denseRun_eq]

end CleanArkLib.LogUp
