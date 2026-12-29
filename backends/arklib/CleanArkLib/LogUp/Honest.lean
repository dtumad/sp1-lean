module

public import CleanArkLib.LogUp.Experiment
import CleanArkLib.LogUp.Projection

/-! # The dense honest prover as an ArkLib strategy

One round sends the degree-bounded coefficient message computed from
adjacent pairs, waits for a challenge, then resumes on folded columns.
The resulting strategy equals the honest projection of checked Sumcheck
itself, including its ordering of messages and challenges.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open Clean.Air.Flat.LogUpCircuit Interactive Interaction OracleComp
open scoped ENNReal ProbabilityTheory

variable {F : Type} [FiniteField F] {w k n : ℕ}

/-- The honest strategy has no private output beyond the unit witness. -/
abbrev Strategy (F : Type) [FiniteField F] (n : ℕ) :=
  OracleProverStrategy unifSpec (moves F n)
    (fun _ => OracleVerifier.Output Unit OracleBundle.empty × Unit)

/-- Send one message, then wait for the corresponding challenge. -/
def send (g : Message F) (next : F → Strategy F n) : Strategy F (n + 1) :=
  pure ⟨g, pure fun r => next r⟩

/-- The dense prover receives no challenge tape. Each layer only sees the
challenges sampled at earlier layers. -/
def Claim.strategy : {m : ℕ} → Claim F m → Strategy F m
  | 0, _ => pure (((), ()), ())
  | _ + 1, q => send q.roundMessage (fun r => (q.fold r).strategy)

private theorem checked_step (S : Sumcheck.Summand F 5) (E : S.FinalEval)
    (t : F) (x : S.Stmt (n + 1)) (o : (S.Oracle (n + 1)).Data) :
    Choreo.oracleProver (S.checkedSumcheck (grid F) E (n + 1)) (t, x) o () =
      let g := Sumcheck.roundMessage 5 (grid F) (S.poly x o)
      send g fun r => Choreo.oracleProver (S.checkedSumcheck (grid F) E n)
        (g.val.evalHorner r, S.fixStmt r x) ((S.fixOracle r).f o) () := by
  simp only [Choreo.oracleProver, S.checkedSumcheck_eq_bind, S.sumcheck_succ, Sumcheck.Summand.round,
    Choreo.bind, Choreo.bindPath, Choreo.check, Choreo.toProverStrategy,
    pure_bind, prover_mapBundle_bindPath]
  rfl

/-- The dense strategy and the projection are equal as strategies, so
the implementation works with the unmodified ArkLib protocol. -/
theorem Claim.oracleProver_eq (q : Claim F n) (t : F) :
    Choreo.oracleProver (script F n) (t, ()) q.input () = q.strategy := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have h := checked_step (Sumcheck.oracleSummand F 5)
      (Sumcheck.Summand.FinalEval.oracleSummand 5) (n := n) t () q.input
    rw [strategy, roundMessage_eq]
    refine h.trans (congrArg (send _) (funext fun r => ?_))
    have next := ih (q.fold r) ((Sumcheck.roundMessage 5 (grid F) q.input).val.evalHorner r)
    rw [input_fold] at next
    exact next

/-- The real-time prover instantiated by the dense algorithm. -/
def Claim.densePlay (q : Claim F n) : Play F n Unit where
  Output _ := OracleVerifier.Output Unit OracleBundle.empty × Unit
  prover := q.strategy
  next _ _ := ()

/-- Running the honest strategy does not require the formal polynomial
oracle in the implementation. -/
theorem Claim.densePlay_eq (q : Claim F n) : q.densePlay = q.honestPlay := by
  rw [densePlay, honestPlay, oracleProver_eq]

variable [SampleableType F]

/-- The full dense protocol, including the honest helper, uses the same
challenges as the checked protocol. -/
def denseHonest (room : k ≤ 2 ^ n) (x : Input w k F) : Stage F w n Unit Unit :=
  denseStage (fun _ r => pure ((columns room x r).honest, ())) (fun _ q => q.densePlay)

/-- Repeated dense honest proving and verification have perfect completeness. -/
theorem dense_perfect (room : k ≤ 2 ^ n) {x : Input w k F} (balanced : Balanced x) (m : ℕ) :
    Pr{let out ← consecutive ((denseHonest room x).trial room x) m ()}[out.1] = 1 := by
  simp only [denseHonest, denseStage_eq, Claim.densePlay_eq]
  exact checked_perfect room balanced m

end CleanArkLib.LogUp
