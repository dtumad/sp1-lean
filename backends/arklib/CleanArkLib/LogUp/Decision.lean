module

public import CleanArkLib.LogUp.Checked

/-! # Dense verification of arbitrary checked Sumcheck transcripts

The dense verifier takes the degree-bounded messages and the challenges
in order. Even on a rejected transcript it returns the same decision bit
as ArkLib's script with the formal input oracle and final query.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open CPoly Interactive Interaction

variable {F : Type} [FiniteField F] {n : ℕ}

/-- The transcript of the message/challenge rounds. The final query sends
no messages. -/
def rounds (tr : OracleTranscript (Sumcheck.checkedSumcheckProtocolSpec F 5 n)) :
    OracleTranscript (Sumcheck.sumcheckProtocolSpec F 5 n) :=
  (Generic.Transcript.split (Sumcheck.sumcheckProtocolSpec F 5 n)
    (fun _ => OracleProtocolSpec.done) tr).1

/-- Executable verification of an ArkLib transcript from the fixed columns. -/
def Claim.verifyTranscript (q : Claim F n) (t : F)
    (tr : OracleTranscript (Sumcheck.checkedSumcheckProtocolSpec F 5 n)) : Bool :=
  q.verify t (Sumcheck.sumcheckMessages F 5 n (rounds tr))
    (Sumcheck.sumcheckChallenges F 5 n (rounds tr))

private theorem checks_eq (final t : F)
    (tr : OracleTranscript (Sumcheck.sumcheckProtocolSpec F 5 n)) :
    ((List.ofFn fun i => Choreo.VerifierCheck.mk "sum"
      (decide (endpoints (Sumcheck.sumcheckMessages F 5 n tr i) =
        Sumcheck.sumcheckRoundTargets F 5 n t tr i))).all Choreo.VerifierCheck.holds &&
      decide (final = Sumcheck.sumcheckTarget F 5 n t tr)) =
      checks final t (Sumcheck.sumcheckMessages F 5 n tr)
        (Sumcheck.sumcheckChallenges F 5 n tr) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    obtain ⟨g, r, tr⟩ := tr
    rw [List.ofFn_succ, List.all_cons, Bool.and_assoc, checks]
    exact congrArg (fun b => decide (endpoints g = t) && b)
      (ih (Sumcheck.Impl.Representation.evaluate F 5 g r) tr)

private theorem checked_decision (S : Sumcheck.Summand F 5) (E : S.FinalEval)
    (t : F) (x : S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (Sumcheck.checkedSumcheckProtocolSpec F 5 n)) :
    ((Choreo.oracleVerifier (S.checkedSumcheck (grid F) E n)).decisionOn ((t, x), o) tr).isSome =
      checks ((S.poly x o).val.eval (Sumcheck.sumcheckChallenges F 5 n (rounds tr))) t
        (Sumcheck.sumcheckMessages F 5 n (rounds tr))
        (Sumcheck.sumcheckChallenges F 5 n (rounds tr)) := by
  let P := Sumcheck.sumcheckProtocolSpec F 5 n
  have e := Generic.Transcript.append_split P (fun _ => OracleProtocolSpec.done) tr
  generalize Generic.Transcript.split P (fun _ => OracleProtocolSpec.done) tr = parts at e
  obtain ⟨body, ⟨⟩⟩ := parts
  rw [← e, Choreo.oracleVerifier_decisionOn_eq, rounds, Generic.Transcript.split_append,
    S.checkedSumcheck_eq_bind]
  have h := Choreo.eval_bind (S.sumcheck (grid F) n Unit (t, x)) (E.finalCheck Unit)
    o body ⟨⟩
  rw [h]
  have grid_eq : grid F = ![(0 : F), 1] := by funext i; fin_cases i <;> simp [grid]
  simp only [grid_eq, S.eval_sumcheck_checks_boolean, S.eval_sumcheck_out, S.eval_sumcheck_data,
    E.eval_finalCheck, S.eval_poly_fixStmts_fixOracles, List.all_append, List.all_cons,
    List.all_nil, Bool.and_true, apply_ite Option.isSome, Option.isSome_some, Option.isSome_none,
    show ∀ b : Bool, (if b then true else false) = b by decide]
  exact checks_eq _ t body

/-- Every prover transcript yields the same verdict in the checked script
and in the dense verifier. -/
theorem Claim.decisionOn_eq (q : Claim F n) (t : F)
    (tr : OracleTranscript (Sumcheck.checkedSumcheckProtocolSpec F 5 n)) :
    ((Choreo.oracleVerifier (script F n)).decisionOn ((t, ()), q.input) tr).isSome =
      q.verifyTranscript t tr := by
  rw [verifyTranscript, verify, ← eval_input]
  exact checked_decision (Sumcheck.oracleSummand F 5)
    (Sumcheck.Summand.FinalEval.oracleSummand 5) t () q.input tr

end CleanArkLib.LogUp
