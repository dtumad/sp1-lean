module

public import CleanArkLib.LogUp.CombinedScan
public import CleanArkLib.LogUp.Honest

/-! # A committed scan with a dense checked Sumcheck continuation

The verifier and honest prover operate on dense columns. The stage uses
the same interaction as ArkLib's projected script. Neither the binding
adversary nor the scan verifier needs to know the later challenges.
-/

@[expose] public section

namespace CleanArkLib.LogUp.Combined
open Clean.Air.Flat LogUpCircuit CommittedCheck Interactive Interaction OracleComp
open scoped ENNReal ProbabilityTheory

variable {F : Type} [FiniteField F] {w k n d rounds : ℕ}

/-- Round transcript in ArkLib's alternating message/challenge order. -/
def roundsOfMessages : {m : ℕ} → (Fin m → Message F) → (Fin m → F) →
    OracleTranscript (Sumcheck.sumcheckProtocolSpec F 5 m)
  | 0, _, _ => ⟨⟩
  | _ + 1, g, r => ⟨g 0, r 0, roundsOfMessages (g ∘ Fin.succ) (r ∘ Fin.succ)⟩

private theorem pairs_eq (g : Fin n → Message F) (r : Fin n → F) :
    Sumcheck.sumcheckMessages F 5 n (roundsOfMessages g r) = g ∧
    Sumcheck.sumcheckChallenges F 5 n (roundsOfMessages g r) = r := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨hg, hr⟩ := ih (g ∘ Fin.succ) (r ∘ Fin.succ)
    simp only [roundsOfMessages, Sumcheck.sumcheckMessages, Sumcheck.sumcheckChallenges, hg, hr]
    exact ⟨Fin.cons_self_tail g, Fin.cons_self_tail r⟩

/-- Interleave each coefficient message with its challenge. The final check
has no message. -/
def Proof.transcript (p : Proof F n) (r : Fin n → F) : OracleTranscript (moves F n) :=
  Generic.Transcript.append (Sumcheck.sumcheckProtocolSpec F 5 n)
    (fun _ => OracleProtocolSpec.done) (roundsOfMessages p.messages r) ⟨⟩

/-- Replaying the messages preserves ArkLib's decision for all transcripts. -/
theorem Proof.decisionOn_eq (p : Proof F n) (q : Claim F n) (r : Fin n → F) :
    ((Choreo.oracleVerifier (script F n)).decisionOn ((0, ()), q.input) (p.transcript r)).isSome =
      q.verify 0 p.messages r := by
  obtain ⟨hg, hr⟩ := pairs_eq p.messages r
  rw [Claim.decisionOn_eq, Claim.verifyTranscript, transcript, rounds, Generic.Transcript.split_append]
  rw [hg, hr]

variable {PP M C D S T U : Type} {I : Type*} (cs : CommitmentScheme PP M C D)
  (source : ChannelSource F I M d) (localOK : M → Prop)
  (gate : M → (Fin rounds → Fin d → F) → Bool)
  (x : M → Input w k F) (room : k ≤ 2 ^ n) (trials : ℕ)
  (gate_ok : ∀ m r, gate m r = true ↔ source.Passes localOK m r)

include gate_ok in
/-- Replaying an arbitrary opening demands all three checks on the same
message, including the checked Sumcheck verdict on each transcript. -/
theorem check_iff_decisionOn (pp : PP) (c : C) (m : M) (opening : D)
    (rs : Fin rounds → Fin d → F) (tapes : Fin trials → Tape F w n)
    (proofs : Fin trials → Proof F n) :
    check cs pp c m opening gate rs x room tapes proofs = true ↔
      cs.verify pp m c opening ∧ source.Passes localOK m rs ∧
      ∀ i, let q := statement room (x m) (tapes i) (proofs i)
           ((Choreo.oracleVerifier (script F n)).decisionOn ((0, ()), q.input)
             ((proofs i).transcript (tapes i).coins)).isSome = true := by
  rw [check_iff cs pp c m opening gate rs x room tapes proofs source localOK gate_ok]
  simp only [Proof.decisionOn_eq]

variable [SampleableType F]

include gate_ok in
/-- The dense honest strategy and valid signed ledgers always pass. -/
theorem dense_perfectCompleteness (correct : cs.PerfectlyCorrect) (m : M)
    (good : Valid source localOK x m) :
    Pr{let out ← run cs (Opening.honest cs m) gate x room (fun y => denseHonest room (x y)) trials}[out.1 = m ∧ out.2] = 1 :=
  perfectCompleteness cs source localOK gate x room trials gate_ok correct m good _
    (dense_perfect room good.2 trials)

variable [Fintype F]
  (helper : M → T → (Fin (w + 1) → F) → ProbComp (Column F n × U))
  (play : M → U → Claim F n → Play F n T)
  (target : M → Prop) (realizes : ∀ m, Valid source localOK x m → target m)
  (B : ℕ) (capacity : ∀ i, source.capacity i - 1 ≤ B)

private theorem dense_bound (m : M) (u : U) (q : Claim F n) (bad : ¬ q.Valid) :
    Pr{let out ← (denseStage (helper m) (play m)).finish u q}[out.1] ≤
      ((5 * n : ℕ) : ℝ≥0∞) / Fintype.card F := by
  rw [denseStage_eq]
  exact (play m u q).run_le q bad

include gate_ok realizes capacity in
/-- Two statistical errors and the binding loss of the prefix. The
adversary may adapt its opening to every scan challenge and its later
messages to all the previous trials. -/
theorem dense_falseAcceptance_le [DecidableEq M]
    (a : Opening PP M C D S T (Fin rounds → Fin d → F)) :
    let draw := $ᵗ (Fin rounds → Fin d → F)
    let p := Pr{let out ← run cs a gate x room (fun m => denseStage (helper m) (play m)) trials}[out.2 ∧ ¬ target out.1]
    p.toReal ≤ (((B : ℝ≥0∞) / Fintype.card F) ^ rounds).toReal +
      ((((2 * k + 6 * n : ℕ) : ℝ≥0∞) / Fintype.card F) ^ trials).toReal +
      Real.sqrt (cs.bindingAdvantage (bindingProver cs a.erase draw)).toReal :=
  falseAcceptance_le cs source localOK a gate x room _ trials gate_ok target realizes
    (dense_bound helper play) B capacity

include gate_ok realizes capacity in
/-- Full disclosure yields a bound against every strategy solely in terms
of public dimensions, round counts and field size. -/
theorem dense_disclose_falseAcceptance [DecidableEq M]
    (a : Opening Unit M M Unit S T (Fin rounds → Fin d → F)) :
    Pr{let out ← run (disclose M) a gate x room (fun m => denseStage (helper m) (play m)) trials}[out.2 ∧ ¬ target out.1] ≤
      ((B : ℝ≥0∞) / Fintype.card F) ^ rounds +
      (((2 * k + 6 * n : ℕ) : ℝ≥0∞) / Fintype.card F) ^ trials :=
  disclose_falseAcceptance source localOK gate x room _ trials gate_ok target realizes
    (dense_bound helper play) B capacity a

end CleanArkLib.LogUp.Combined
