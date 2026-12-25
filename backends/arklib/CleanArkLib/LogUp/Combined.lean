module

public import CleanArkLib.LogUp.Protocol
public import CleanArkLib.CommittedChannels

/-! # A committed channel scan followed by one interactive ledger

One opening determines the local checks, every channel in a scan and one
further signed ledger. The verifier checks the opening and scan before it
draws any of the interactive challenges. Private state can retain the
whole opening history. Binding is charged only once, to a replay of the
opening phase, and is unnecessary under full disclosure.
-/

@[expose] public section

namespace CleanArkLib.LogUp.Combined
open Clean.Air.Flat LogUpCircuit CommittedCheck OracleComp
open scoped ENNReal ProbabilityTheory

variable {PP M C D R S T U : Type}

/-- The ordinary commitment prover with an additional private output at
opening time. This output can include all past public and private data. -/
structure Opening (PP M C D S T R : Type) where
  commit : PP → ProbComp (C × S)
  answer : PP → C → S → R → ProbComp ((M × D) × T)

/-- The prefix visible to the binding reduction. -/
def Opening.erase (a : Opening PP M C D S T R) : Prover PP M C D S R where
  commit := a.commit
  answer pp c s r := Prod.fst <$> a.answer pp c s r

/-- Commit honestly and keep the original opening until the challenge. -/
def Opening.honest (cs : CommitmentScheme PP M C D) (m : M) : Opening PP M C D D Unit R where
  commit pp := cs.commit pp m
  answer _ _ d _ := pure ((m, d), ())

theorem Opening.erase_honest (cs : CommitmentScheme PP M C D) (m : M) :
    (Opening.honest (R := R) cs m).erase = CommittedCheck.honest cs m := by
  simp [erase, Opening.honest, CommittedCheck.honest]

variable (cs : CommitmentScheme PP M C D)

/-- The verified opening and the next private state, sampled together. -/
def prefixRun (a : Opening PP M C D S T R) (draw : ProbComp R) :
    ProbComp (Response R M D × T) := do
  let (pp, c, s) ← start cs a.erase
  let r ← draw
  let ((m, d), t) ← a.answer pp c s r
  pure (⟨r, m, d, cs.verify pp m c d⟩, t)

/-- Forgetting the continuation state gives exactly the ordinary commitment
experiment, even when the opening depends on the entire scan challenge. -/
theorem prefixRun_fst (a : Opening PP M C D S T R) (draw : ProbComp R) :
    Prod.fst <$> prefixRun cs a draw = start cs a.erase >>= resume cs a.erase draw := by
  simp only [prefixRun, _root_.map_bind, map_pure]
  refine bind_congr ?_
  rintro ⟨pp, c, s⟩
  simp only [resume, Opening.erase, bind_map_left]

variable {F : Type} [FiniteField F] {I : Type*} {d rounds w k n : ℕ}
  (source : ChannelSource F I M d) (localOK : M → Prop)

/-- The ideal predicate holds for the message actually opened. The extra
ledger may be much larger than any member of the family being scanned. -/
def Valid (x : M → Input w k F) (m : M) : Prop :=
  source.Valid localOK m ∧ Balanced (x m)

variable [SampleableType F]
  (a : Opening PP M C D S T (Fin rounds → Fin d → F))
  (gate : M → (Fin rounds → Fin d → F) → Bool)
  (x : M → Input w k F) (room : k ≤ 2 ^ n)
  (stage : M → Stage F w n T U) (trials : ℕ)

/-- A failed opening or failed scan stops before any more draws. Each
successful opening uses fresh interactive challenges and its own state. -/
def finish (o : Response (Fin rounds → Fin d → F) M D × T) : ProbComp (M × Bool) :=
  if o.1.verified && gate o.1.message o.1.challenge then
    (fun z => (o.1.message, z.1)) <$>
      consecutive ((stage o.1.message).trial room (x o.1.message)) trials o.2
  else pure (o.1.message, false)

/-- Commit once, scan, open, and run the interactive stage on the same data. -/
def run : ProbComp (M × Bool) :=
  prefixRun cs a ($ᵗ (Fin rounds → Fin d → F)) >>= finish gate x room stage trials

variable (gate_ok : ∀ m r, gate m r = true ↔ source.Passes localOK m r)

include gate_ok in
/-- Perfect completeness passes through the opening and the scan to the
interactive stage, keeping the exact original message in the result. -/
theorem perfectCompleteness (correct : cs.PerfectlyCorrect) (m : M)
    (good : Valid source localOK x m) (honestStage : M → Stage F w n Unit U)
    (complete : Pr{let out ← consecutive ((honestStage m).trial room (x m)) trials ()}[out.1] = 1) :
    Pr{let out ← run cs (Opening.honest cs m) gate x room honestStage trials}[
      out.1 = m ∧ out.2] = 1 := by
  let h := Opening.honest (R := Fin rounds → Fin d → F) cs m
  let draw := $ᵗ (Fin rounds → Fin d → F)
  have pre : Pr{let o ← prefixRun cs h draw}[o.1.verified ∧ o.1.message = m ∧
      source.Passes localOK o.1.message o.1.challenge] = 1 := by
    have bound := CommittedChannels.perfectCompleteness source localOK cs rounds correct m good.1
    dsimp only at bound
    rw [← Opening.erase_honest, ← prefixRun_fst, prEvent_map] at bound
    exact bound
  refine le_antisymm (prEvent_le_one _) ?_
  conv => lhs; rw [← one_mul (1 : ℝ≥0∞)]
  refine mul_le_prEvent_bind_of_forall _ _ _ _ pre.ge ?_
  rintro ⟨o, t⟩ ⟨verified, same, pass⟩
  change o.verified = true at verified
  change o.message = m at same
  have ok := (gate_ok _ _).mpr pass
  simp only [finish, verified, ok, Bool.true_and, ↓reduceIte, prEvent_map]
  simpa only [same, true_and] using complete.ge

variable [Fintype F] (target : M → Prop)
  (realizes : ∀ m, Valid source localOK x m → target m)
  (bound : ∀ m u q, ¬ q.Valid → Pr{let out ← (stage m).finish u q}[out.1] ≤
    ((5 * n : ℕ) : ℝ≥0∞) / Fintype.card F)

include gate_ok realizes bound in
/-- Split at the authenticated scan. If that prefix did not already
accept an invalid scan, a bad accepted opening has an unbalanced extra
ledger. The next error bound then applies for every private state. -/
theorem falseAcceptance_split :
    Pr{let out ← run cs a gate x room stage trials}[out.2 ∧ ¬ target out.1] ≤
      CommittedCheck.falseAcceptance cs a.erase ($ᵗ (Fin rounds → Fin d → F))
        (source.Valid localOK) (source.Passes localOK) +
      (((2 * k + 6 * n : ℕ) : ℝ≥0∞) / Fintype.card F) ^ trials := by
  rw [run, CommittedCheck.falseAcceptance, ← prefixRun_fst, prEvent_map]
  refine prEvent_bind_le_prEvent_add _ _ _ _ ?_
  rintro ⟨o, t⟩ h
  dsimp only [finish]
  split
  next passed =>
    rw [prEvent_map]
    by_cases ok : target o.message
    · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ r => r.2 ok)).le.trans zero_le
    obtain ⟨verified, check⟩ := (Bool.and_eq_true _ _).mp passed
    have valid : source.Valid localOK o.message := by
      by_contra bad
      exact h ⟨verified, bad, (gate_ok _ _).mp check⟩
    have broken : ¬ Balanced (x o.message) := fun hb => ok (realizes _ ⟨valid, hb⟩)
    exact (prEvent_mono _ _ _ (fun _ r => r.1)).trans
      ((stage o.message).false_acceptance room broken (bound _) trials t)
  next => simp

variable (B : ℕ) (capacity : ∀ i, source.capacity i - 1 ≤ B)

include gate_ok realizes bound capacity in
/-- The errors add, with one square-root binding term for the one commitment.
The adversary in that term only restarts the scan and opening phase. -/
theorem falseAcceptance_le [DecidableEq M] :
    let draw := $ᵗ (Fin rounds → Fin d → F)
    let p := Pr{let out ← run cs a gate x room stage trials}[out.2 ∧ ¬ target out.1]
    p.toReal ≤ (((B : ℝ≥0∞) / Fintype.card F) ^ rounds).toReal +
      ((((2 * k + 6 * n : ℕ) : ℝ≥0∞) / Fintype.card F) ^ trials).toReal +
      Real.sqrt (cs.bindingAdvantage (bindingProver cs a.erase draw)).toReal := by
  let draw := $ᵗ (Fin rounds → Fin d → F)
  have scan := CommittedChannels.falseAcceptance_le source localOK cs rounds B capacity
    (source.Valid localOK) (fun _ h => h) a.erase
  have finite : CommittedCheck.falseAcceptance cs a.erase draw (source.Valid localOK)
      (source.Passes localOK) ≠ ∞ := prEvent_ne_top _
  have tail : (((2 * k + 6 * n : ℕ) : ℝ≥0∞) / Fintype.card F) ^ trials ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (by exact_mod_cast Fintype.card_ne_zero))
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite, tail⟩)
    (falseAcceptance_split cs source localOK a gate x room stage trials gate_ok
      target realizes bound)).trans ?_
  rw [ENNReal.toReal_add finite tail, add_right_comm]
  exact add_le_add scan le_rfl

include gate_ok realizes bound capacity in
/-- Full disclosure binds the entire installation before the scan challenge.
No cryptographic assumption or binding loss is needed. -/
theorem disclose_falseAcceptance [DecidableEq M]
    (a' : Opening Unit M M Unit S T (Fin rounds → Fin d → F)) :
    Pr{let out ← run (disclose M) a' gate x room stage trials}[out.2 ∧ ¬ target out.1] ≤
      ((B : ℝ≥0∞) / Fintype.card F) ^ rounds +
      (((2 * k + 6 * n : ℕ) : ℝ≥0∞) / Fintype.card F) ^ trials :=
  (falseAcceptance_split (disclose M) source localOK a' gate x room stage trials gate_ok
    target realizes bound).trans (add_le_add
      (CommittedChannels.disclose_falseAcceptance source localOK rounds B capacity
        (source.Valid localOK) (fun _ h => h) a'.erase) le_rfl)

end CleanArkLib.LogUp.Combined
