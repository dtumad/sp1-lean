/-
Authors: Devon Tuma
-/
module

public import CleanArkLib.ChannelBalance
public import CleanArkLib.CommittedCheck
public import ToClean.Air.ChannelSource

/-! # One commitment to heterogeneous Clean channels

One public function reads each ledger from the same message. A failing local check
rejects the message outright. Otherwise one unbalanced channel suffices to bound
acceptance of all channels, even when they share challenge coordinates. The
semantic target may refer to any projection of the message actually opened.
-/

public section

namespace CleanArkLib.CommittedChannels
open Clean.Air.Flat LogUpCircuit OracleComp
open scoped ENNReal

variable {F : Type} [FiniteField F] {I : Type*} {M PP C D S : Type} {d : Nat}
  (s : ChannelSource F I M d) (localOK : M → Prop) (cs : CommitmentScheme PP M C D)
  (rounds : Nat)

/-- A fixed malformed opening fails the local test or has a particular
unbalanced channel. Its error suffices for the whole family, even with a
shared random tape or a different response predicate on each channel. -/
theorem of_channel_bound {R : Type} (draw : ProbComp R) (tests : I → R → Prop)
    {m : M} (bad : ¬ s.Valid localOK m) {error : ℝ≥0∞}
    (single : localOK m → ∀ i, ¬ Balanced (s.read i m) →
      Pr{let r ← draw}[tests i r] ≤ error) :
    Pr{let r ← draw}[localOK m ∧ ∀ i, tests i r] ≤ error := by
  by_cases h : localOK m
  · have broken : ¬ ∀ i, Balanced (s.read i m) := fun all => bad ⟨h, all⟩
    obtain ⟨i, unbalanced⟩ := not_forall.mp broken
    exact (prEvent_mono _ _ _ fun _ passed => passed.2 i).trans (single h i unbalanced)
  · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ passed => h passed.1)).le.trans zero_le

variable [SampleableType F]

/-- The actual honest commit, challenge and opening experiment accepts with
probability one. In particular the same opening passes for every challenge. -/
theorem perfectCompleteness (correct : cs.PerfectlyCorrect) (m : M) (good : s.Valid localOK m) :
    let draw := $ᵗ (Fin rounds → Fin d → F)
    let h := CommittedCheck.honest cs m
    Pr{let o ← CommittedCheck.start cs h >>= CommittedCheck.resume cs h draw}[
      o.verified = true ∧ o.message = m ∧ s.Passes localOK o.message o.challenge] = 1 :=
  CommittedCheck.honest_perfectCompleteness cs _ correct m _ (s.passes_of_valid good)

variable [Fintype F] (B : Nat)

/-- One bad channel suffices. The remaining channels need no independence assumption. -/
theorem fixed_falseAcceptance (bound : ∀ i, s.capacity i - 1 ≤ B) {m : M}
    (bad : ¬ s.Valid localOK m) :
    Pr{let rs ← $ᵗ (Fin rounds → Fin d → F)}[s.Passes localOK m rs] ≤
      ((B : ℝ≥0∞) / Fintype.card F) ^ rounds := by
  refine of_channel_bound s localOK ($ᵗ (Fin rounds → Fin d → F)) (fun i rs =>
    ∀ j, Fingerprint.check (s.read i m) (rs j ∘ s.position i) = 0) bad ?_
  intro _ i unbalanced
  have nz := mt (Fingerprint.polynomial_eq_zero_iff _).mp unbalanced
  simpa only [Fingerprint.check_eq_eval] using repeatedChannelBound
    (s.position i) (s.position i).injective nz (bound i) rounds

/-- Adaptive openings are charged to the replay of this prover from its own
commitment. The target concerns the specific message authenticated in that run. -/
theorem falseAcceptance_le [DecidableEq M] (bound : ∀ i, s.capacity i - 1 ≤ B)
    (target : M → Prop) (realizes : ∀ m, s.Valid localOK m → target m)
    (a : CommittedCheck.Prover PP M C D S (Fin rounds → Fin d → F)) :
    let draw := $ᵗ (Fin rounds → Fin d → F)
    let p := CommittedCheck.falseAcceptance cs a draw target (s.Passes localOK)
    p.toReal ≤ (((B : ℝ≥0∞) / Fintype.card F) ^ rounds).toReal +
      Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a draw)).toReal :=
  CommittedCheck.falseAcceptance_le cs a _ _ _
    (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by exact_mod_cast Fintype.card_ne_zero)))
    (fun m bad => fixed_falseAcceptance s localOK rounds B bound (mt (realizes m) bad))

/-- With the entire message disclosed before the challenges there is no binding loss. -/
theorem disclose_falseAcceptance [DecidableEq M] (bound : ∀ i, s.capacity i - 1 ≤ B)
    (target : M → Prop) (realizes : ∀ m, s.Valid localOK m → target m)
    (a : CommittedCheck.Prover Unit M M Unit S (Fin rounds → Fin d → F)) :
    let draw := $ᵗ (Fin rounds → Fin d → F)
    CommittedCheck.falseAcceptance (CommittedCheck.disclose M) a draw target (s.Passes localOK) ≤
      ((B : ℝ≥0∞) / Fintype.card F) ^ rounds := by
  intro draw
  have finite : ((B : ℝ≥0∞) / Fintype.card F) ^ rounds ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by exact_mod_cast Fintype.card_ne_zero))
  have prob : CommittedCheck.falseAcceptance (CommittedCheck.disclose M) a draw
      target (s.Passes localOK) ≠ ∞ := prEvent_ne_top _
  rw [← ENNReal.toReal_le_toReal prob finite]
  simpa only [CommittedCheck.disclose_binding, ENNReal.toReal_zero, Real.sqrt_zero, add_zero] using
    falseAcceptance_le s localOK (CommittedCheck.disclose M) rounds B bound target realizes a

end CleanArkLib.CommittedChannels
