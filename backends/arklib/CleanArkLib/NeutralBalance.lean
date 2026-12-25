/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.NeutralScan
public import CleanArkLib.CommittedChannels

/-! # Soundness of fixed-length masked channel scans

A public bound on the number of retained sites must hold on every locally
accepted assignment, even before checking the channel equations. Repeated
challenges are independent. The coordinates within each round may be shared
between channels. Selector bits must be fixed by the opening.
-/

public section

namespace CleanArkLib.NeutralBalance
open Clean Clean.Air.Flat LogUpCircuit Fingerprint Fingerprint.Neutral OracleComp
open scoped ENNReal

variable {F : Type} [FiniteField F] {w n : Nat}
variable (x : Input w n F) (s : Finset (Fin n)) (e : Fin n → F)

/-- One fixed ledger, embedded into the shared challenge of any wider registry. -/
theorem scan_bound [Fintype F] [SampleableType F] {d degreeBound : Nat}
    (f : Fin (w+1) → Fin d) (inj : Function.Injective f)
    (bits : ∀ i, e i = if i ∈ s then 1 else 0)
    (off : ∀ i ∉ s, x.2[i] = 0) (bad : ¬ Balanced x)
    (bound : s.card - 1 ≤ degreeBound) (rounds : Nat) :
    Pr{let rs ← $ᵗ (Fin rounds → Fin d → F)}[∀ j, scan x e (rs j ∘ f) = 0] ≤
      ((degreeBound : ℝ≥0∞) / Fintype.card F) ^ rounds := by
  have nz := mt (MvPolynomial.rename_eq_zero_iff_of_injective (kept x s) inj).mp
    (mt (kept_iff x s off).mp bad)
  have deg := (MvPolynomial.totalDegree_rename_le f (kept x s)).trans ((degree x s).trans bound)
  simpa only [MvPolynomial.eval_rename, scan_eval x s e bits off] using
    repeatedPolynomialBound nz deg rounds

theorem flagged_sound [Fintype F] [SampleableType F] {d degreeBound : Nat}
    (f : Fin (w+1) → Fin d) (inj : Function.Injective f)
    (bits : ∀ i, e i = if i ∈ s then 1 else 0)
    (off : ∀ i ∉ s, x.2[i] = 0) (bad : ¬ Balanced x)
    (bound : s.card - 1 ≤ degreeBound) (rounds : Nat) :
    Pr{let rs ← $ᵗ (Fin rounds → Fin d → F)}[
      ∀ j, ∃ t, (flagged (F := F) w n).Spec (Vector.ofFn e, Vector.ofFn (rs j ∘ f), x, t)] ≤
      ((degreeBound : ℝ≥0∞) / Fintype.card F) ^ rounds := by
  simp only [flagged_iff]
  exact scan_bound x s e f inj bits off bad bound rounds

/-- Only the nonzero weights influence this bound, even with arbitrary responses. -/
theorem false_acceptance [Fintype F] [SampleableType F] {d degreeBound : Nat}
    (f : Fin (w+1) → Fin d) (inj : Function.Injective f) (bad : ¬ Balanced x)
    (bound : (active x).card - 1 ≤ degreeBound) (rounds : Nat) :
    Pr{let rs ← $ᵗ (Fin rounds → Fin d → F)}[
      ∀ j, ∃ t, (Neutral.circuit (F := F) w n).Spec (Vector.ofFn (rs j ∘ f), x, t)] ≤
      ((degreeBound : ℝ≥0∞) / Fintype.card F) ^ rounds := by
  simp only [exists_prefix]
  exact scan_bound x (active x) _ f inj (enabled x) (disabled x) bad bound rounds

variable {width : Nat} (xs : List (AbstractInteraction F)) (shape : ∀ i ∈ xs, i.channel.arity = w)
    (cells : Vector F width)

theorem wired_sound [Fintype F] [SampleableType F] {d degreeBound : Nat}
    (f : Fin (w+1) → Fin d) (inj : Function.Injective f)
    (bad : ¬ LogUpBalanced (xs.map (AbstractInteraction.eval (.fromArray cells.toArray (.empty F)))))
    (bound : (active (ChannelWiring.inputValues xs shape cells)).card - 1 ≤ degreeBound) (rounds : Nat) :
    Pr{let rs ← $ᵗ (Fin rounds → Fin d → F)}[
      ∀ j, ∃ t, (wired xs shape width).Spec (Vector.ofFn (rs j ∘ f), cells, t)] ≤
      ((degreeBound : ℝ≥0∞) / Fintype.card F) ^ rounds :=
  false_acceptance _ f inj (mt (ChannelWiring.balanced_inputValues xs shape cells).mp bad) bound rounds

variable {M PP C D S : Type} {I : Type*} {d : Nat}
  (source : ChannelSource F I M d) (localOK : M → Prop) (cs : CommitmentScheme PP M C D)
  (rounds : Nat) [SampleableType F]

/-- Deriving a selector from the signed weights never excludes a valid opening. -/
theorem perfectCompleteness (correct : cs.PerfectlyCorrect) (m : M) (good : source.Valid localOK m) :
    let draw := $ᵗ (Fin rounds → Fin d → F)
    let h := CommittedCheck.honest cs m
    Pr{let o ← CommittedCheck.start cs h >>= CommittedCheck.resume cs h draw}[
      o.verified = true ∧ o.message = m ∧ source.PassesMasked localOK o.message o.challenge] = 1 :=
  CommittedCheck.honest_perfectCompleteness cs _ correct m _ (source.passesMasked_of_valid good)

/-- The smaller degree is justified on every opening that passes local checks.
Measuring the support on honest compiler output alone would be insufficient. -/
theorem falseAcceptance_le [Fintype F] [DecidableEq M] (B : Nat)
    (bound : ∀ m, localOK m → ∀ i, (active (source.read i m)).card - 1 ≤ B)
    (target : M → Prop) (realizes : ∀ m, source.Valid localOK m → target m)
    (a : CommittedCheck.Prover PP M C D S (Fin rounds → Fin d → F)) :
    let draw := $ᵗ (Fin rounds → Fin d → F)
    let p := CommittedCheck.falseAcceptance cs a draw target (source.PassesMasked localOK)
    p.toReal ≤ (((B : ℝ≥0∞) / Fintype.card F) ^ rounds).toReal +
      Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a draw)).toReal := by
  apply CommittedCheck.falseAcceptance_le cs a _ _ _ (ENNReal.pow_ne_top
    (ENNReal.div_ne_top (by simp) (by exact_mod_cast Fintype.card_ne_zero)))
  intro m bad
  refine CommittedChannels.of_channel_bound source localOK ($ᵗ (Fin rounds → Fin d → F)) (fun i rs =>
    ∀ j, scan (source.read i m) (enable (source.read i m)) (rs j ∘ source.position i) = 0)
      (mt (realizes m) bad) ?_
  intro checked i failure
  exact scan_bound _ _ _ _ (source.position i).injective
    (enabled _) (disabled _) failure (bound m checked i) rounds

end CleanArkLib.NeutralBalance
