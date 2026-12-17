module

public import CleanArkLib.Counter
public import CleanArkLib.CommittedTables

/-! # A committed counter with public endpoints and length

This specializes the interactive experiment to the exact table language. The public
height fixes the error before any prover acts. The statement contains no row data.
The opening reveals all rows, and the verifier checks the static lookup exactly.
-/

public section

open Clean hiding Table

namespace CleanArkLib.Counter
open Air.Flat Air.Flat.CounterExample OracleComp CommittedTables
open scoped ENNReal

/-- Two endpoint occurrences plus two state messages per row, and four boundary checks. -/
theorem degree_eq (n : Nat) : degreeBound ensemble (shape n) = max (2 * n + 1) 3 := by
  have counts (name : String) :
      ensemble.interactionCount name (shape n).toList =
        ensemble.verifierOperations.interactions.countP (·.channel.name == name) +
          n * ensemble.tables[0].operations.interactions.countP (·.channel.name == name) := by
    rw [← List.sum_singleton (x := n * ensemble.tables[0].operations.interactions.countP
      (·.channel.name == name))]
    rfl
  have stateCount : ensemble.interactionCount state.name (shape n).toList = 2 + n * 2 := by
    rw [counts, Component.interactions_eq]
    rfl
  have checks : ensemble.interactionCount (boundaryChecks.channel baseEnsemble).name (shape n).toList =
      4 + n * 0 := by
    rw [counts, Component.interactions_eq]
    rfl
  change [0, ensemble.interactionCount state.name (shape n).toList - 1,
    ensemble.interactionCount (boundaryChecks.channel baseEnsemble).name (shape n).toList - 1].max
    (by simp) = _
  rw [List.max_cons_cons, List.max_cons_cons_nil, stateCount, checks]
  omega

/-- Even the longest enabled trace costs at most 31 over a 97-element field per round. -/
theorem degree_le (n : Fin 16) : degreeBound ensemble (shape n.val) ≤ 31 := by
  rw [degree_eq]
  omega

private theorem error_eq (n rounds : Nat) :
    (((degreeBound ensemble (shape n) : ℝ≥0∞) / Fintype.card CounterExample.F) ^ rounds).toReal =
      ((((max (2 * n + 1) 3 : Nat) : ℝ≥0∞) / 97) ^ rounds).toReal := by
  rw [degree_eq, show Fintype.card CounterExample.F = 97 from ZMod.card 97, Nat.cast_ofNat]

-- Keep equality on committed arrays identical to the generic binding experiment.
attribute [local instance 2000] FiniteField.instDecidableEq
scoped instance : SampleableType F := inferInstanceAs (SampleableType (Fin 97))

variable {PP C D S : Type} (cs : CommitmentScheme PP (Rows F) C D) (rounds : Nat)

/-- The event is successful opening and verifier acceptance. Impossibility is stated
solely in terms of natural-number execution, including the public trace length. -/
theorem falseStatement (input : fieldPair F) (n : Nat)
    (impossible : ¬ ∃ events, Interpretation machine boundary admissible input events ∧ events.length = n)
    (a : CommittedCheck.Prover PP (Rows F) C D S (Fin rounds → Fin (challengeWidth ensemble) → F)) :
    let draw := $ᵗ (Fin rounds → Fin (challengeWidth ensemble) → F)
    Pr{let o ← CommittedCheck.start cs a >>= CommittedCheck.resume cs a draw}[
      o.verified = true ∧ Passes description (shape n) input o.message o.challenge].toReal ≤
      ((((max (2 * n + 1) 3 : Nat) : ℝ≥0∞) / 97) ^ rounds).toReal +
        Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a draw)).toReal := by
  have bad : ∀ rows, ¬ Valid description (shape n) input rows :=
    fun rows sat => impossible ((language_iff input n).mp ⟨rows, sat⟩)
  exact (CommittedTables.falseStatement description (shape n) input cs rounds bad a).trans_eq
    (congrArg (· + _) (error_eq n rounds))

/-- Honest compilation and opening succeeds with probability one on every admissible trace. -/
theorem perfectCompleteness (correct : cs.PerfectlyCorrect) {input : fieldPair F} {events : List Event}
    (run : Interpretation machine boundary admissible input events) :
    ∃ w, compile input events = some w ∧
      let rows := w.tables.map Table.table
      let draw := $ᵗ (Fin rounds → Fin (challengeWidth ensemble) → F)
      let h := CommittedCheck.honest cs rows
      Pr{let o ← CommittedCheck.start cs h >>= CommittedCheck.resume cs h draw}[
        o.verified = true ∧ o.message = rows ∧
        Passes description (shape events.length) input o.message o.challenge] = 1 := by
  obtain ⟨w, built⟩ := compile_complete input events run
  exact ⟨w, built, CommittedTables.perfectCompleteness description _ input cs rounds correct _ (compiled built).2⟩

end CleanArkLib.Counter
