module

public import CleanArkLib.CommittedCounter
import ToClean.Examples.StateBalance
meta import CleanArkLib.CommittedCounter

/-! # Fixed-height counter regressions, checked in the kernel -/

namespace CleanArkLibTest.CounterCases
open CleanArkLib Clean.Air.Flat CounterExample OracleComp CommittedTables
open scoped ENNReal CleanArkLib.Counter

/-- Exercise the height-zero statement, which still requires one empty transition table. -/
public def challengedEmpty (rows : Rows F) : Bool :=
  CommittedTables.check description (Counter.shape 0) (15, 15) rows
    (fun j i => (i.val + j.val + 1 : Nat) : Fin 2 → Fin (challengeWidth ensemble) → F)

#guard challengedEmpty [[]]
#guard !challengedEmpty []

example : (TableSystem.system description).satisfies (Counter.shape 0) (15, 15) () [[]] := by
  obtain ⟨(arrays : Rows F), sat⟩ := (Counter.language_iff (15, 15) 0).mpr
    ⟨[], ⟨.nil _, by unfold admissible; decide⟩, rfl⟩
  have lengths : List.map List.length arrays = [0] := sat.1.2.1
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp
    (show arrays.length = 1 by simpa only [List.length_map, List.length_cons, List.length_nil] using congrArg List.length lengths)
  obtain rfl : t = [] := List.length_eq_zero_iff.mp (List.cons.inj lengths).1
  exact sat

example : ¬ (TableSystem.system description).satisfies (Counter.shape 0) (15, 15) () [] :=
  fun sat => (by decide : ([] : List Nat) ≠ [0]) sat.1.2.1

-- The field equation holds. No natural increment goes from 96 to zero.
example (rows : Rows F) :
    ¬ (TableSystem.system description).satisfies (Counter.shape 1) (96, 0) () rows := by
  intro sat
  exact (by decide : ¬ (0 : F).val = (96 : F).val + 1) (Counter.endpoints sat).1

-- Even a genuine natural increment is rejected outside the semantic domain.
example (rows : Rows F) :
    ¬ (TableSystem.system description).satisfies (Counter.shape 1) (15, 16) () rows :=
  fun sat => (by decide : ¬ (16 : F).val ≤ 15) (Counter.endpoints sat).2

attribute [local instance 2000] FiniteField.instDecidableEq

-- A true endpoint pair at the wrong public height is a false statement.
example {PP C D S : Type} (cs : CommitmentScheme PP (Rows F) C D) (rounds : Nat)
    (a : CommittedCheck.Prover PP (Rows F) C D S (Fin rounds → Fin (challengeWidth ensemble) → F)) :
    let draw := $ᵗ (Fin rounds → Fin (challengeWidth ensemble) → F)
    Pr{let o ← CommittedCheck.start cs a >>= CommittedCheck.resume cs a draw}[
      o.verified = true ∧ Passes description (Counter.shape 2) (2, 5) o.message o.challenge].toReal ≤
      (((5 : ℝ≥0∞) / 97) ^ rounds).toReal +
        Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a draw)).toReal := by
  have impossible : ¬ ∃ events, Interpretation machine boundary admissible (2, 5) events ∧ events.length = 2 := by
    rintro ⟨events, ⟨trace, _⟩, len⟩
    have h : (5 : F).val = (2 : F).val + events.length := trace_length trace
    rw [len] at h
    exact (by decide : ¬ (5 : F).val = (2 : F).val + 2) h
  simpa only [show max (2 * 2 + 1 : Nat) 3 = 5 from rfl, Nat.cast_ofNat] using
    Counter.falseStatement cs rounds (2, 5) 2 impossible a

end CleanArkLibTest.CounterCases
