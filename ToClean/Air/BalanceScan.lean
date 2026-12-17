module

public import ToClean.Air.BalancePolynomial

/-! # Arithmetic verifier for a single channel challenge

The verifier receives the challenge coordinates as a public prefix. Two private
field elements per prefix of the ledger record its numerator and denominator.
Local constraints determine every prefix uniquely from the fixed ledger. The
final numerator is the only value tested for zero.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.LogUpCircuit.Fingerprint
open Circuit

variable {F : Type} [FiniteField F] {width slots : Nat}

/-- Private partial numerators and denominators, including the empty prefix. -/
abbrev Prefixes (slots : Nat) := ProvableVector (ProvablePair field field) (slots + 1)

/-- A verifier challenge, the ledger bound before that challenge, and the
private prefix values that can be generated after the challenge. -/
abbrev ScanInput (width slots : Nat) :=
  ProvablePair (fields (width + 1)) (ProvablePair (Input width slots) (Prefixes slots))

/-- Produce all private prefix values in a single forward scan. -/
def prefixes (x : Input width slots F) (r : Fin (width + 1) → F) : Prefixes slots F :=
  let rows := List.finRange slots
  ⟨(rows.scanl (fun a i => step a (linear r x.1[i]) x.2[i]) (0, 1)).toArray, by simp [rows]⟩

private theorem prefixes_zero (x : Input width slots F) (r) : (prefixes x r)[0] = (0, 1) := by
  simp [prefixes]

private theorem prefixes_succ (x : Input width slots F) (r) (i : Fin slots) :
    (prefixes x r)[i.val + 1] = step (prefixes x r)[i.val] (linear r x.1[i]) x.2[i] := by
  simp only [prefixes, Vector.getElem_mk, List.getElem_toArray, List.getElem_scanl]
  rw [List.take_succ_eq_append_getElem (l := List.finRange slots) (by simp)]
  simp

private theorem prefixes_last (x : Input width slots F) (r) :
    (prefixes x r)[slots].1 = check x r := by
  simp [prefixes, List.getElem_scanl, check, Fin.foldl_eq_finRange_foldl, List.take_of_length_le]

private theorem unique_prefixes (x : Input width slots F) (r) (t : Prefixes slots F) :
    (t[0] = (0, 1) ∧ ∀ i : Fin slots, t[i.val + 1] = step t[i.val] (linear r x.1[i]) x.2[i]) ↔
      t = prefixes x r := by
  constructor
  · rintro ⟨start, next⟩
    ext k hk : 1
    induction k with
    | zero => exact start.trans (prefixes_zero x r).symm
    | succ k ih =>
      have bound : k < slots := by omega
      rw [next ⟨k, bound⟩, prefixes_succ x r ⟨k, bound⟩, ih (by omega)]
  · rintro rfl
    exact ⟨prefixes_zero x r, prefixes_succ x r⟩

/-- The two residuals of one checked prefix transition. -/
def residuals (input : Var (ScanInput width slots) F) (i : Fin slots) : Expression F × Expression F :=
  let (r, x, t) := input
  let d := r[0] - Expression.sum (Vector.ofFn fun j : Fin width => x.1[i][j] * r[j.succ])
  let a := t[i.val]
  let b := t[i.val + 1]
  (b.1 - (x.2[i] * a.2 + d * a.1), b.2 - d * a.2)

/-- Assert the initial and final boundaries and both recurrences at each slot. -/
def main (width slots : Nat) (input : Var (ScanInput width slots) F) : Circuit F Unit := do
  let t := input.2.2
  assertZero t[0].1
  assertZero (t[0].2 - 1)
  Circuit.forEach (Vector.ofFn (residuals input)) fun e => do
    assertZero e.1
    assertZero e.2
  assertZero t[slots].1

/-- A balanced ledger has a canonical opening at every challenge. Any accepted
opening evaluates the exact balance polynomial at that challenge. -/
def circuit (width slots : Nat) : FormalAssertion F (ScanInput width slots) where
  main := main width slots
  Spec input := let (r, x, t) := input
                t = prefixes x (fun i => r[i]) ∧ check x (fun i => r[i]) = 0
  soundness := by
    circuit_proof_start [residuals]
    subst input
    obtain ⟨numer, denom, transitions, last⟩ := h_holds
    let x : ScanInput width slots F := (eval env input_var.1,
      (eval env input_var.2.1.1, eval env input_var.2.1.2), eval env input_var.2.2)
    have valid : x.2.2 = prefixes x.2.1 (fun i => x.1[i]) := by
      apply (unique_prefixes ..).mp
      refine ⟨Prod.ext ?_ ?_, fun i => Prod.ext ?_ ?_⟩
      · simpa [x, circuit_norm] using numer
      · simpa [x, circuit_norm, sub_eq_zero] using denom
      · simpa [x, step, linear, circuit_norm, sub_eq_zero] using (transitions i).1
      · simpa [x, step, linear, circuit_norm, sub_eq_zero] using (transitions i).2
    refine ⟨valid, ?_⟩
    have final : x.2.2[slots].1 = 0 := by simpa [x, circuit_norm] using last
    rw [valid, prefixes_last] at final
    exact final
  completeness := by
    circuit_proof_start [residuals]
    subst input
    let x : ScanInput width slots F := (eval env.toEnvironment input_var.1,
      (eval env.toEnvironment input_var.2.1.1, eval env.toEnvironment input_var.2.1.2),
      eval env.toEnvironment input_var.2.2)
    obtain ⟨valid, last⟩ := h_spec
    have transitions := (unique_prefixes x.2.1 (fun i => x.1[i]) x.2.2).mpr valid
    have final : x.2.2[slots].1 = 0 := by rw [valid, prefixes_last]; exact last
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
    · simpa [x, circuit_norm] using congrArg Prod.fst transitions.1
    · simpa [x, circuit_norm, sub_eq_zero] using congrArg Prod.snd transitions.1
    · simpa [x, step, linear, circuit_norm, sub_eq_zero] using congrArg Prod.fst (transitions.2 i)
    · simpa [x, step, linear, circuit_norm, sub_eq_zero] using congrArg Prod.snd (transitions.2 i)
    · simpa [x, circuit_norm] using final

end Clean.Air.Flat.LogUpCircuit.Fingerprint
