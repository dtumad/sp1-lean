module

public import CleanArkLib.LogUp.Dense
public import ToClean.Circuit.EmittedInteraction

/-! # A signed lookup with two verifier reads

Two public reads ask for the same two-field key. One table entry publishes
that key with a field multiplicity. Every key is present even at multiplicity
one, but the ledger balances only at multiplicity two. The prover pads these
three occurrences to four Boolean points.
-/

@[expose] public section

namespace CleanArkLib.LogUp.Lookup
open Clean Clean.Air.Flat.LogUpCircuit

variable {F : Type} [FiniteField F]

/-- The message is a pair of field elements. -/
def channel (F : Type) : Channel F (fields 2) := ⟨"lookup", fun _ _ => True⟩

/-- The verifier reads the public pair twice. -/
def reads (key : Vector (Expression F) 2) : VerifierM F Unit := do
  Verifier.pull (channel F) key
  Verifier.pull (channel F) key

/-- The physical ledger, with verifier occurrences first. -/
def ledger (key : Vector F 2) (mult : F) : List (Interaction F) :=
  [(channel F).pulledValue key, (channel F).pulledValue key, (channel F).pushedIfValue mult key]

/-- Evaluation of the real verifier program and one counted table push
gives exactly this ledger. -/
theorem interactions (env : Environment F) (key : Vector (Expression F) 2)
    (mult : Expression F) :
    (reads key).circuitOperations.interactionValues env ++
      [((channel F).emitted mult key).toRaw.eval env] =
      ledger (eval env key) (env mult) := by
  change [((channel F).pulled key).toRaw.eval env, ((channel F).pulled key).toRaw.eval env,
    ((channel F).emitted mult key).toRaw.eval env] = _
  rw [Channel.eval_pulled, Channel.eval_emitted]
  rfl

/-- Full messages and signed weights, including repeated keys. -/
def input (key : Vector F 2) (mult : F) : Input 2 3 F :=
  (Vector.replicate 3 key, #v[-1, -1, mult])

/-- The proof talks about the same balance predicate as Clean. -/
theorem balanced_iff (key : Vector F 2) (mult : F) :
    Balanced (input key mult) ↔ LogUpBalanced (ledger key mult) := by
  let rows : Fin 3 → Interaction F :=
    ![(channel F).pulledValue key, (channel F).pulledValue key, (channel F).pushedIfValue mult key]
  have h := balanced_iff_logUp (input key mult) rows
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  simpa [ledger, rows, List.ofFn_succ] using h

/-- Lowering the push multiplicity breaks balance, despite the key still
appearing on both sides. -/
theorem balanced_iff_two (key : Vector F 2) (mult : F) :
    Balanced (input key mult) ↔ mult = 2 := by
  simp only [Balanced, input, Fin.sum_univ_three, Fin.getElem_fin,
    Vector.getElem_replicate, ↓reduceIte]
  change (∀ _ : Fin 3, (-1 : F) + -1 + mult = 0) ↔ mult = 2
  rw [show (-1 : F) + -1 + mult = mult - 2 by ring]
  simp [sub_eq_zero]

/-- Canonical helper and zero target. -/
def claim (key : Vector F 2) (mult : F) (tuple batch : Fin 3 → F) : Claim F 2 :=
  let c := columns (n := 2) (by decide) (input key mult) tuple
  ⟨c, c.honest, batch⟩

/-- Prove and verify with supplied challenges. -/
def run (key : Vector F 2) (mult : F) (tuple batch : Fin 3 → F) (coins : Fin 2 → F) : Bool :=
  let q := claim key mult tuple batch
  q.verify 0 (q.prove coins) coins

/-- Includes the zero tuple challenge, when all three physical
denominators vanish at once. -/
theorem accepts (key : Vector F 2) (tuple batch : Fin 3 → F) (coins : Fin 2 → F) :
    run key 2 tuple batch coins = true := by
  rw [run, Claim.verify_prove_iff]
  exact honest_valid (n := 2) (by decide) ((balanced_iff_two key _).mpr rfl) tuple batch

/-- Exact behavior of the honest messages on every tape. At a pole the
quotient of every occurrence vanishes, so the checks also accept a wrong
count. Soundness bounds the probability of bad draws. -/
theorem run_iff (key : Vector F 2) (mult : F) (tuple batch : Fin 3 → F)
    (coins : Fin 2 → F) :
    run key mult tuple batch coins = true ↔ mult = 2 ∨ Fingerprint.linear tuple key = 0 := by
  rw [run, Claim.verify_prove_iff, claim]
  rw [Columns.sum_honest, mass_honest_eq_sum]
  simp only [input, Fin.sum_univ_three, Fin.getElem_fin, Vector.getElem_replicate]
  let d := Fingerprint.linear tuple key
  change (-1 : F) / d + -1 / d + mult / d = 0 ↔ _
  rw [← add_div, ← add_div, div_eq_zero_iff, show (-1 : F) + -1 + mult = mult - 2 by ring,
    sub_eq_zero]

/-- A draw with nonzero denominator rejects every incorrect count when the
prover supplies the canonical helper and honest messages. -/
theorem run_iff_two (key : Vector F 2) (mult : F) (batch : Fin 3 → F) (coins : Fin 2 → F) :
    run key mult ![1, 0, 0] batch coins = true ↔ mult = 2 := by
  simp [run_iff, Fingerprint.linear, Fin.sum_univ_two]

end CleanArkLib.LogUp.Lookup
