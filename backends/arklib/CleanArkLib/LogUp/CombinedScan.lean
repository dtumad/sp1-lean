module

public import CleanArkLib.LogUp.Combined
public import CleanArkLib.LogUp.Dense

/-! # Replay an opening, a scan and dense signed-lookup proofs

The tape is for deterministic tests and transcript replay. A sound run
samples each challenge at its prescribed point in the interaction.
-/

@[expose] public section

namespace CleanArkLib.LogUp.Combined
open Clean.Air.Flat LogUpCircuit

variable {PP M C D F : Type} [FiniteField F] {I : Type*} {d rounds w k n trials : ℕ}

/-- Public coins of a single interactive trial in their order of use. -/
structure Tape (F : Type) (w n : ℕ) where
  tuple : Fin (w + 1) → F
  batch : Fin (n + 1) → F
  coins : Fin n → F

/-- The entire prover transcript of one trial. -/
structure Proof (F : Type) [FiniteField F] (n : ℕ) where
  auxiliary : Column F n
  messages : Fin n → Message F

/-- The honest prover fixes its auxiliary column before seeing the batch. -/
def prove (room : k ≤ 2 ^ n) (x : Input w k F) (t : Tape F w n) : Proof F n :=
  let c := columns room x t.tuple
  let u := c.honest
  ⟨u, (Claim.mk c u t.batch).prove t.coins⟩

/-- Only the tuple challenge may affect the prover's auxiliary column. -/
theorem prove_auxiliary_eq (room : k ≤ 2 ^ n) (x : Input w k F) (t u : Tape F w n)
    (same : t.tuple = u.tuple) :
    (prove room x t).auxiliary = (prove room x u).auxiliary := by
  simp only [prove, same]

/-- The batch and the preceding verifier challenges determine every
coefficient message sent from this ledger and tuple challenge. -/
theorem prove_messages_eq (room : k ≤ 2 ^ n) (x : Input w k F) (t u : Tape F w n)
    (tuple : t.tuple = u.tuple) (batch : t.batch = u.batch) (i : Fin n)
    (agree : ∀ j, j < i → t.coins j = u.coins j) :
    (prove room x t).messages i = (prove room x u).messages i := by
  simp only [prove, tuple, batch]
  exact Claim.prove_prefix _ _ _ i agree

/-- The verifier derives both data columns and the fixed claim. -/
def statement (room : k ≤ 2 ^ n) (x : Input w k F) (t : Tape F w n) (p : Proof F n) :
    Claim F n :=
  ⟨columns room x t.tuple, p.auxiliary, t.batch⟩

variable (cs : CommitmentScheme PP M C D) (pp : PP) (commitment : C) (m : M) (opening : D)
  (gate : M → (Fin rounds → Fin d → F) → Bool) (rs : Fin rounds → Fin d → F)
  (x : M → Input w k F) (room : k ≤ 2 ^ n)
  (tapes : Fin trials → Tape F w n) (proofs : Fin trials → Proof F n)

/-- Verify the opening and scan first. The interactive proofs refer to a
single extra ledger, derived once from this same opening. -/
def check : Bool :=
  cs.verify pp m commitment opening && gate m rs &&
    let data := x m
    (List.finRange trials).all fun i =>
      let t := tapes i
      let p := proofs i
      (statement room data t p).verify 0 p.messages t.coins

variable (source : ChannelSource F I M d) (localOK : M → Prop)
  (gate_ok : ∀ m r, gate m r = true ↔ source.Passes localOK m r)

include gate_ok in
/-- Any scan implementation with the stated semantics works here. In
particular `ChannelSource.check_iff` supplies this equivalence for the
streaming scan over a complete enumeration. -/
theorem check_iff :
    check cs pp commitment m opening gate rs x room tapes proofs = true ↔
      cs.verify pp m commitment opening ∧ source.Passes localOK m rs ∧
      ∀ i, (statement room (x m) (tapes i) (proofs i)).verify 0
        (proofs i).messages (tapes i).coins = true := by
  simp [check, gate_ok, and_assoc]

include gate_ok in
/-- For all fixed challenges the honest proof verifies the actual Boolean
sum of the claimed polynomial, including the final check. -/
theorem check_honest_iff :
    check cs pp commitment m opening gate rs x room tapes
      (fun i => prove room (x m) (tapes i)) = true ↔
      cs.verify pp m commitment opening ∧ source.Passes localOK m rs ∧
      ∀ i, (statement room (x m) (tapes i) (prove room (x m) (tapes i))).Valid := by
  rw [check_iff cs pp commitment m opening gate rs x room tapes _ source localOK gate_ok]
  simp only [statement, prove, Claim.verify_prove_iff, Claim.Valid]

include gate_ok in
/-- A valid assignment with a valid opening is accepted on every tape. -/
theorem check_honest (verified : cs.verify pp m commitment opening)
    (good : Valid source localOK x m) :
    check cs pp commitment m opening gate rs x room tapes
      (fun i => prove room (x m) (tapes i)) = true := by
  rw [check_honest_iff cs pp commitment m opening gate rs x room tapes source localOK gate_ok]
  exact ⟨verified, source.passes_of_valid good.1 rs,
    fun i => honest_valid room good.2 (tapes i).tuple (tapes i).batch⟩

end CleanArkLib.LogUp.Combined
