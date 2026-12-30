/-
Authors: Devon Tuma
-/
module

public import BootTables.Extraction
public import BootTables.Practical
public import CleanArkLib.LogUp.CombinedChecked

/-! # A committed ELF with an interactive byte ledger

The public installation fixes both the direct scans and the byte source.
An arbitrary prover may choose an opening after seeing all seven scan
challenges. It can then choose its helper column after seeing the tuple
challenge, and adapt each polynomial to the preceding transcript. ArkLib
checks the Sumcheck interaction against the original disclosed fields.

The error is for the assignment actually opened and its own tape. The
disclosure game reads the full assignment. It provides no hiding.
-/

@[expose] public section

open Clean

namespace SP1Clean.Export.BootTables.Practical.Setup
open Air.Flat Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload
open SP1Clean.Export.BootTables.Channels
open CleanArkLib LogUp Committed OracleComp Interactive
open scoped ENNReal ProbabilityTheory
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

variable {layout : Packed.Policy} {elf : ElfBootClaim} (s : Setup layout elf)
  {PP C D S T U : Type}

/-- Arbitrary transcripts, even dishonest ones, receive the same decision
as the ArkLib verifier on the statement determined by this very opening. -/
theorem verify_iff (committed w : s.Assignment) (rs : s.Coins 7)
    (tapes : Fin 9 → s.byte.Tape) (proofs : Fin 9 → Combined.Proof SP1Field 15) :
    s.byte.verify committed w rs tapes proofs = true ↔
      w = committed ∧ s.byte.rest.Passes (localOK layout s.claim) w rs ∧
      ∀ i, let q := Combined.statement s.byte.room (s.byte.read w) (tapes i) (proofs i)
           ((Choreo.oracleVerifier (script SP1Field 15)).decisionOn ((0, ()), q.input)
             ((proofs i).transcript (tapes i).coins)).isSome = true := by
  have h := Combined.check_iff_decisionOn (CommittedCheck.disclose s.Assignment)
    s.byte.rest (localOK layout s.claim) s.byte.scan s.byte.read s.byte.room 9
    s.byte.scan_iff () committed w () rs tapes proofs
  simpa only [BytePlan.Plan.verify, CommittedCheck.disclose, decide_eq_true_eq] using h

/-- The compiler determines an honest strategy. Its output recovers the
original tape and the randomized verifier accepts with probability one. -/
theorem combined_complete (cs : CommitmentScheme PP s.Assignment C D)
    (correct : cs.PerfectlyCorrect) (hs : List Bytes) (w : s.Assignment)
    (made : Packed.compile? layout hs (some s.claim) = some w) :
    s.suffix w = hs ∧
      Pr{let out ← (Combined.run cs (Combined.Opening.honest (R := s.Coins 7) cs w)
        s.byte.scan s.byte.read s.byte.room (fun m => denseHonest s.byte.room (s.byte.read m)) 9)}[
          out.1 = w ∧ out.2] = 1 := by
  obtain ⟨same, valid⟩ := s.compiled hs w made
  exact ⟨same, Combined.dense_perfectCompleteness cs s.byte.rest (localOK layout s.claim)
    s.byte.scan s.byte.read s.byte.room 9 s.byte.scan_iff correct w ((s.byte.valid_iff w).mpr valid)⟩

variable (helper : s.Assignment → T →
    (Fin ((source s.claim (layout s.claim)).arity s.byte.split.index + 1) → SP1Field) →
    ProbComp (Column SP1Field 15 × U))
  (play : s.Assignment → U → Claim SP1Field 15 → Play SP1Field 15 T)

/-- The same seven scan rounds and nine fresh byte trials underlie both
execution and extraction. The prover keeps private state across trials. -/
def experiment (cs : CommitmentScheme PP s.Assignment C D)
    (a : Combined.Opening PP s.Assignment C D S T (s.Coins 7)) :
    ProbComp (s.Assignment × Bool) :=
  Combined.run cs a s.byte.scan s.byte.read s.byte.room
    (fun m => denseStage (helper m) (play m)) 9

/-- The binding reduction uses only the prefix that commits to and opens
the original data. No additional binding term occurs for the byte trials. -/
theorem combined_le (cs : CommitmentScheme PP s.Assignment C D)
    (a : Combined.Opening PP s.Assignment C D S T (s.Coins 7)) :
    let p := Pr{let out ← s.experiment helper play cs a}[out.2 ∧ ¬ target layout s.claim elf out.1]
    p.toReal ≤ 1 / 2 ^ 128 +
      Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a.erase ($ᵗ (s.Coins 7)))).toReal :=
  (Combined.dense_falseAcceptance_le cs s.byte.rest (localOK layout s.claim) s.byte.scan s.byte.read
    s.byte.room 9 s.byte.scan_iff helper play _ (BytePlan.realizes layout s.claim s.byte elf s.loaded)
    _ s.byte.degree_le a).trans (add_le_add_left (Errors.combined_real s.other s.byte.room) _)

/-- Full disclosure fixes the opening, so the only remaining loss comes
from the two statistical checks. This result has no Sumcheck premise. -/
theorem combined (a : Combined.Opening Unit s.Assignment s.Assignment Unit S T (s.Coins 7)) :
    Pr{let out ← s.experiment helper play (CommittedCheck.disclose s.Assignment) a}[out.2 ∧ ¬ target layout s.claim elf out.1] ≤ 1 / 2 ^ 128 :=
  (Combined.dense_disclose_falseAcceptance s.byte.rest (localOK layout s.claim)
    s.byte.scan s.byte.read s.byte.room 9 s.byte.scan_iff helper play _
    (BytePlan.realizes layout s.claim s.byte elf s.loaded) _ s.byte.degree_le a).trans
    (Errors.combined s.other s.byte.room)

/-- Measured extraction with a general commitment. The bound pays for
binding once, using the same prefix adversary as the execution theorem.
The reader is charged only for reading the resulting opening. -/
theorem combined_extraction_le {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (cs : CommitmentScheme PP s.Assignment C D)
    (a : Combined.Opening PP s.Assignment C D S T (s.Coins 7)) :
    let A := Extraction.access ambient protocol (FieldReads.source layout (some s.claim))
    let code := Extraction.checkedProgram SP1Prime (FieldReads.capacity layout (some s.claim))
    let p := Pr{let out ← s.experiment helper play cs a}[
        out.2 ∧ ¬ FieldReads.Recovered ambient protocol layout s.claim elf out.1]
    A.CostAtMost code (fun _ => Gadgets.ByteChunks.Reader.checkedBudget (layout s.claim).advice.queue) ∧
      p.toReal ≤ 1 / 2 ^ 128 +
        Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a.erase ($ᵗ (s.Coins 7)))).toReal := by
  refine ⟨Extraction.checked_budget ambient protocol _, ?_⟩
  simp only [FieldReads.recovered_iff]
  exact s.combined_le helper play cs a

/-- Full disclosure needs no binding assumption. The same fixed program
works for every adaptive adversary, transcript and pair of logs. -/
theorem combined_extraction {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (a : Combined.Opening Unit s.Assignment s.Assignment Unit S T (s.Coins 7)) :
    let A := Extraction.access ambient protocol (FieldReads.source layout (some s.claim))
    let code := Extraction.checkedProgram SP1Prime (FieldReads.capacity layout (some s.claim))
    A.CostAtMost code (fun _ => Gadgets.ByteChunks.Reader.checkedBudget (layout s.claim).advice.queue) ∧
      Pr{let out ← s.experiment helper play (CommittedCheck.disclose s.Assignment) a}[
          out.2 ∧ ¬ FieldReads.Recovered ambient protocol layout s.claim elf out.1] ≤ 1 / 2 ^ 128 := by
  refine ⟨Extraction.checked_budget ambient protocol _, ?_⟩
  simp only [FieldReads.recovered_iff]
  exact s.combined helper play a

end SP1Clean.Export.BootTables.Practical.Setup
