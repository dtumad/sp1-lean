/-
Authors: Devon Tuma
-/
module

public import BootTables.Committed
public import CleanArkLib.Extraction

/-! # Uniform extraction from the ELF table assignment

ArkLib's output witness here is the complete original assignment. The
fixed extractor sees its source queue through one field request at a time.
It sees neither the rest of the assignment nor the transcript. The game
rules out accepting with a valid output witness and failing to recover a
tape that executes this particular ELF. Authenticating or obtaining that
output witness is a separate obligation.
-/

@[expose] public section

namespace SP1Clean.Export.BootTables.FieldReads

open Clean PFunctor FreeM Interactive OracleComp OracleSpec
open Semantics FormalModel BootExecution Gadgets.ByteChunks
open CleanArkLib.Extraction

attribute [local irreducible] NativeShard.SpatialReads.Payload.assembly

variable {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
  (layout : Packed.Policy)

/-- This holds even for a public layout too small for any honest execution.
The domain is the raw output type before imposing the table constraints. -/
theorem source_surjective (c : BootClaim) : Function.Surjective (source layout (some c)) := by
  intro x
  let w := (Opening.equiv c (layout c)).symm (Vector.replicate _ 0)
  exact ⟨{w with advice := {w.advice with source := x}}, rfl⟩

/-- ArkLib's uniformity quantifier ranges over every raw assignment. For
a nonempty transcript type the least budget on that domain is exact. -/
theorem output_budget_iff (c : BootClaim) (tr : Transcript protocol) (b : Nat) :
    let A := access ambient protocol (source layout (some c))
    (∃ code : FreeM A.ops (Option Tape),
      (project ambient protocol (opened ∘ source layout (some c))).UniformlyRealizedBy A code ∧
        A.CostAtMost code (fun _ => b)) ↔ 3 * (layout c).advice.queue - 1 ≤ b :=
  CleanArkLib.Extraction.budget_iff ambient protocol (by decide : 2 ^ 8 < SP1Prime) tr _
    (source_surjective layout c) b

/-- Fixing the checked decoder on the output type gives the same minimum
budget as requiring recovery on every canonical queue. A particular
guest may have fewer executing tapes. -/
theorem checked_output_budget_iff (c : BootClaim) (tr : Transcript protocol) (b : Nat) :
    let A := access ambient protocol (source layout (some c))
    (∃ code : FreeM A.ops (Option Tape),
      (project ambient protocol (checked ∘ source layout (some c))).UniformlyRealizedBy A code ∧
        A.CostAtMost code (fun _ => b)) ↔ Reader.checkedBudget (layout c).advice.queue ≤ b :=
  CleanArkLib.Extraction.checked_budget_iff ambient protocol (by decide : 2 ^ 8 < SP1Prime) tr _
    (source_surjective layout c) b

/-- The fixed program always reads the same suffix as the boot verifier,
even for invalid rows or a malformed queue. -/
theorem run_eq (c : BootClaim) (w : Committed.Message layout c)
    (tr : Transcript protocol) (lp lv : QueryLog ambient) :
    (access ambient protocol (source layout (some c))).run
      (program SP1Prime (capacity layout (some c))) ⟨(), tr, w, lp, lv⟩ =
      some (readSuffix layout (some c) w) := by
  erw [program, Extractor.Access.run_map]
  rfl

/-- Each request of ArkLib's reader can be answered by one public index
in the original disclosure. No decoded assignment or transcript is needed
to implement this handler. -/
theorem run_encoded (c : BootClaim) (wire : Vector SP1Field (Opening.width c (layout c)))
    (tr : Transcript protocol) (lp lv : QueryLog ambient) :
    (access ambient protocol (source layout (some c))).run
      (program SP1Prime (capacity layout (some c)))
      ⟨(), tr, (Opening.equiv c (layout c)).symm wire, lp, lv⟩ =
      some (Opening.readEncoded c (layout c) wire) := by
  rw [run_eq, Opening.readEncoded, Opening.queueCell_eq]
  rfl

/-- The adaptive extractor returns exactly the result of querying the encoded
opening, and pays for exactly those reads. This includes malformed openings.
Agreement with the original tape requires validity in `run_checked` below. -/
theorem run_checked_encoded (c : BootClaim) (wire : Vector SP1Field (Opening.width c (layout c)))
    (tr : Transcript protocol) (lp lv : QueryLog ambient) :
    let A := access ambient protocol (source layout (some c))
    let code := checkedProgram SP1Prime (capacity layout (some c))
    let y : Extractor.PlainInput ambient protocol Unit (fun _ => Committed.Message layout c) :=
      ⟨(), tr, (Opening.equiv c (layout c)).symm wire, lp, lv⟩
    let answer := Opening.queueCell c (layout c) wire
    let reader := Reader.decodeChecked (p := SP1Prime) (layout c).advice.queue
    A.runWithCost code y =
      (some (Reader.run answer reader), fun _ => Reader.reads answer reader) := by
  intro A code y answer reader
  dsimp only [A, answer, code]
  rw [Opening.queueCell_eq]
  exact runWithCost_reader ambient protocol (source layout (some c)) reader y

/-- The success predicate used by both commitment experiments is exactly
validity of the opened assignment and recovery of an executing tape by
the paid ArkLib program. Its answer is independent of the transcript and
query logs, even when the opening is invalid. -/
theorem target_iff (c : BootClaim) (elf : ElfBootClaim) (w : Committed.Message layout c)
    (tr : Transcript protocol) (lp lv : QueryLog ambient) :
    Committed.target layout c elf w ↔ Public.Satisfies layout c w ∧
      ∃ hs, (access ambient protocol (source layout (some c))).run
        (program SP1Prime (capacity layout (some c))) ⟨(), tr, w, lp, lv⟩ = some hs ∧
          elf.Executes hs := by
  rw [Committed.target]
  simp only [run_eq, Option.some.injEq, exists_eq_left']

-- The existing advice constraint supplies canonicality. No extra check or
-- trusted input to the reader is needed, including at zero capacity.
private theorem queue_accepted (b : Option BootClaim) (w : Packed.Assignment layout b)
    (valid : Public.accepts layout b w) :
    (Gadgets.ByteChunks.circuit (capacity layout b) (by decide : 2 ^ 8 < SP1Prime)).Spec
      (source layout b w) := by
  cases b with
  | none => cases w
  | some c =>
    have h : Advice.Valid w.advice := ((GuardRead.satisfies_iff layout c w).mp valid).1.2.1.2
    exact h.1

/-- On an assignment satisfying the relation, the length of the recovered tape
including chunk markers determines the exact price that the writer records. -/
theorem runWithCost_checked (c : BootClaim) (w : Committed.Message layout c)
    (good : Public.Satisfies layout c w) (tr : Transcript protocol) (lp lv : QueryLog ambient) :
    let xs := readSuffix layout (some c) w
    (access ambient protocol (source layout (some c))).runWithCost
      (checkedProgram SP1Prime (capacity layout (some c))) ⟨(), tr, w, lp, lv⟩ =
      (some xs, fun _ => Reader.checkedReads (capacity layout (some c)) (Gadgets.ByteChunks.cost xs)) := by
  have ok := queue_accepted layout (some c) w good
  dsimp only [readSuffix]
  erw [checkedProgram, runWithCost_reader, Reader.decodeChecked_eq _ ok,
    Reader.decodeChecked_reads _ ok, Reader.decode_eq]

/-- The cheaper program offers the same recovery guarantee on every accepted
assignment. Its budget bound holds even if the verifier rejects. -/
theorem run_checked (c : BootClaim) (w : Committed.Message layout c)
    (good : Public.Satisfies layout c w) (tr : Transcript protocol) (lp lv : QueryLog ambient) :
    (access ambient protocol (source layout (some c))).run
      (checkedProgram SP1Prime (capacity layout (some c))) ⟨(), tr, w, lp, lv⟩ =
      some (readSuffix layout (some c) w) := by
  have h := runWithCost_checked ambient protocol layout c w good tr lp lv
  dsimp only at h
  erw [Extractor.Access.runWithCost_eq] at h
  exact congrArg Prod.fst h

/-- A single tape executes the ELF and is recovered both by direct indexed
reads and by the adaptive ArkLib program at its exact charge for every transcript and pair of logs.
Keeping the direct result makes the claim meaningful for an empty transcript type. -/
def Recovered (c : BootClaim) (elf : ElfBootClaim) (w : Committed.Message layout c) : Prop :=
  Public.Satisfies layout c w ∧ ∃ hs,
    Opening.readEncoded c (layout c) (Opening.equiv c (layout c) w) = hs ∧
    elf.Executes hs ∧ ∀ tr lp lv, (access ambient protocol (source layout (some c))).runWithCost
      (checkedProgram SP1Prime (capacity layout (some c))) ⟨(), tr, w, lp, lv⟩ =
        (some hs, fun _ => Reader.checkedReads (capacity layout (some c)) (Gadgets.ByteChunks.cost hs))

/-- Replacing the execution target by measured recovery changes no event,
whether the opening is honest, adaptive, malformed or invalid. -/
theorem recovered_iff (c : BootClaim) (elf : ElfBootClaim) (w : Committed.Message layout c) :
    Recovered ambient protocol layout c elf w ↔ Committed.target layout c elf w := by
  have direct : Opening.readEncoded c (layout c) (Opening.equiv c (layout c) w) =
      readSuffix layout (some c) w := by
    rw [Opening.readEncoded, Opening.queueCell_eq, Equiv.symm_apply_apply]
    rfl
  unfold Recovered Committed.target
  rw [direct]
  refine and_congr_right fun good =>
    ⟨?_, fun ok => ⟨_, rfl, ok, runWithCost_checked ambient protocol layout c w good⟩⟩
  rintro ⟨_, rfl, ok, _⟩
  exact ok

private theorem opened_sound (elf : ElfBootClaim) (v : Packed.Assignment layout elf.resolve?)
    (ok : (Public.system layout).satisfies elf () () v) :
    elf.Executes (opened (source layout elf.resolve? v)) := by
  rw [← Reader.decode_eq]
  exact readSuffix_sound layout elf v ok

/-- Fix the ELF and policy before the game. Only the output relation has
to certify the table assignment. There is no additional native premise. -/
theorem knowledge (elf : ElfBootClaim) (V : Verifier ambient protocol Unit Unit)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)) :
    V.nonAdaptiveKnowledgeSoundnessWithUniformResources oracle
      {z | elf.Executes z.2} {z | (Public.system layout).satisfies elf () () z.2}
      (decoder protocol (Packed.Assignment layout elf.resolve?))
      (project ambient protocol (opened ∘ source layout elf.resolve?)) 0
      (access ambient protocol (source layout elf.resolve?))
      (program SP1Prime (capacity layout elf.resolve?))
      (fun _ => 3 * capacity layout elf.resolve? - 1) :=
  CleanArkLib.Extraction.knowledge ambient protocol V oracle _ _ _ (opened_sound layout elf)

/-- A single program fixed before the game recovers the same executing tape
from every valid output within the optimal budget for canonical queues. -/
theorem knowledge_checked (elf : ElfBootClaim) (V : Verifier ambient protocol Unit Unit)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)) :
    V.nonAdaptiveKnowledgeSoundnessWithUniformResources oracle
      {z | elf.Executes z.2} {z | (Public.system layout).satisfies elf () () z.2}
      (decoder protocol (Packed.Assignment layout elf.resolve?))
      (project ambient protocol (checked ∘ source layout elf.resolve?)) 0
      (access ambient protocol (source layout elf.resolve?))
      (checkedProgram SP1Prime (capacity layout elf.resolve?))
      (fun _ => Reader.checkedBudget (capacity layout elf.resolve?)) :=
  CleanArkLib.Extraction.checked_knowledge ambient protocol V oracle _ _ _
    (by decide : 2 ^ 8 < SP1Prime) (queue_accepted layout elf.resolve?) (opened_sound layout elf)

end SP1Clean.Export.BootTables.FieldReads
