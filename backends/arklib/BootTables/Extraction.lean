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

/-- A single tape executes the ELF and is recovered both by direct indexed
reads and by the fixed ArkLib program for every transcript and pair of logs.
Keeping the direct result makes the claim meaningful for an empty transcript type. -/
def Recovered (c : BootClaim) (elf : ElfBootClaim) (w : Committed.Message layout c) : Prop :=
  Public.Satisfies layout c w ∧ ∃ hs,
    Opening.readEncoded c (layout c) (Opening.equiv c (layout c) w) = hs ∧
    elf.Executes hs ∧ ∀ tr lp lv, (access ambient protocol (source layout (some c))).run
      (program SP1Prime (capacity layout (some c))) ⟨(), tr, w, lp, lv⟩ = some hs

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
  refine and_congr_right fun _ => ⟨?_, fun ok => ⟨_, rfl, ok, run_eq ambient protocol layout c w⟩⟩
  rintro ⟨_, rfl, ok, _⟩
  exact ok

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
      (fun _ => 3 * capacity layout elf.resolve? - 1) := by
  apply CleanArkLib.Extraction.knowledge
  intro v ok
  rw [← Reader.decode_eq]
  exact readSuffix_sound layout elf v ok

end SP1Clean.Export.BootTables.FieldReads
