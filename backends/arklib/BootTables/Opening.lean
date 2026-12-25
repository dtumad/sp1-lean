/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.BootEditWitness

/-! # The field cost of disclosing one boot assignment

This is the entire opening. Its size is determined by the public layout, even
when the private source tape is empty. The inverse does no validation. A
malformed message is still one assignment subject to the same local checks.
-/

@[expose] public section

open Clean

namespace SP1Clean.Export.BootTables.Opening
open Circuit Semantics FormalModel BootExecution

variable (c : BootClaim) (l : Layout)

abbrev Fields :=
  ProvablePair (Advice l.advice c.publicInputs.replies.length)
    (ProvablePair (FinalMemoryChange.Opening l.words) (fields (cellCount c l.tables)))

def width := size (Fields c l)

private theorem advice_size (a : AdviceCapacity) (r : Nat) :
    size (Advice a r) = 6 * a.queue + 4 * a.output + r + 9 := by
  change (a.queue + a.queue + a.queue) + ((a.queue + a.queue + a.queue) +
    ((a.output + a.output) + ((a.output + a.output) + (r + (4 + (4 + (1 + 0))))))) = _
  omega

/-- The input and output queues contain three fields per position. Each
output stream uses two, each change uses ten, and the two four-limb words
and one increment flag use nine. The reply cursor is a unary prefix. -/
theorem width_eq :
    width c l = cellCount c l.tables + 10 * l.words + 6 * l.advice.queue +
      4 * l.advice.output + c.publicInputs.replies.length + 9 := by
  change size (Advice l.advice c.publicInputs.replies.length) +
    (l.words * 10 + cellCount c l.tables) = _
  rw [advice_size]
  omega

/-- Encoding and decoding are inverse on the whole public field vector. -/
def equiv : EditWitness c l ≃ Vector SP1Field (width c l) where
  toFun w := toElements (M := Fields c l) (w.advice, w.edits, w.cells)
  invFun v :=
    let x := fromElements (M := Fields c l) v
    ⟨x.1, x.2.1, x.2.2⟩
  left_inv w := by simp only [ProvableType.fromElements_toElements]
  right_inv v := ProvableType.toElements_fromElements (M := Fields c l) v

/-- Equality of the full disclosed assignment, available for the reference
commitment without a classical equality oracle. -/
def same : DecidableEq (EditWitness c l) :=
  fun a b => decidable_of_iff (equiv c l a = equiv c l b) (equiv c l).injective.eq_iff

end SP1Clean.Export.BootTables.Opening
