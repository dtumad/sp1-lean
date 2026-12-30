/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.BootEditWitness
public import ToClean.Gadgets.CheckedByteChunkReads

/-! # The field cost of disclosing one boot assignment

This is the entire opening. Its size is determined by the public layout, even
when the private source tape is empty. The inverse does no validation. A
malformed message is still one assignment subject to the same local checks.
-/

@[expose] public section

open Clean

namespace SP1Clean.Export.BootTables.Opening
open Circuit Semantics FormalModel BootExecution
attribute [local irreducible] NativeShard.SpatialReads.Payload.assembly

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

open Gadgets.ByteChunks

/-- Embed the queue cells as distinct addresses in the disclosed assignment. -/
def queueAddress : Reader.Col × Fin l.advice.queue ↪ Fin (width c l) :=
  Function.Embedding.trans
    ⟨Reader.address, Reader.address_injective⟩ (Fin.castLEEmb (by rw [width_eq]; omega))

/-- Read one field directly from the opening. The source queue occupies its
first three columns. No other part of the assignment needs to be decoded. -/
def queueCell (wire : Vector SP1Field (width c l)) (i : Reader.Col × Fin l.advice.queue) : SP1Field :=
  wire[(queueAddress c l i).val]

/-- Direct access and access through the typed assignment give identical answers
on every field vector, even when the verifier would reject its contents. -/
theorem queueCell_eq (wire : Vector SP1Field (width c l)) :
    queueCell c l wire = Reader.cell ((equiv c l).symm wire).advice.source := by
  obtain ⟨w, rfl⟩ := (equiv c l).surjective wire
  rw [Equiv.symm_apply_apply]
  funext i
  have h : (Reader.address i).val < size (Advice l.advice c.publicInputs.replies.length) := by
    have := (Reader.address i).isLt
    rw [advice_size]
    omega
  rw [Reader.cell_eq_get]
  unfold queueCell
  trans (toElements (M := Advice l.advice c.publicInputs.replies.length) w.advice)[(Reader.address i).val]
  · exact Vector.getElem_append_left
      (xs := toElements (M := Advice l.advice c.publicInputs.replies.length) w.advice)
      (ys := toElements (M := ProvablePair (FinalMemoryChange.Opening l.words)
        (fields (cellCount c l.tables))) (w.edits, w.cells)) h
  · change (ProvableStruct.structToElements (α := Advice l.advice c.publicInputs.replies.length)
      w.advice)[(Reader.address i).val]'h = _
    rw [ProvableStruct.structToElements_eq]
    rcases w with ⟨⟨_, _, _, _, _, _, _, _⟩, _, _⟩
    apply Vector.getElem_append_left (Reader.address i).isLt

/-- Decode the private tape with only indexed reads from the disclosed vector. -/
def readEncoded (wire : Vector SP1Field (width c l)) : List Bytes :=
  Reader.run (queueCell c l wire) (Reader.decode l.advice.queue)

/-- The encoded reader recovers the tape of this very opening at the same
price as on typed queues. This does not charge obtaining the vector. -/
theorem readEncoded_eq (wire : Vector SP1Field (width c l)) :
    readEncoded c l wire = ((equiv c l).symm wire).hints ∧
      Reader.reads (queueCell c l wire) (Reader.decode l.advice.queue) = 3 * l.advice.queue - 1 := by
  constructor
  · rw [readEncoded, queueCell_eq, Reader.decode_eq]
    rfl
  · exact Reader.decode_charge _ _

/-- Even with random access to the entire opening, exact tape recovery on
all raw assignments requires the same worst-case budget. This includes
assignments rejected by the verifier. -/
theorem readEncoded_budget_iff (b : ℕ) :
    (∃ t : PFunctor.FreeM (PFunctor.monomial (Fin (width c l)) SP1Field) (List Bytes),
      (∀ v : Vector SP1Field (width c l),
        Reader.run (fun i : Fin (width c l) => v[i]) t = readEncoded c l v) ∧
      t.IsChargeBound (fun _ => 1) b) ↔ 3 * l.advice.queue - 1 ≤ b :=
  Reader.vector_budget_iff (by decide : 2 ^ 8 < SP1Prime) (queueAddress c l) b

/-- The best uniform budget with random access to the entire opening when just the
source queue must be canonical. The other fields need not satisfy the boot relation. -/
theorem readEncoded_canonical_budget_iff (b : ℕ) :
    (∃ t : PFunctor.FreeM (PFunctor.monomial (Fin (width c l)) SP1Field) (List Bytes),
      (∀ v : Vector SP1Field (width c l),
        (∃ x, (circuit l.advice.queue (by decide : 2 ^ 8 < SP1Prime)).Spec x ∧
          queueCell c l v = Reader.cell x) →
        Reader.run (fun i : Fin (width c l) => v[i]) t = readEncoded c l v) ∧
      t.IsChargeBound (fun _ => 1) b) ↔ Reader.checkedBudget l.advice.queue ≤ b :=
  Reader.canonical_vector_budget_iff (by decide : 2 ^ 8 < SP1Prime) (queueAddress c l) b

end SP1Clean.Export.BootTables.Opening
