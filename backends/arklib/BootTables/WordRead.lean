/-
Authors: Devon Tuma
-/
module

public import BootTables.HintWords
public import BootTables.ProviderInput
public import ToClean.Air.PackedRead

/-! # Reconstructing incoming hint words from the same tape

The physical provider and both ordering checks use one dense array. The order
rule is local. Its separate seven-coordinate channel compares that array with
the candidate at every tape position, including the inactive positions.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.HintWords
open Air.Flat Circuit Gadgets Semantics Semantics.HintQueue BootWordKey BootWordScan
attribute [local instance 2000] FiniteField.instDecidableEq

variable {m n : Nat}

/-- Executable form of the slack condition, including all three limb bounds. -/
instance (a : fields 3 SP1Field) : Decidable (BootWordCheck.coordinate a) := by
  letI : Decidable (Address.Bounded a) := by
    unfold Address.Bounded
    infer_instance
  exact decidable_of_iff _ (BootWordCheck.coordinate_iff a).symm

private instance (b : PackedRows.Bank WordRecord m SP1Field) : Decidable (BootWordCheck.check b) := by
  unfold BootWordCheck.check BootWordCheck.keys
  change Decidable (_ ∧ ∀ i : Fin (m-1),
    Word.toNat (BootWordCheck.pair b i).1 < Word.toNat (BootWordCheck.pair b i).2)
  infer_instance

private theorem canonical (xs : List Bytes) (room : ByteChunks.cost xs ≤ n)
    (small : n + m < SP1Prime) (flags : Vector SP1Field m) (b : PackedRows.Bank WordRecord m SP1Field) :
    let src := candidates (ByteChunks.slots (ByteChunks.pack (p := SP1Prime) n xs))
    PackedRows.Ordered BootWordCells.channel src compact (ordered m) flags b ↔
      PackedRows.Canonical (sourceWordRows xs) flags b := by
  have fit : ByteChunks.cost xs < SP1Prime := (room.trans (Nat.le_add_right _ _)).trans_lt small
  have source := BootWordCells.source_spec xs room (fit.trans (by decide))
  refine PackedRows.ordered_iff _ _ _ _ _ source.1 (BootWordCells.ledger_fits _ small)
    source.2 ?_ flags b
  intro bank mask
  rw [ordered_iff bank mask]
  exact BootWordCheck.check_iff xs fit bank mask

/-- The order checker compares only adjacent words. -/
def check (xs : List Bytes) (p : ProviderInput m) : Bool :=
  let b := PackedRows.bankOf (sourceWordRows (p := SP1Prime) xs) m
  PackedRows.checkPadding p.mask b.1 && decide (BootWordCheck.check b) &&
    PackedRows.checkCells b p.mask p.rows

/-- Each of the seven fields is sent unchanged, including the last-word bit. -/
def messages (xs : List Bytes) (m : Nat) (tape : ByteChunks.Input n SP1Field) :
    LogUpCircuit.Input BootWordCells.channel.toRaw.arity (n + m) SP1Field :=
  PackedRows.readMessages (candidates (ByteChunks.slots tape))
    (PackedRows.bankOf (sourceWordRows xs) m) compact BootWordCells.channel n
    (by rw [candidates_length, ByteChunks.slots, List.length_ofFn])

theorem check_iff (xs : List Bytes) (p : ProviderInput m)
    (tape : ByteChunks.Input n SP1Field) (pack : tape = ByteChunks.pack n xs)
    (room : ByteChunks.cost xs ≤ n) (small : n + m < SP1Prime) :
    check xs p = true ∧ LogUpCircuit.Balanced (messages xs m tape) ↔
      BootWordCells.Installed ordered tape m p.mask.toList p.rows := by
  subst tape
  rw [BootWordCells.Installed, PackedRows.WiredOrder,
    PackedRows.wiredWith_iff _ _ _ _ (canonical xs room small p.mask)]
  simp only [check, messages, Bool.and_eq_true, PackedRows.checkPadding_iff, decide_eq_true_eq,
    PackedRows.checkCells_iff, PackedRows.readMessages_iff, PackedRows.Ordered, and_assoc]
  apply and_congr_right
  intro pad
  obtain ⟨k, fit, flags, _, _⟩ := (TablePadding.equations_spec _).mp pad
  rw [ordered_iff _ ⟨k, fit, flags⟩]
  tauto

end SP1Clean.Export.BootTables.HintWords
