/-
Authors: Devon Tuma
-/
module

public import BootTables.WordRead
public import BootTables.Snapshot

/-! # Outgoing queue words and private links

The ranked channel authenticates the word order and content. The fixed shape
occupies the prefix of each physical row. Both links and the count come from the
rest of that same row and remain inputs to the ensemble interactions.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Snapshot
open Air.Flat Circuit Gadgets Semantics HostHintSnapshot BootSnapshotOrder BootSnapshotBank
open BootSnapshotKey BootSnapshotCells
attribute [local instance 2000] FiniteField.instDecidableEq

variable {n m : Nat}

private instance (tag : SP1Field) (r : Payload SP1Field) :
    Decidable (keys BootWordCheck.coordinate tag r) := by
  unfold keys
  infer_instance

private theorem entry_congr {xs : List (Payload SP1Field)} {mask : Vector SP1Field m}
    {a b : PackedRows.Bank Payload m SP1Field}
    (left : PackedRows.Canonical xs mask a) (right : PackedRows.Canonical xs mask b) (i : Fin m) :
    entry a i = entry b i := by
  simp only [entry, left.2.1 i, right.2.1 i]
  by_cases live : i.val < xs.length
  · rw [left.value i live, right.value i live]
  · have off {k : Nat} (v : Vector SP1Field k) : v.map (fun _ => (0 : SP1Field)) = 0 := by
      ext j h
      simp
    simp only [ite_eq_right live, zero_mul, off]

private def checkCells (b : PackedRows.Bank Payload m SP1Field) (p : ProviderInput m) : Bool :=
  let data := p.rows.toArray
  (List.finRange m).all fun i =>
    p.mask[i.val] == 0 || TableSlots.checkPrefix (ProvablePair Links field) (entry b i) data[i.val]?

private theorem checkCells_iff (b : PackedRows.Bank Payload m SP1Field) (p : ProviderInput m) :
    checkCells b p = true ↔ TableSlots.Wired p.mask p.rows (fun i => cell (entry b i)) := by
  simp only [checkCells, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    beq_iff_eq, List.getElem?_toArray, TableSlots.checkPrefix_iff, TableSlots.Wired, cell, Prod.exists]
  exact forall_congr' fun _ => or_iff_not_imp_left

def check (xs : List Bytes) (p : ProviderInput m) : Bool :=
  let b := PackedRows.bankOf (rows xs) m
  PackedRows.checkPadding p.mask b.1 &&
    decide (∀ i : Fin m, keys BootWordCheck.coordinate b.1[i.val] b.2[i.val]) && checkCells b p

/-- Eight message coordinates and the running ordinal at each physical position. -/
def messages (xs : List Bytes) (m : Nat) (x : ByteChunks.Input n SP1Field) :
    LogUpCircuit.Input channel.toRaw.arity (n + m) SP1Field :=
  PackedRows.readRanked (source x) (PackedRows.bankOf (rows xs) m) compact channel n
    (by rw [source, ChunkRows.candidates_length, ByteChunks.slots, List.length_ofFn])

theorem check_iff (xs : List Bytes) (p : ProviderInput m)
    (x : ByteChunks.Input n SP1Field) (pack : x = ByteChunks.pack n xs)
    (room : ByteChunks.cost xs ≤ n) (small : n + m < SP1Prime) :
    check xs p = true ∧ LogUpCircuit.Balanced (messages xs m x) ↔
      BootSnapshotCells.Installed HintWords.coordinate x m p.mask.toList p.rows := by
  subst x
  simp only [check, messages, Bool.and_eq_true, PackedRows.checkPadding_iff, decide_eq_true_eq,
    checkCells_iff, PackedRows.readRanked_iff, HintWords.coordinate_eq]
  constructor
  · rintro ⟨⟨⟨pad, bounds⟩, wired⟩, balanced⟩
    exact ⟨_, _, rfl, ⟨pad, bounds, balanced⟩, wired⟩
  · rintro ⟨bits, bank, eq, valid, wire⟩
    have same := Vector.toList_inj.mp eq
    subst bits
    have original := (valid_iff xs room small _ _).mp valid
    have made := PackedRows.canonical_bankOf _ _ original.2.2.1 original.2.2.2.1
    have checks := (valid_iff xs room small _ _).mpr made
    refine ⟨⟨⟨checks.1, checks.2.1⟩, ?_⟩, checks.2.2⟩
    intro i live
    rw [entry_congr made original i]
    exact wire i live

end SP1Clean.Export.BootTables.Snapshot
