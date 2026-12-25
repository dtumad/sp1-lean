module

public import SP1Clean.Export.BootWordCheck
public import SP1Clean.Export.BootWordScan
public import SP1Clean.Native.Operations.HintQueueWordSource
public import ToClean.Air.OrderedProvider

/-! # Fixed word provider from the packed incoming queue

Every source slot contributes a gated word candidate and every destination
slot a gated seven-field comparison. Strict order at the destination fixes
the physical assignment even though the ledger forgets the message order.
The original native channel retains its own count at each occupied row.
-/

public section

open Clean

namespace SP1Clean.Export.BootWordCells
open Air.Flat Circuit Gadgets Semantics Semantics.HintQueue BootWordOrder BootWordKey BootWordScan

variable {width m n : Nat}

/-- Independent of the HINT_READ consumer channel and its lookup multiplicities. -/
@[expose] def channel : Channel SP1Field (fields 7) where
  name := "sp1.boot.hint_words"
  Guarantees _ _ := True

/-- Arithmetic scan, projected messages, physical order and occupied cells. -/
@[expose] def Installed (check : ∀ m, PackedRows.Bank WordRecord m SP1Field → Prop) (x : ByteChunks.Input n SP1Field)
    (m : Nat) (flags : List SP1Field) (cells : List (Array SP1Field)) : Prop :=
  PackedRows.WiredOrder channel (candidates (ByteChunks.slots x)) compact m (check m) flags cells

/-- The bound counts every available site on both sides of the auxiliary channel. -/
theorem ledger_fits (x : ByteChunks.Input n SP1Field) (small : n + m < SP1Prime) :
    (candidates (ByteChunks.slots x)).length + m < ringChar SP1Field := by
  rw [candidates_length, ByteChunks.slots, List.length_ofFn, ZMod.ringChar_zmod_n]
  exact small

theorem source_spec (xs : List Bytes) (room : ByteChunks.cost xs ≤ n)
    (fit48 : ByteChunks.cost xs < 2^48) :
    let x := ByteChunks.pack (p := SP1Prime) n xs
    PackedRows.Binary (candidates (ByteChunks.slots x)) ∧
      (PackedRows.selected (candidates (ByteChunks.slots x))).Perm
        ((sourceWordRows (p := SP1Prime) xs).map compact) := by
  dsimp only
  rw [BootWordOrder.source_eq xs fit48, ByteChunks.slots_pack room]
  exact candidates_spec _ _ fit48

theorem installed_iff (check : ∀ m, PackedRows.Bank WordRecord m SP1Field → Prop)
    (correct : ∀ b : PackedRows.Bank WordRecord m SP1Field, (PrefixMask.circuit m).Spec b.1 →
      (check m b ↔ BootWordCheck.check b))
    (xs : List Bytes) (room : ByteChunks.cost xs ≤ n)
    (small : n + m < SP1Prime) (input : TableSlots.Input width m SP1Field)
    (mask : (PrefixMask.circuit m).Spec input.1) :
    Installed check (ByteChunks.pack n xs) m input.1.toList (input.2.toList.map Vector.toArray) ↔
      WitnessGeneration.Fits (HostHintQueue.sourceWord (p := SP1Prime) xs)
        ((TableSlots.opened input).map Vector.toArray) := by
  have fit : ByteChunks.cost xs < SP1Prime := (room.trans (Nat.le_add_right _ _)).trans_lt small
  have fit48 : ByteChunks.cost xs < 2^48 := fit.trans (by decide)
  have unique : (sourceWordRows (p := SP1Prime) xs).Nodup := by
    rw [BootWordOrder.source_eq xs fit48]
    exact nodup xs fit48
  let x := ByteChunks.pack (p := SP1Prime) n xs
  have source := source_spec xs room fit48
  have table : HostHintQueue.sourceWordInventory (p := SP1Prime) xs =
      StaticTable.ofRows "sp1.native.hint_source_words" (sourceWordRows xs) := by
    unfold ByteChunks.cost at fit48
    rw [HostHintQueue.sourceWordInventory, ite_eq_left fit48, sourceWordTable]
  erw [HostHintQueue.sourceWord, StaticTable.payload_fits_iff]
  rw [table]
  refine PackedRows.wiredOrder_iff channel _ compact (check m)
    "sp1.native.hint_source_words" _ unique source.1 (ledger_fits x small) source.2
    ?_ input mask
  intro b prefixMask
  rw [correct b prefixMask]
  exact BootWordCheck.check_iff xs fit b prefixMask

end SP1Clean.Export.BootWordCells
