module

public import SP1Clean.Export.BootWordCheck
public import SP1Clean.FormalModel.Contracts.HintQueueSnapshot
public import ToClean.Air.ChunkSequence

/-! # Queue counts from a packed byte tape

The aligned word scan already accumulates the start markers for its
reverse indices. Retain that count and sum the word gates in the same
scan result. Empty and exactly aligned buffers include a final padded word.
-/

public section

open Clean

namespace SP1Clean.Export.BootQueueCounts
open Air.Flat Gadgets Semantics Semantics.HintQueue

variable {n : Nat}

/-- The number of word rows and the number of buffers, in that order.
Only the public tape capacity determines the positions read. -/
@[expose] def counts {R : Type} [Zero R] [One R] [OfNat R 8] [Mul R] [Sub R] [Add R]
    (x : ByteChunks.Input n R) : R × R :=
  let q := ChunkRows.scan (fun _ => ()) (Vector.replicate 8 (0 : R), 0) (ByteChunks.slots x)
  ((q.2.2.map Prod.fst).sum, q.1)

private theorem gates (ys : List (SP1Field × Unit)) (bits : PackedRows.Binary ys) :
    (ys.map Prod.fst).sum = ((PackedRows.selected ys).length : SP1Field) := by
  induction ys with
  | nil => simp [PackedRows.selected]
  | cons y ys ih =>
    obtain ⟨bit, rest⟩ := List.forall_mem_cons.mp bits
    rw [List.map_cons, List.sum_cons, ih rest]
    rcases bit with off | on
    · simp [PackedRows.selected, off]
    · simp [PackedRows.selected, on, add_comm]

private theorem sequence_length (xs : List Bytes) :
    (ChunkRows.sequence (p := SP1Prime) (fun _ => ()) xs).length = HostHintSnapshot.wordRows xs := by
  induction xs with
  | nil => rfl
  | cons bs xs ih =>
    simp only [ChunkRows.sequence, List.length_append, List.length_map, List.length_range,
      ih, HostHintSnapshot.wordRows, List.map_cons, List.sum_cons, wordCount]

/-- Both equalities are field equalities, independent of the tape's size relative to the prime. -/
theorem counts_pack (xs : List Bytes) (room : ByteChunks.cost xs ≤ n) :
    counts (ByteChunks.pack (p := SP1Prime) n xs) =
      ((HostHintSnapshot.wordRows xs : SP1Field), (xs.length : SP1Field)) := by
  obtain ⟨bits, same⟩ := ChunkRows.candidates_spec (p := SP1Prime) (fun _ => ()) xs
    (n - ByteChunks.cost xs)
  have words := gates _ bits
  rw [same, sequence_length] at words
  rw [counts, ByteChunks.slots_pack room]
  exact Prod.ext words (ChunkRows.scan_markers (fun _ => ()) xs _ _)

theorem wordRows_pack (xs : List Bytes) (room : ByteChunks.cost xs ≤ n) :
    (counts (ByteChunks.pack (p := SP1Prime) n xs)).1 = (HostHintSnapshot.wordRows xs : SP1Field) :=
  congrArg Prod.fst (counts_pack xs room)

theorem buffers_pack (xs : List Bytes) (room : ByteChunks.cost xs ≤ n) :
    (counts (ByteChunks.pack (p := SP1Prime) n xs)).2 = (xs.length : SP1Field) :=
  congrArg Prod.snd (counts_pack xs room)

/-- A checked address matching a bounded field count recovers its exact canonical limbs. -/
theorem address_iff (a : fields 3 SP1Field) (k : Nat) (bound : k < SP1Prime) :
    BootWordCheck.coordinate a ∧ BootWordKey.scalar a = (k : SP1Field) ↔ a = Address.ofNat k := by
  rw [BootWordCheck.coordinate_iff, BootWordKey.scalar_eq]
  constructor
  · rintro ⟨⟨bounded, small⟩, same⟩
    have eq := congrArg ZMod.val same
    rw [ZMod.val_natCast_of_lt small, ZMod.val_natCast_of_lt bound] at eq
    exact (Address.ofNat_toNat bounded).symm.trans (congrArg Address.ofNat eq)
  · rintro rfl
    rw [Address.toNat_ofNat _ (bound.trans (by decide))]
    exact ⟨⟨Address.bounded_ofNat _, bound⟩, rfl⟩

end SP1Clean.Export.BootQueueCounts
