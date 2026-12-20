module

public import SP1Clean.Export.BootWordKey
public import SP1Clean.Math.ByteWord
public import ToClean.Air.ChunkSequence
import SP1Clean.Math.WordEquality

/-! # Incoming hint messages on the shared byte tape

The incoming queue uses a reverse index, unlike the outgoing snapshot
which numbers rows in tape order. Both consume the same aligned windows.
The node table carries the length, so the incoming word keys omit it.
-/

@[expose] public section

open Clean

namespace SP1Clean.Export.BootWordScan
open Semantics Semantics.HintQueue BootWordOrder BootWordKey
open Air.Flat Gadgets.ByteChunks PackedRows

/-- The shared window interpreted as a four-limb SP1 word. -/
theorem value_eq (ptr : Nat) (bs : Bytes) (j : Nat) :
    Word.ofBytes (ChunkRows.word (p := SP1Prime) ptr bs j).bytes =
      Word.ofBitVec64 (wordValue bs j) := by
  have bytes : (ChunkRows.word (p := SP1Prime) ptr bs j).bytes =
      (wordBytes bs j).map (fun b => (b.toNat : SP1Field)) := by
    apply Vector.ext
    intro i hi
    simp only [ChunkRows.word, wordBytes, Vector.getElem_map, Vector.getElem_ofFn]
  rw [bytes]
  apply Word.eq_of_toBitVec64_eq (Word.ofBytes_isU64 _) (Word.isU64_ofBitVec64 _)
  rw [Word.toBitVec64_ofBytes, Word.toBitVec64_ofBitVec64]
  rfl

/-- The two compressed coordinates, all four value limbs and the final flag. -/
def message {R : Type} [OfNat R 256] [Mul R] [Add R] (f : ChunkRows.Frame R) : fields 7 R :=
  let w := Word.ofBytes f.bytes
  #v[f.reverseIndex, f.index, w[0], w[1], w[2], w[3], f.last]

theorem message_eq (ptr : Nat) (bs : Bytes) (j : Nat) (hp : ptr < 2^48) (hj : j < 2^48) :
    message (ChunkRows.word (p := SP1Prime) ptr bs j) = compact (WordRecord.encode ptr bs j) := by
  rw [compact_encode _ _ _ hp hj]
  simp only [message, value_eq]
  simp only [ChunkRows.word, wordCount, Nat.add_right_cancel_iff]

/-- One public candidate per physical position, including vacant slots. -/
def candidates {R : Type} [Zero R] [One R] [OfNat R 8] [OfNat R 256] [Mul R] [Sub R] [Add R]
    (ts : List (Slot R)) : List (R × fields 7 R) :=
  ChunkRows.candidates message ts

theorem candidates_length (ts : List (Slot SP1Field)) : (candidates ts).length = ts.length :=
  ChunkRows.candidates_length _ _

private theorem sequence_perm (xs : List Bytes) (fit : cost xs < 2^48) :
    (ChunkRows.sequence (p := SP1Prime) message xs).Perm ((rows xs).map compact) := by
  induction xs with
  | nil => simp [ChunkRows.sequence, rows]
  | cons bs xs ih =>
    simp only [cost, List.length_cons, List.map_cons, List.sum_cons] at fit
    have rest := ih (by unfold cost; omega)
    have ptr : xs.length + 1 < 2^48 := by omega
    have order : rows (bs :: xs) = rows xs ++
        (List.range (wordCount bs)).map (WordRecord.encode (xs.length+1) bs) := by
      simp only [rows, List.reverse_cons, List.zipIdx_append, List.length_reverse, Nat.zero_add,
        List.flatMap_append, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    rw [order, List.map_append, List.map_map, ChunkRows.sequence]
    refine (List.Perm.append ?_ rest).trans List.perm_append_comm
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro j hj
    exact message_eq _ _ _ ptr (by have := List.mem_range.mp hj; omega)

theorem candidates_spec (xs : List Bytes) (pad : Nat) (fit : cost xs < 2^48) :
    Binary (candidates (tape (p := SP1Prime) xs pad)) ∧
      (selected (candidates (tape xs pad))).Perm ((rows xs).map compact) := by
  obtain ⟨bits, exactRows⟩ := ChunkRows.candidates_spec (p := SP1Prime) message xs pad
  exact ⟨bits, exactRows.symm ▸ sequence_perm xs fit⟩

end SP1Clean.Export.BootWordScan
