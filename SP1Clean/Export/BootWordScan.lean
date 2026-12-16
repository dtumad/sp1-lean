module

public import SP1Clean.Export.BootWordKey
public import SP1Clean.Math.ByteWord
public import ToClean.Air.PackedRows
public import ToClean.Gadgets.ChunkWindows
import SP1Clean.Math.WordEquality

/-! # Fixed word candidates on a flat byte tape

Each physical slot is one candidate. A marker starts word zero. Each
eighth byte starts a further word, even if it is the last byte in the
chunk. The window stops at the next marker, giving exactly the native
padding. A reverse sum of markers assigns the persistent queue pointer.
No candidate uses a private array index or a private loop bound.
-/

@[expose] public section

namespace SP1Clean.Export.BootWordScan
open Semantics Semantics.HintQueue Soundness.Target BootWordOrder BootWordKey
open Gadgets.ByteChunks Air.Flat.PackedRows

/-- One bit per byte position, and the current word index. -/
abbrev Cursor (R : Type) := Vector R 8 × R

/-- A data slot rotates the one-hot phase, a marker resets it, padding clears it. -/
def advance {R : Type} [Zero R] [One R] [Mul R] [Sub R] [Add R]
    (s : Cursor R) (t : Slot R) : Cursor R :=
  let phase : Vector R 8 := Vector.ofFn fun i =>
    t.2.1 * s.1[(i.val + 7) % 8] + (t.1 - t.2.1) * (if i.val = 0 then 1 else 0)
  (phase, t.2.1 * (s.2 + phase[0]))

/-- The compact word message uses a suffix count of later markers. -/
def message {R : Type} [Zero R] [One R] [OfNat R 256] [Mul R] [Sub R] [Add R]
    (later index : R) (ts : List (Slot R)) : fields 7 R :=
  let w := Word.ofBytes (window ts)
  #v[later + 1, index, w[0], w[1], w[2], w[3], 1 - liveThrough ts 8]

/-- The forward cursor and backward count use the same tape. -/
def scan {R : Type} [Zero R] [One R] [OfNat R 256] [Mul R] [Sub R] [Add R] (s : Cursor R) :
    List (Slot R) → R × List (R × fields 7 R)
  | [] => (0, [])
  | t :: ts =>
    let next := advance s t
    let q := scan next ts
    (q.1 + (t.1 - t.2.1), (next.1[0], message q.1 next.2 ts) :: q.2)

theorem scan_length (s : Cursor Fp) (ts : List (Slot Fp)) :
    (scan s ts).2.length = ts.length := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => rw [scan, List.length_cons, List.length_cons, ih]

/-- The cursor immediately after the marker and `k` bytes. -/
def atByte (k : Nat) : Cursor Fp :=
  (Vector.ofFn fun i => if k % 8 = i.val then 1 else 0, ((k / 8 : Nat) : Fp))

theorem advance_marker (s : Cursor Fp) : advance s marker = atByte 0 := by
  apply Prod.ext
  · ext i h
    simp [advance, marker, atByte, eq_comm]
  · simp [advance, marker, atByte]

theorem advance_byte (k : Nat) (b : BitVec 8) :
    advance (atByte k) (octet b) = atByte (k + 1) := by
  have phase : (advance (atByte k) (octet b)).1 = (atByte (k+1)).1 := by
    apply Vector.ext
    intro i h
    simp only [advance, atByte, octet, Vector.getElem_ofFn, one_mul, sub_self, zero_mul, add_zero]
    exact if_congr (by omega) rfl rfl
  refine Prod.ext phase ?_
  change (1 : Fp) * ((atByte k).2 + (advance (atByte k) (octet b)).1[0]) = _
  rw [phase, one_mul]
  simp only [atByte, Vector.getElem_ofFn]
  split
  · rw [show (k+1) / 8 = k/8 + 1 by omega, Nat.cast_add, Nat.cast_one]
  · rw [show (k+1) / 8 = k/8 by omega, add_zero]

/-- A selected position carries the full native word and its final flag. -/
theorem message_eq (bs : Bytes) (xs : List Bytes) (pad j : Nat)
    (hp : xs.length + 1 < 2^48) (hj : j < 2^48) (inside : j*8 ≤ bs.length) :
    message (xs.length : Fp) (j : Fp) ((bs.drop (j*8)).map octet ++ tape xs pad) =
      compact (WordRecord.encode (xs.length + 1) bs j) := by
  have bytes : window ((bs.drop (j*8)).map octet ++ tape (p := SP1Prime) xs pad) =
      (wordBytes bs j).map (fun b => (b.toNat : Fp)) := by
    rw [window_bytes]
    apply Vector.ext
    intro i hi
    simp only [wordBytes, Vector.getElem_map, Vector.getElem_ofFn, List.getElem?_drop]
  have word : Word.ofBytes (window ((bs.drop (j*8)).map octet ++ tape (p := SP1Prime) xs pad)) =
      bitVecToWord (wordValue bs j) := by
    rw [bytes]
    apply Word.eq_of_toBitVec64_eq (Word.ofBytes_isU64 _) (isU64_bitVecToWord _)
    rw [Word.toBitVec64_ofBytes, toBitVec64_bitVecToWord]
    rfl
  have last : 1 - liveThrough ((bs.drop (j*8)).map octet ++ tape (p := SP1Prime) xs pad) 8 =
      if j+1 = wordCount bs then 1 else 0 := by
    rw [liveThrough_bytes, List.length_drop, wordCount]
    split_ifs <;> first | omega | simp
  rw [compact_encode _ _ _ hp hj]
  simp only [message, word, last, Nat.cast_add, Nat.cast_one]

end SP1Clean.Export.BootWordScan
