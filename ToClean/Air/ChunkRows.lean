module

public import ToClean.Air.PackedRows
public import ToClean.Gadgets.ChunkWindows

/-! # Word rows on a fixed tape of byte chunks

Clean's byte masks identify a sequence of arbitrary chunks. An aligned
consumer needs one row at every marker and one after each eighth byte,
including an extra row if a chunk fills its last word exactly. This scan
uses one physical candidate per tape slot. Both the byte positions and
the direction in which the consumer numbers chunks can be private.

All indices into the tape are public. A forward phase counts bytes and
a backward pass counts later markers and bytes up to the next marker.
The output is parametric in the fields the consumer needs.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.ChunkRows
open Gadgets.ByteChunks PackedRows

/-- One bit per byte position, and the current word index. -/
abbrev Cursor (R : Type) := Vector R 8 × R

/-- A data slot rotates the one-hot phase, a marker resets it, padding clears it. -/
def advance {R : Type} [Zero R] [One R] [Mul R] [Sub R] [Add R]
    (s : Cursor R) (t : Slot R) : Cursor R :=
  let phase : Vector R 8 := Vector.ofFn fun i =>
    t.2.1 * s.1[(i.val + 7) % 8] + (t.1 - t.2.1) * (if i.val = 0 then 1 else 0)
  (phase, t.2.1 * (s.2 + phase[0]))

/-- The data available at every word boundary, before choosing a channel. -/
structure Frame (R : Type) where
  /-- One plus the number of subsequent chunks. -/
  reverseIndex : R
  /-- First word of the chunk. -/
  first : R
  /-- The zero-based index in this chunk. -/
  index : R
  /-- Number of bytes in this chunk, excluding padding. -/
  length : R
  /-- Eight little-endian octets with trailing zeroes. -/
  bytes : Vector R 8
  /-- Final word of this chunk, possibly entirely padding. -/
  last : R

variable {A R : Type}

section
variable [Zero R] [One R] [OfNat R 8] [Mul R] [Sub R] [Add R]

/-- The remaining bytes are read from a shared suffix count. -/
def frame (later start index remaining : R) (ts : List (Slot R)) : Frame R :=
  ⟨later + 1, start, index, index * 8 + remaining, window ts, 1 - liveThrough ts 8⟩

/-- Return the two suffix counts and the gated payloads at the public positions. -/
def scan (emit : Frame R → A) (s : Cursor R) :
    List (Slot R) → R × R × List (R × A)
  | [] => (0, 0, [])
  | t :: ts =>
    let next := advance s t
    let q := scan emit next ts
    let start := t.1 - t.2.1
    (q.1 + start, t.2.1 * (q.2.1 + 1),
      (next.1[0], emit (frame q.1 start next.2 q.2.1 ts)) :: q.2.2)

/-- The candidates in tape order, retaining the unselected positions. -/
def candidates (emit : Frame R → A) (ts : List (Slot R)) : List (R × A) :=
  (scan emit (Vector.replicate 8 0, 0) ts).2.2

end

variable {p : Nat} [Fact p.Prime]
local notation "Fp" => ZMod p

theorem scan_length (emit : Frame Fp → A) (s : Cursor Fp) (ts : List (Slot Fp)) :
    (scan emit s ts).2.2.length = ts.length := by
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
    advance (atByte k) (octet (p := p) b) = atByte (k + 1) := by
  have phase : (advance (atByte k) (octet (p := p) b)).1 = (atByte (k+1)).1 := by
    apply Vector.ext
    intro i h
    simp only [advance, atByte, octet, Vector.getElem_ofFn, one_mul, sub_self, zero_mul, add_zero]
    exact if_congr (by omega) rfl rfl
  refine Prod.ext phase ?_
  change (1 : Fp) * ((atByte k).2 + (advance (atByte k) (octet (p := p) b)).1[0]) = _
  rw [phase, one_mul]
  simp only [atByte, Vector.getElem_ofFn]
  split
  · rw [show (k+1) / 8 = k/8 + 1 by omega, Nat.cast_add, Nat.cast_one]
  · rw [show (k+1) / 8 = k/8 by omega, add_zero]

theorem candidates_length (emit : Frame Fp → A) (ts : List (Slot Fp)) :
    (candidates emit ts).length = ts.length := scan_length _ _ _

/-- Semantic contents of word `j`, with a supplied one-based reverse index. -/
def word (ptr : Nat) (bs : List (BitVec 8)) (j : Nat) : Frame Fp :=
  ⟨ptr, if j = 0 then 1 else 0, j, bs.length,
    Vector.ofFn (fun i => ((bs[j*8 + i.val]?.getD 0).toNat : Fp)),
    if j = bs.length / 8 then 1 else 0⟩

theorem frame_eq (bs : List (BitVec 8)) (xs : List (List (BitVec 8))) (pad j : Nat) (inside : j*8 ≤ bs.length) :
    frame (xs.length : Fp) (if j = 0 then 1 else 0) j ((bs.length - j*8 : Nat) : Fp)
      ((bs.drop (j*8)).map octet ++ tape xs pad) = word (xs.length+1) bs j := by
  have len : (j : Fp) * 8 + ((bs.length - j*8 : Nat) : Fp) = (bs.length : Fp) := by
    rw [Nat.cast_sub inside, Nat.cast_mul, Nat.cast_ofNat]
    rw [add_comm, sub_add_cancel]
  have last : 1 - liveThrough ((bs.drop (j*8)).map octet ++ tape (p := p) xs pad) 8 =
      if j = bs.length / 8 then 1 else 0 := by
    rw [liveThrough_bytes, List.length_drop]
    split_ifs <;> first | omega | simp
  simp only [frame, word, len, last, window_bytes, List.getElem?_drop, Nat.cast_add, Nat.cast_one]

end Clean.Air.Flat.ChunkRows
