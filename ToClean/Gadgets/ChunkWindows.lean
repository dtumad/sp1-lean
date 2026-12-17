/-
Authors: Devon Tuma
-/
module

public import ToClean.Gadgets.ChunkCuts
import all ToClean.Gadgets.ByteChunks

/-! # Eight-byte windows within a packed chunk

Clean's packed chunks need a way to read a word without crossing a private
chunk boundary. Each byte is multiplied by the data bits from the start
of the window through that byte. A marker, padding or the end of the
allocation therefore zeroes the rest of the word.
-/

@[expose] public section

open Clean

namespace Gadgets.ByteChunks

variable {R : Type} {p n : Nat}

/-- Occupancy, data bit and byte at one physical position. -/
abbrev Slot (R : Type) := R × R × R

/-- Read the three existing columns in physical order. -/
def slots (x : Input n R) : List (Slot R) :=
  List.ofFn fun i : Fin n => (x.1.1[i.val], x.2[i.val], x.1.2[i.val])

/-- The start of a chunk, including an empty one. -/
def marker [Zero R] [One R] : Slot R := (1, 0, 0)

/-- Padding beyond the end of the last chunk. -/
def vacant [Zero R] : Slot R := (0, 0, 0)

/-- A data slot, including when the byte itself is zero. -/
def octet (b : BitVec 8) : Slot (ZMod p) := (1, 1, b.toNat)

/-- The physical layout of an ordered list of chunks with trailing padding. -/
def tape (xs : List (List (BitVec 8))) (pad : Nat) : List (Slot (ZMod p)) :=
  (xs.flatMap fun bs => marker :: bs.map octet) ++ List.replicate pad vacant

theorem tape_cons (bs : List (BitVec 8)) (xs : List (List (BitVec 8))) (pad : Nat) :
    tape (p := p) (bs :: xs) pad = marker :: (bs.map octet ++ tape xs pad) := by
  simp only [tape, List.flatMap_cons, List.cons_append, List.append_assoc]

private def tokenSlot (t : Option (BitVec 8)) : Slot (ZMod p) :=
  (1, if t.isSome then 1 else 0, (t.getD 0).toNat)

private theorem tape_eq (xs : List (List (BitVec 8))) (pad : Nat) :
    tape (p := p) xs pad = (tokens xs).map tokenSlot ++ List.replicate pad vacant := by
  have tag : tokenSlot (p := p) none = marker := by simp [tokenSlot, marker]
  have data : tokenSlot (p := p) ∘ some = octet := rfl
  simp only [tape, tokens, List.map_flatMap, List.map_cons, List.map_map, tag, data]

/-- Packing agrees at every position, including every unused slot. -/
theorem slots_pack [Fact p.Prime] {xs : List (List (BitVec 8))} (room : cost xs ≤ n) :
    slots (pack (p := p) n xs) = tape xs (n - cost xs) := by
  rw [tape_eq]
  unfold pack
  rw [← length_tokens] at room ⊢
  generalize tokens xs = ts at room ⊢
  apply List.ext_getElem
  · simp [slots, Nat.add_sub_of_le room]
  · intro i _ _
    rcases Nat.lt_or_ge i ts.length with h | h
    · rw [List.getElem_append_left (by simpa using h), List.getElem_map]
      simp [slots, put, ByteBuffer.pack, h, tokenSlot]
    · rw [List.getElem_append_right (by simpa using h), List.getElem_replicate]
      simp [slots, put, ByteBuffer.pack, Nat.not_lt.mpr h, vacant]

/-- Product of the first `n` data bits, extending the tape by zeroes. -/
def liveThrough [Zero R] [One R] [Mul R] : List (Slot R) → Nat → R
  | _, 0 => 1
  | [], _ + 1 => 0
  | s :: ts, n + 1 => s.2.1 * liveThrough ts n

/-- Read eight bytes, gating each by the data bits up to and including it. -/
def window [Zero R] [One R] [Mul R] (ts : List (Slot R)) : Vector R 8 :=
  Vector.ofFn fun i => (ts[i.val]?.getD vacant).2.2 * liveThrough ts (i.val + 1)

private theorem liveThrough_tape (xs : List (List (BitVec 8))) (pad n : Nat) :
    liveThrough (tape (p := p) xs pad) (n + 1) = 0 := by
  cases xs with
  | nil =>
    change liveThrough (List.replicate pad vacant) (n + 1) = (0 : ZMod p)
    cases pad with
    | zero => rfl
    | succ pad =>
      rw [List.replicate_succ, liveThrough]
      exact zero_mul _
  | cons bs xs =>
    rw [tape_cons, liveThrough]
    exact zero_mul _

/-- A prefix survives precisely while all its positions belong to this chunk. -/
theorem liveThrough_bytes (bs : List (BitVec 8)) (xs : List (List (BitVec 8))) (pad n : Nat) :
    liveThrough (bs.map octet ++ tape (p := p) xs pad) n = if n ≤ bs.length then 1 else 0 := by
  induction bs generalizing n with
  | nil =>
    cases n with
    | zero => simp [liveThrough]
    | succ n => simpa using liveThrough_tape (p := p) xs pad n
  | cons b bs ih =>
    cases n with
    | zero => simp [liveThrough]
    | succ n => simp [liveThrough, octet, ih]

/-- Starting at any suffix of a chunk returns its next eight bytes with zero
extension, independently of every subsequent chunk. -/
theorem window_bytes (bs : List (BitVec 8)) (xs : List (List (BitVec 8))) (pad : Nat) :
    window (bs.map octet ++ tape (p := p) xs pad) =
      Vector.ofFn (fun i : Fin 8 => ((bs[i.val]?.getD 0).toNat : ZMod p)) := by
  apply Vector.ext
  intro i _
  simp only [window, Vector.getElem_ofFn, liveThrough_bytes]
  rcases Nat.lt_or_ge i bs.length with h | h
  · rw [ite_eq_left (show i + 1 ≤ bs.length from h), List.getElem?_append_left (by simpa using h)]
    simp [h, octet]
  · rw [ite_eq_right (show ¬i + 1 ≤ bs.length by omega), List.getElem?_eq_none h]
    simp

end Gadgets.ByteChunks
