/-
Authors: Devon Tuma
-/
module

public import SP1Clean.FormalModel.Contracts.HintQueueSnapshot
public import SP1Clean.Math.SP1Field
public import ToClean.Gadgets.ByteChunks
public import Mathlib.Data.List.Nodup

/-! # Outgoing hint words in tape order

Each buffer contributes its full word range, including a final padded word
even when the buffer is empty or aligned. The position of a payload in the
concatenation determines both ordinals of the native snapshot row.
-/

@[expose] public section

namespace SP1Clean.Export.BootSnapshotOrder

open Semantics Semantics.HintQueue Soundness.Target HostHintSnapshot Gadgets

/-- The field of the outgoing hint table. -/
abbrev Fp := ZMod SP1Prime

/-- Data of an active snapshot word independent of its global position. -/
structure Payload (F : Type) where
  /-- Start of the current buffer. -/
  first : F
  /-- Terminal padded word of the current buffer. -/
  last : F
  /-- Zero-based position within the buffer. -/
  index : fields 3 F
  /-- Number of bytes before padding. -/
  length : Word F
  /-- Eight bytes in little-endian order, with zero padding. -/
  value : Word F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas Payload

/-- Retain exactly the fields supplied by the byte tape. -/
def project {F : Type} (s : Shape F) : Payload F :=
  ⟨s.first, s.last, s.index, s.length, s.value⟩

/-- Restore the two consecutive cursor ordinals of a live row. -/
def atOrdinal (i : Nat) (r : Payload Fp) : Shape Fp :=
  ⟨1, r.first, r.last, Address.ofNat i, Address.ofNat (i+1), r.index, r.length, r.value⟩

theorem project_atOrdinal (i : Nat) (r : Payload Fp) : project (atOrdinal i r) = r := rfl

/-- Use the native marker and word encodings at every local index. -/
def encode (bs : Bytes) (j : Nat) : Payload Fp :=
  project (shape 0 j bs.length (wordValue bs j))

theorem atOrdinal_encode (bs : Bytes) (i j : Nat) :
    atOrdinal i (encode bs j) = shape i j bs.length (wordValue bs j) := rfl

/-- The last index is `bs.length / 8`, inclusive. -/
def buffer (bs : Bytes) : List (Payload Fp) :=
  (List.range (wordCount bs)).map (encode bs)

/-- Walk buffers in outgoing queue order, retaining repeated payloads. -/
def rows (xs : List Bytes) : List (Payload Fp) := xs.flatMap buffer

theorem rows_cons (bs : Bytes) (xs : List Bytes) : rows (bs :: xs) = buffer bs ++ rows xs := rfl

theorem length_buffer (bs : Bytes) : (buffer bs).length = wordCount bs := by
  rw [buffer, List.length_map, List.length_range]

private theorem buffer_eq (start : Nat) (bs : Bytes) :
    bufferShapes (p := SP1Prime) start bs = (buffer bs).mapIdx fun i => atOrdinal (start + i) := by
  apply List.ext_getElem
  · simp [bufferShapes, length_buffer, wordCount]
  · intro i _ _
    simp only [bufferShapes, buffer, List.getElem_mapIdx, List.getElem_map, List.getElem_range,
      List.size_toArray, arrayWord_toArray, atOrdinal_encode]

private theorem shapes_eq (xs : List Bytes) (start : Nat) :
    shapesFrom (p := SP1Prime) start xs = (rows xs).mapIdx fun i => atOrdinal (start + i) := by
  induction xs generalizing start with
  | nil => rfl
  | cons bs xs ih =>
    rw [shapesFrom, rows_cons, List.mapIdx_append, buffer_eq, ih, length_buffer]
    refine congrArg (List.append _) (List.mapIdx_eq_mapIdx_iff.mpr ?_)
    intro i _
    rw [show start + wordCount bs + i = start + (i + wordCount bs) by omega]

theorem length_rows (xs : List Bytes) : (rows xs).length = wordRows xs := by
  simpa only [shapes_eq, List.length_mapIdx] using shapesFrom_length (p := SP1Prime) 0 xs

theorem wordRows_le_cost (xs : List Bytes) : wordRows xs ≤ ByteChunks.cost xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons bs xs ih =>
    simp only [wordRows, ByteChunks.cost, List.length_cons, List.map_cons, List.sum_cons, wordCount] at *
    omega

theorem fits_of_cost (xs : List Bytes) (fit : ByteChunks.cost xs < SP1Prime) : fits xs = true :=
  decide_eq_true (((wordRows_le_cost xs).trans_lt fit).trans (by decide : SP1Prime < 2^48))

/-- A bounded tape always produces the entire native schedule. -/
theorem schedule_eq (xs : List Bytes) (fit : ByteChunks.cost xs < SP1Prime) :
    schedule (p := SP1Prime) xs = (rows xs).mapIdx atOrdinal := by
  rw [schedule, ite_eq_left (fits_of_cost xs fit), shapes_eq]
  simp only [Nat.zero_add]

theorem project_schedule (xs : List Bytes) (fit : ByteChunks.cost xs < SP1Prime) :
    (schedule (p := SP1Prime) xs).map project = rows xs := by
  rw [schedule_eq xs fit]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_mapIdx]
  · intro i _ _
    simp only [List.getElem_map, List.getElem_mapIdx, project_atOrdinal]

/-- The native array lookup supplies the zero shape only beyond the live words. -/
theorem schedule_getD (xs : List Bytes) (fit : ByteChunks.cost xs < SP1Prime) (i : Nat) :
    ((schedule (p := SP1Prime) xs).toArray[i]?).getD Shape.padding =
      ((rows xs)[i]?.map (atOrdinal i)).getD Shape.padding := by
  rw [List.getElem?_toArray, schedule_eq xs fit, List.getElem?_mapIdx]

/-- Repeated buffers still generate distinct physical rows. -/
theorem nodup_schedule (xs : List Bytes) (fit : ByteChunks.cost xs < SP1Prime) :
    (schedule (p := SP1Prime) xs).Nodup := by
  rw [schedule_eq xs fit, List.nodup_iff_injective_getElem]
  have small (i : Fin ((rows xs).mapIdx atOrdinal).length) : i.val < 2^48 := by
    have h : i.val < wordRows xs := i.isLt.trans_eq ((List.length_mapIdx ..).trans (length_rows xs))
    exact (h.trans_le (wordRows_le_cost xs)).trans (fit.trans (by decide))
  intro i j same
  apply Fin.ext
  simpa only [List.getElem_mapIdx, atOrdinal, Address.toNat_ofNat _ (small i),
    Address.toNat_ofNat _ (small j)] using congrArg (fun s : Shape Fp => Address.toNat s.ordinal) same

/-- Both local coordinates have canonical limbs and fit in single field cells. -/
def Small (r : Payload Fp) : Prop :=
  (Address.Bounded r.index ∧ Address.toNat r.index < SP1Prime) ∧
  (Word.isU64 r.length ∧ Word.toNat r.length < SP1Prime)

theorem small_rows (xs : List Bytes) (fit : ByteChunks.cost xs < SP1Prime) :
    ∀ r ∈ rows xs, Small r := by
  intro r member
  obtain ⟨bs, mem, attached⟩ := List.mem_flatMap.mp member
  obtain ⟨j, pos, rfl⟩ := List.mem_map.mp attached
  have len : bs.length ≤ (xs.map List.length).sum := List.le_sum_of_mem (List.mem_map_of_mem mem)
  have inside : j < wordCount bs := List.mem_range.mp pos
  unfold ByteChunks.cost at fit
  unfold wordCount at inside
  have size : bs.length < SP1Prime := by omega
  have index : j < SP1Prime := by omega
  simp only [Small, encode, project, shape]
  refine ⟨⟨Address.bounded_ofNat _, ?_⟩, isU64_bitVecToWord _, ?_⟩
  · rwa [Address.toNat_ofNat _ (index.trans (by decide))]
  · rwa [← Word.toBitVec64_toNat (isU64_bitVecToWord _), toBitVec64_bitVecToWord,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (size.trans (by decide : SP1Prime < 2^64))]

end SP1Clean.Export.BootSnapshotOrder
