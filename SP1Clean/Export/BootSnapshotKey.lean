module

public import SP1Clean.Export.BootSnapshotOrder
public import SP1Clean.Export.BootWordCheck
import SP1Clean.Math.WordEquality
import Mathlib.Tactic.IntervalCases

/-! # Compact outgoing hint words

The tape supplies the first and last markers, the local word index, the
unpadded byte length and the four value limbs. The two coordinates each
fit in one field cell when checked against the same bound as incoming words.
-/

public section

namespace SP1Clean.Export.BootSnapshotKey
open Semantics Semantics.HintQueue BootSnapshotOrder

/-- The low address limbs of the byte length. -/
@[expose] def threeLow {F : Type} (w : Word F) : fields 3 F := #v[w[0], w[1], w[2]]

/-- Reduce all four limbs with the native little-endian word expression. -/
@[expose] def lengthScalar (w : Word SP1Field) : SP1Field :=
  w[0] + (w[1] + (w[2] + w[3] * 65536) * 65536) * 65536

/-- Eight cells carry the two markers, both coordinates and every value limb. -/
@[expose] def compact (r : Payload SP1Field) : fields 8 SP1Field :=
  #v[r.first, r.last, BootWordKey.scalar r.index, lengthScalar r.length,
    r.value[0], r.value[1], r.value[2], r.value[3]]

private theorem limbs (w : Word SP1Field) : #v[w[0], w[1], w[2], w[3]] = w := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> rfl

private theorem extend (w : Word SP1Field) (high : w[3] = 0) : Address.asWord (threeLow w) = w := by
  change #v[w[0], w[1], w[2], (0 : SP1Field)] = w
  rw [← high]
  exact limbs w

/-- The address adders check both reduced coordinates. The remaining high
limb must vanish for the full length word to denote that same value. -/
theorem small_iff (r : Payload SP1Field) :
    BootSnapshotOrder.Small r ↔ BootWordCheck.coordinate r.index ∧
      BootWordCheck.coordinate (threeLow r.length) ∧ r.length[3] = 0 := by
  rw [BootSnapshotOrder.Small, BootWordCheck.coordinate_iff, BootWordCheck.coordinate_iff]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨bounded, small⟩
    have high : r.length[3] = 0 := by
      apply ZMod.val_injective SP1Prime
      rw [ZMod.val_zero]
      have bound := small.trans (by decide : SP1Prime < 2^48)
      unfold Word.toNat at bound
      omega
    rw [← extend _ high] at bounded small
    rw [Address.toNat_asWord] at small
    exact ⟨⟨Address.bounded_of_isU64_asWord bounded, small⟩, high⟩
  · rintro ⟨⟨bounded, small⟩, high⟩
    rw [← extend _ high, Address.toNat_asWord]
    exact ⟨Address.isU64_asWord bounded, small⟩

-- Recovery is used only in the injectivity proof.
private def restore (v : fields 8 SP1Field) : Payload SP1Field :=
  ⟨v[0], v[1], Address.ofNat v[2].val, Word.ofBitVec64 (BitVec.ofNat 64 v[3].val),
    #v[v[4], v[5], v[6], v[7]]⟩

private theorem restore_compact {r : Payload SP1Field} (h : BootSnapshotOrder.Small r) :
    restore (compact r) = r := by
  have index : Address.ofNat (p := SP1Prime) (BootWordKey.scalar r.index).val = r.index := by
    rw [BootWordKey.scalar_eq, ZMod.val_natCast_of_lt h.1.2, Address.ofNat_toNat h.1.1]
  have length : Word.ofBitVec64 (BitVec.ofNat 64 (lengthScalar r.length).val) = r.length := by
    have bound : (Word.toBitVec64 r.length).toNat < SP1Prime := by
      rw [Word.toBitVec64_toNat h.2.1]
      exact h.2.2
    apply Word.eq_of_toBitVec64_eq (Word.isU64_ofBitVec64 _) h.2.1
    rw [lengthScalar, Word.reduce_eq_toBitVec64 _ h.2.1, ZMod.val_natCast_of_lt bound,
      Word.toBitVec64_ofBitVec64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change Payload.mk r.first r.last (Address.ofNat (BootWordKey.scalar r.index).val)
    (Word.ofBitVec64 (BitVec.ofNat 64 (lengthScalar r.length).val))
    #v[r.value[0], r.value[1], r.value[2], r.value[3]] = r
  rw [index, length, limbs]

/-- Compact equality preserves the complete outgoing payload on checked coordinates. -/
theorem compact_inj {x y : Payload SP1Field} (hx : BootSnapshotOrder.Small x)
    (hy : BootSnapshotOrder.Small y) (eq : compact x = compact y) : x = y := by
  simpa only [restore_compact hx, restore_compact hy] using congrArg restore eq

/-- The native first and last markers include the mandatory terminal padding word. -/
theorem compact_encode (bs : Bytes) (j : Nat) (hj : j < 2^48) (hlen : bs.length < 2^64) :
    compact (BootSnapshotOrder.encode bs j) =
      let w := Word.ofBitVec64 (p := SP1Prime) (wordValue bs j)
      #v[if j = 0 then (1 : SP1Field) else 0, if j = bs.length / 8 then 1 else 0,
        (j : SP1Field), (bs.length : SP1Field), w[0], w[1], w[2], w[3]] := by
  have index : BootWordKey.scalar (Address.ofNat j) = (j : SP1Field) := by
    rw [BootWordKey.scalar_eq, Address.toNat_ofNat _ hj]
  have length : lengthScalar (Word.ofBitVec64 (BitVec.ofNat 64 bs.length)) = (bs.length : SP1Field) := by
    rw [lengthScalar, Word.reduce_eq_toBitVec64 _ (Word.isU64_ofBitVec64 _),
      Word.toBitVec64_ofBitVec64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  let w := Word.ofBitVec64 (p := SP1Prime) (wordValue bs j)
  exact congrArg₂ (fun u v : SP1Field =>
    #v[if j = 0 then (1 : SP1Field) else 0, if j = bs.length / 8 then 1 else 0,
      u, v, w[0], w[1], w[2], w[3]]) index length

end SP1Clean.Export.BootSnapshotKey
