/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Soundness.RowEffectDefs

/-! # The byte effect of a committed store

The address interval in a row describes a list of distinct byte updates. The readback
theorems apply at every width. The Sail bridges only have to identify the low bits
of the source register used by their instruction.
-/

public section

namespace SP1Clean.Trace.MemWrite

variable {p : ℕ} [Fact (2 ^ 17 < p)] (mw : MemWrite (ZMod p))

attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- Install the contiguous bytes of this store in Sail memory. -/
def writeTo (mem : Std.ExtHashMap ℕ (BitVec 8)) : Std.ExtHashMap ℕ (BitVec 8) :=
  mem.insertMany ((List.range' mw.addrNat mw.width).map fun a => (a, mw.byteAt a))

/-- Each covered address receives exactly the committed byte. -/
theorem read_writeTo (mem : Std.ExtHashMap ℕ (BitVec 8)) (a : ℕ) (inside : mw.covers a) :
    (mw.writeTo mem).get? a = some (mw.byteAt a) := by
  rw [Std.ExtHashMap.get?_eq_getElem?, writeTo]
  apply Std.ExtHashMap.getElem?_insertMany_list_of_mem (k := a) (by simp)
  · rw [List.pairwise_map]
    exact (List.nodup_range' _).imp (fun ne => beq_eq_false_iff_ne.mpr ne)
  · exact List.mem_map.mpr ⟨a, List.mem_range'_1.mpr inside, rfl⟩

/-- All other reads, including missing keys, are unchanged. -/
theorem read_writeTo_outside (mem : Std.ExtHashMap ℕ (BitVec 8)) (a : ℕ) (outside : ¬ mw.covers a) :
    (mw.writeTo mem).get? a = mem.get? a := by
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?, writeTo]
  apply Std.ExtHashMap.getElem?_insertMany_list_of_contains_eq_false
  apply Bool.eq_false_of_not_eq_true
  intro member
  rw [List.map_map] at member
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp member)
  change i = a at eq
  subst i
  exact outside (List.mem_range'_1.mp hi)

/-- A Sail store may truncate the register first, provided every written byte survives. -/
private theorem writeTo_eq (mem : Std.ExtHashMap ℕ (BitVec 8)) {base n bits : ℕ} {v : BitVec 64}
    (address : mw.addrNat = base) (size : mw.width = n) (fits : 8 * n ≤ bits)
    (value : Word.toBitVec64 mw.value = v) :
    mw.writeTo mem = (List.range n).foldl
        (fun m i => m.insert (base + i) ((v.extractLsb' 0 bits).extractLsb' (8 * i) 8)) mem := by
  rw [← List.foldl_map (f := fun i => (base + i, (v.extractLsb' 0 bits).extractLsb' (8 * i) 8))
    (g := fun (m : Std.ExtHashMap ℕ (BitVec 8)) (e : ℕ × BitVec 8) => m.insert e.1 e.2),
    ← Std.ExtHashMap.insertMany_list_eq_foldl]
  rw [writeTo, List.range'_eq_map_range, List.map_map, size]
  apply congrArg (fun entries : List (ℕ × BitVec 8) => mem.insertMany entries)
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  simp only [Function.comp_apply, byteAt, address, Nat.add_sub_cancel_left, ← value,
    BitVec.extractLsb'_extractLsb'_of_le (show 8 * i + 8 ≤ bits by omega)]

/-- The 1-byte memory update in Sail's `SB` rule. -/
theorem writeTo_byte (mem : Std.ExtHashMap ℕ (BitVec 8)) {a : ℕ} {v : BitVec 64}
    (addr : mw.addrNat = a) (width : mw.width = 1) (value : Word.toBitVec64 mw.value = v) :
    mw.writeTo mem =
      mem.insert a (Sail.BitVec.extractLsb v 7 0) := by
  rw [mw.writeTo_eq mem addr width (bits := 64) (by decide) value, BitVec.extractLsb'_eq_self]
  rfl

/-- The 2-byte memory update in Sail's `SH` rule. -/
theorem writeTo_half (mem : Std.ExtHashMap ℕ (BitVec 8)) {a : ℕ} {v : BitVec 64}
    (addr : mw.addrNat = a) (width : mw.width = 2) (value : Word.toBitVec64 mw.value = v) :
    mw.writeTo mem =
      (mem.insert a (BitVec.ofNat 8 (Sail.BitVec.extractLsb v 15 0).toNat)).insert
      (a + 1) (BitVec.ofNat 8 ((Sail.BitVec.extractLsb v 15 0).toNat >>> 8)) := by
  rw [mw.writeTo_eq mem addr width (bits := 16) (by decide) value]
  rfl

/-- The 4-byte memory update in Sail's `SW` rule. -/
theorem writeTo_word (mem : Std.ExtHashMap ℕ (BitVec 8)) {a : ℕ} {v : BitVec 64}
    (addr : mw.addrNat = a) (width : mw.width = 4) (value : Word.toBitVec64 mw.value = v) :
    mw.writeTo mem =
      (((mem.insert a (BitVec.ofNat 8 (Sail.BitVec.extractLsb v 31 0).toNat)).insert
      (a + 1) (BitVec.ofNat 8 ((Sail.BitVec.extractLsb v 31 0).toNat >>> 8))).insert
      (a + 2) (BitVec.ofNat 8 ((Sail.BitVec.extractLsb v 31 0).toNat >>> 16))).insert
      (a + 3) (BitVec.ofNat 8 ((Sail.BitVec.extractLsb v 31 0).toNat >>> 24)) := by
  rw [mw.writeTo_eq mem addr width (bits := 32) (by decide) value]
  rfl

/-- The 8-byte memory update in Sail's `SD` rule. -/
theorem writeTo_double (mem : Std.ExtHashMap ℕ (BitVec 8)) {a : ℕ} {v : BitVec 64}
    (addr : mw.addrNat = a) (width : mw.width = 8) (value : Word.toBitVec64 mw.value = v) :
    mw.writeTo mem =
      (((((((mem.insert a (BitVec.ofNat 8 v.toNat)).insert
      (a + 1) (BitVec.ofNat 8 (v.toNat >>> 8))).insert
      (a + 2) (BitVec.ofNat 8 (v.toNat >>> 16))).insert
      (a + 3) (BitVec.ofNat 8 (v.toNat >>> 24))).insert
      (a + 4) (BitVec.ofNat 8 (v.toNat >>> 32))).insert
      (a + 5) (BitVec.ofNat 8 (v.toNat >>> 40))).insert
      (a + 6) (BitVec.ofNat 8 (v.toNat >>> 48))).insert
      (a + 7) (BitVec.ofNat 8 (v.toNat >>> 56)) := by
  rw [mw.writeTo_eq mem addr width (bits := 64) (by decide) value, BitVec.extractLsb'_eq_self]
  rfl

end SP1Clean.Trace.MemWrite
