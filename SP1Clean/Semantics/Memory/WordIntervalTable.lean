module

public import SP1Clean.Semantics.Memory.MemoryTable
public import SP1Clean.Semantics.Memory.WordIntervals

/-! # Fixed lookup rows for contiguous aligned RAM reads

Each lookup carries both byte endpoints of a maximal run and its complete little-endian
word. An active span can use one row precisely when every aligned word in it has that value.
-/

@[expose] public section

open Clean

namespace SP1Clean.Semantics

open SP1Clean.Semantics

/-- The field payload of a constant-word RAM interval, with full-width byte endpoints. -/
structure WordIntervalRow (F : Type) where
  /-- Inclusive byte address of the first aligned word. -/
  lower : Word F
  /-- Exclusive byte address after the last word. -/
  upper : Word F
  /-- All four 16-bit limbs of the common word. -/
  value : Word F
deriving ProvableStruct, DecidableEq

provable_struct_eval_lemmas WordIntervalRow

variable {p : ℕ} [Fact p.Prime]

/-- Encode cell indices as aligned byte addresses and retain the four value limbs. -/
def MemoryInterval.encodeWords (r : MemoryInterval (BitVec 64)) : WordIntervalRow (ZMod p) where
  lower := Word.ofBitVec64 (BitVec.ofNat 64 (r.lower * 8))
  upper := Word.ofBitVec64 (BitVec.ofNat 64 (r.upper * 8))
  value := Word.ofBitVec64 r.value

/-- The preprocessed RAM rows for a named source or target memory. -/
@[irreducible] def ByteMemory.wordTable (memory : ByteMemory) (cells : ℕ) (name : String) :
    StaticTable (ZMod p) WordIntervalRow :=
  StaticTable.ofRows name ((memory.wordPartition cells).rows.map MemoryInterval.encodeWords)

omit [Fact p.Prime] in
/-- Before padding, the fixed table contains exactly one entry per aligned-word run. -/
theorem ByteMemory.wordTable_length (memory : ByteMemory) (cells : ℕ) (name : String) :
    (memory.wordTable (p := p) cells name).length = (memory.wordPartition cells).rows.length := by
  simp only [wordTable, StaticTable.ofRows, List.length_map]

omit [Fact p.Prime] in
/-- Exactly the computed interval rows can supply a membership request. -/
theorem ByteMemory.wordTable_spec (memory : ByteMemory) (cells : ℕ) (name : String) (row : WordIntervalRow (ZMod p)) :
    (memory.wordTable cells name).Spec row ↔ ∃ r ∈ (memory.wordPartition cells).rows, r.encodeWords = row :=
  by simpa only [wordTable, StaticTable.ofRows] using (List.mem_map (f := MemoryInterval.encodeWords) :
      row ∈ (memory.wordPartition cells).rows.map MemoryInterval.encodeWords ↔ _)

variable [Fact (2 ^ 17 < p)]

/-- The fixed encoding supplies canonical limbs for both endpoints and the retained word. -/
theorem ByteMemory.wordTable_bounds (memory : ByteMemory) (cells : ℕ) (name : String)
    {row : WordIntervalRow (ZMod p)} (member : (memory.wordTable cells name).Spec row) :
    Word.isU64 row.lower ∧ Word.isU64 row.upper ∧ Word.isU64 row.value := by
  obtain ⟨original,_,rfl⟩ := (memory.wordTable_spec cells name row).mp member
  exact ⟨Word.isU64_ofBitVec64 _, Word.isU64_ofBitVec64 _, Word.isU64_ofBitVec64 _⟩

private theorem endpoints {memory : ByteMemory} {cells : ℕ} (bounded : cells * 8 < 2 ^ 64)
    {r : MemoryInterval (BitVec 64)} (member : r ∈ (memory.wordPartition cells).rows) :
    Word.toNat (r.encodeWords (p := p)).lower = r.lower * 8 ∧
      Word.toNat (r.encodeWords (p := p)).upper = r.upper * 8 := by
  have ⟨lo,hi,_⟩ := (memory.wordPartition cells).bounds member
  exact ⟨endpoint_toNat _ (by omega), endpoint_toNat _ (by omega)⟩

/-- Every aligned word in a supplied row is the original word in the committed sparse memory. -/
theorem ByteMemory.wordTable_read (memory : ByteMemory) (cells : ℕ) (name : String) (bounded : cells * 8 < 2 ^ 64)
    (row : WordIntervalRow (ZMod p)) (member : (memory.wordTable cells name).Spec row)
    (address : ℕ) (aligned : address % 8 = 0)
    (inside : Word.toNat row.lower ≤ address ∧ address < Word.toNat row.upper) :
    address + 8 ≤ cells * 8 ∧ Word.isU64 row.value ∧ Word.toBitVec64 row.value = memory.readWord address := by
  obtain ⟨r,mem,rfl⟩ := (memory.wordTable_spec cells name row).mp member
  obtain ⟨lo,hi⟩ := endpoints (p := p) bounded mem
  rw [lo,hi] at inside
  have value := (memory.wordPartition cells).sound mem (address / 8) ⟨by omega,by omega⟩
  have exactAddress : address / 8 * 8 = address := by omega
  exact ⟨by omega, Word.isU64_ofBitVec64 _, (Word.toBitVec64_ofBitVec64 r.value).trans (by simpa only [exactAddress] using value.2.symm)⟩

/-- The semantics of a single fixed lookup for any nonempty run of aligned words. -/
theorem ByteMemory.wordTable_span_iff (memory : ByteMemory) (cells : ℕ) (name : String) (bounded : cells * 8 < 2 ^ 64)
    {first stop : ℕ} (nonempty : first < stop) (inside : stop ≤ cells) (value : BitVec 64) :
    (∃ row : WordIntervalRow (ZMod p), (memory.wordTable cells name).Spec row ∧
      Word.toNat row.lower ≤ first * 8 ∧ stop * 8 ≤ Word.toNat row.upper ∧ Word.toBitVec64 row.value = value) ↔
      ∀ i, first ≤ i → i < stop → memory.readWord (i * 8) = value := by
  rw [← (memory.wordPartition cells).covers_span_iff nonempty inside value]
  constructor
  · rintro ⟨row,member,lo,hi,equal⟩
    obtain ⟨r,mem,rfl⟩ := (memory.wordTable_spec cells name row).mp member
    obtain ⟨lower,upper⟩ := endpoints (p := p) bounded mem
    rw [lower] at lo
    rw [upper] at hi
    exact ⟨r,mem,by omega,by omega,(Word.toBitVec64_ofBitVec64 r.value).symm.trans equal⟩
  · rintro ⟨r,mem,lo,hi,rfl⟩
    obtain ⟨lower,upper⟩ := endpoints (p := p) bounded mem
    exact ⟨r.encodeWords, (memory.wordTable_spec ..).mpr ⟨r,mem,rfl⟩, by omega, by omega, Word.toBitVec64_ofBitVec64 _⟩

end SP1Clean.Semantics
