module

public import SP1Clean.Semantics.Memory.MemoryIntervals
public import SP1Clean.Semantics.Memory.MemoryWord

/-! # Canonical intervals of aligned 64-bit RAM words

Addresses in the partition are word indices. The value of each word is its eight
little-endian bytes in the source memory, including words that straddle byte changes.
-/

@[expose] public section

namespace SP1Clean.Semantics.ByteMemory

/-- Distinct aligned cells containing a nonzero byte in the first `cells` words. -/
def wordSupport (memory : ByteMemory) (cells : ℕ) : Finset ℕ :=
  (memory.supportBelow (cells * 8)).image (· / 8)

private theorem word_zero (memory : ByteMemory) (cells cell : ℕ) (inside : cell < cells)
    (absent : cell ∉ memory.wordSupport cells) : memory.readWord (cell * 8) = 0 := by
  have zero (i : Fin 8) : memory.read (cell * 8 + i.val) = 0 := by
    by_contra live
    apply absent
    apply Finset.mem_image.mpr
    refine ⟨cell * 8 + i.val, (mem_supportBelow ..).mpr ⟨by omega, live⟩, by omega⟩
  have bytes : memory.wordBytes (cell * 8) = Vector.replicate 8 0 := by
    apply Vector.ext
    intro i bound
    simpa only [wordBytes, Vector.getElem_ofFn, Vector.getElem_replicate] using zero ⟨i,bound⟩
  rw [readWord, bytes]
  rfl

/-- Membership depends only on the value of the aligned Sail word inside the address window. -/
@[simp] theorem mem_wordSupport (memory : ByteMemory) (cells cell : ℕ) :
    cell ∈ memory.wordSupport cells ↔ cell < cells ∧ memory.readWord (cell * 8) ≠ 0 := by
  constructor
  · rintro member
    obtain ⟨n, byte, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨below,live⟩ := (mem_supportBelow ..).mp byte
    refine ⟨by omega, ?_⟩
    intro allZero
    let i : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩
    have component := memory.readWord_byte (n / 8 * 8) i
    rw [allZero, show n / 8 * 8 + i.val = n from by dsimp only [i]; omega] at component
    apply live
    rw [← component]
    apply BitVec.eq_of_toNat_eq
    simp
  · rintro ⟨inside,nonzero⟩
    by_contra absent
    exact nonzero (word_zero memory cells cell inside absent)

/-- The exact changes of aligned words select one fixed row per maximal constant run. -/
@[no_expose] def wordPartition (memory : ByteMemory) (cells : ℕ) :
    MemoryInterval.ChangePoints (fun cell => memory.readWord (cell * 8)) cells :=
  .ofSupport _ cells (memory.wordSupport cells) (word_zero memory cells)

/-- Changing the sparse write history while retaining the same bytes yields identical rows. -/
theorem wordPartition_congr {left right : ByteMemory} {cells : ℕ}
    (same : left.agreesBelow right (cells * 8) = true) : (left.wordPartition cells).rows = (right.wordPartition cells).rows := by
  apply MemoryInterval.ChangePoints.congr
  intro cell below
  apply congrArg Word.bytesValue
  apply Vector.ext
  intro i bound
  simpa only [wordBytes, Vector.getElem_ofFn] using (agreesBelow_iff ..).mp same (cell * 8 + i) (by omega)

/-- A word table needs at most two changes per distinct live aligned cell, plus its initial run. -/
theorem wordPartition_length_le (memory : ByteMemory) (cells : ℕ) :
    (memory.wordPartition cells).rows.length ≤ 2 * (memory.wordSupport cells).card + 1 := by
  rw [MemoryInterval.ChangePoints.length]
  have bound := MemoryInterval.ChangePoints.ofSupport_card (fun cell => memory.readWord (cell * 8)) cells
    (memory.wordSupport cells) (word_zero memory cells)
  change (memory.wordPartition cells).points.card ≤ _ at bound
  split <;> omega

/-- One interval lookup authenticates each byte of every aligned word in its range. -/
theorem wordPartition_byte {memory : ByteMemory} {cells : ℕ} {r : MemoryInterval (BitVec 64)}
    (member : r ∈ (memory.wordPartition cells).rows) {cell : ℕ} (inside : r.Contains cell) (i : Fin 8) :
    r.value.extractLsb' (8 * i.val) 8 = memory.read (cell * 8 + i.val) := by
  rw [← ((memory.wordPartition cells).sound member cell inside).2]
  exact memory.readWord_byte _ i

end SP1Clean.Semantics.ByteMemory
