/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Semantics.Memory.MemoryPatch
public import SP1Clean.Semantics.Memory.MemoryIntervals

/-! # Checking maximal constant-byte intervals after sparse word edits

A replaced aligned word can introduce a change at any of its eight bytes or at the first
byte after it. All other changes must already be present in the public source image.
-/

@[expose] public section

namespace SP1Clean.Semantics.MemorySnapshot

/-- The nine possible boundaries of an eight-byte write, including its exclusive end. -/
def wordEdges (e : MemLoc × BitVec 64) : List Nat :=
  match e.1 with
  | .reg _ => []
  | .ram cell => (List.range 9).map (cell.toNat * 8 + ·)

private theorem mem_wordEdges (c : RamCell) (v : BitVec 64) (a : Nat) :
    a ∈ wordEdges (.ram c, v) ↔ c.toNat * 8 ≤ a ∧ a ≤ c.toNat * 8 + 8 := by
  simp only [wordEdges, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨lo, hi⟩
    exact ⟨a - c.toNat * 8, by omega, by omega⟩

/-- Candidate addresses for testing genuine adjacent-byte changes. Duplicates from overlapping
writes are harmless. The initial list is determined by the public image and address window. -/
def patchEdges (s : MemorySnapshot) (limit : Nat) (es : List (MemLoc × BitVec 64)) : List Nat :=
  (s.memory.changePoints limit).sort ++ es.flatMap wordEdges

/-- A private word slot adds at most nine comparisons to an interval-membership query. -/
theorem patchEdges_length (s : MemorySnapshot) (limit : Nat) (es : List (MemLoc × BitVec 64)) :
    (patchEdges s limit es).length ≤ (s.memory.changePoints limit).card + 9 * es.length := by
  simp only [patchEdges, List.length_append, Finset.length_sort, Nat.add_le_add_iff_left]
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have room : (wordEdges e).length ≤ 9 := by rcases e with ⟨(_ | _), v⟩ <;> simp [wordEdges]
    omega

/-- Every change of the reconstructed image is among the candidate addresses, including
the first byte beyond a write. This holds for overlapping writes and erased words. -/
theorem patch_change_mem (s : MemorySnapshot) (limit : Nat) (es : List (MemLoc × BitVec 64)) (a : Nat)
    (changed : a ∈ (s.applyPatch es).memory.changePoints limit) : a ∈ patchEdges s limit es := by
  suffices a ∈ s.memory.changePoints limit ∨ a ∈ es.flatMap wordEdges by simpa [patchEdges] using this
  induction es with
  | nil => exact Or.inl changed
  | cons e es ih =>
    rcases e with ⟨(_ | cell), word⟩
    · simpa [wordEdges] using ih changed
    · by_cases near : cell.toNat * 8 ≤ a ∧ a ≤ cell.toNat * 8 + 8
      · exact Or.inr (List.mem_append_left _ ((mem_wordEdges ..).mpr near))
      · obtain ⟨pos, bound, diff⟩ := (ByteMemory.mem_changePoints ..).mp changed
        let m := (s.applyPatch es).memory
        let base := cell.toNat * 8
        let bytes := (Word.toBytes word).toList
        have before : a - 1 < base ∨ base + bytes.length ≤ a - 1 := by
          dsimp [base, bytes]; simp only [Vector.length_toList]; omega
        have after : a < base ∨ base + bytes.length ≤ a := by
          dsimp [base, bytes]; simp only [Vector.length_toList]; omega
        change (m.writeBytes base bytes).read (a - 1) ≠ (m.writeBytes base bytes).read a at diff
        rw [m.read_writeBytes_of_outside _ _ _ before, m.read_writeBytes_of_outside _ _ _ after] at diff
        exact (ih ((ByteMemory.mem_changePoints ..).mpr ⟨pos, bound, diff⟩)).imp_right (List.mem_append_right _)

/-- Check the queried endpoints and value, then test each candidate for an interior change.
The verifier can enumerate these candidates over fixed public word slots. -/
def checkInterval (s : MemorySnapshot) (limit : Nat) (es : List (MemLoc × BitVec 64)) (r : MemoryInterval) : Bool :=
  let m := (s.applyPatch es).memory
  let cut := fun a => decide (0 < a ∧ a < limit ∧ m.read (a - 1) ≠ m.read a)
  decide (r.lower < r.upper ∧ r.upper ≤ limit) && (r.value == m.read r.lower) &&
    (r.lower == 0 || cut r.lower) && (r.upper == limit || cut r.upper) &&
    (patchEdges s limit es).all (fun a => !(decide (r.lower < a ∧ a < r.upper) && cut a))

/-- Exact membership in the native RAM provider's unpadded row inventory. -/
theorem checkInterval_iff (s : MemorySnapshot) (limit : Nat) (es : List (MemLoc × BitVec 64)) (r : MemoryInterval) :
    s.checkInterval limit es r = true ↔ r ∈ (s.applyPatch es).memory.intervals limit := by
  let m := (s.applyPatch es).memory
  rw [ByteMemory.mem_intervals_iff]
  simp only [checkInterval, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
    List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_false_iff_not,
    ← ByteMemory.mem_changePoints]
  change _ ↔ _ ∧ _ ∧ _ ∧ (_ ∨ _ ∈ m.changePoints limit) ∧ (_ ∨ _ ∈ m.changePoints limit) ∧ _
  constructor
  · rintro ⟨⟨⟨⟨⟨lo, hi⟩, value⟩, start⟩, stop⟩, inner⟩
    exact ⟨lo, hi, value, start, stop, fun a ha between => inner a (patch_change_mem s limit es a ha) between ha⟩
  · rintro ⟨lo, hi, value, start, stop, inner⟩
    exact ⟨⟨⟨⟨⟨lo, hi⟩, value⟩, start⟩, stop⟩, fun a _ between ha => inner a ha between⟩

end SP1Clean.Semantics.MemorySnapshot
