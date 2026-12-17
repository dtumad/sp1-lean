module

public import ToClean.Air.ChunkRows

/-! # Exact sequence of selected chunk words

A marker starts one word, then every eighth data slot starts another.
The semantic sequence includes the extra word precisely when the byte
length is a multiple of eight. The proof works in tape order for any
payload projection, without comparing or decoding field elements.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.ChunkRows
open Gadgets.ByteChunks PackedRows

variable {A : Type} {p : Nat} [Fact p.Prime]
local notation "Fp" => ZMod p
private abbrev Buffer := List (BitVec 8)

variable (emit : Frame (ZMod p) → A)

/-- Enumerate every word in buffer order, stopping after the last partial or empty word. -/
def sequence : List (List (BitVec 8)) → List A
  | [] => []
  | bs :: xs =>
    ((List.range (bs.length / 8 + 1)).map fun j => emit (word (xs.length + 1) bs j)) ++ sequence xs

private def Reports (s : Cursor Fp) (ts : List (Slot Fp)) (n len : Fp) (ms : List A) :=
  let q := scan emit s ts
  q.1 = n ∧ q.2.1 = len ∧ Binary q.2.2 ∧ selected q.2.2 = ms

private theorem hit {s a : Cursor Fp} {t : Slot Fp} {ts : List (Slot Fp)} {n len : Fp}
    {ms : List A} (next : advance s t = a) (on : a.1[0] = 1)
    (rest : Reports emit a ts n len ms) :
    Reports emit s (t :: ts) (n + (t.1 - t.2.1)) (t.2.1 * (len + 1))
      (emit (frame n (t.1 - t.2.1) a.2 len ts) :: ms) := by
  obtain ⟨count, bytes, bits, same⟩ := rest
  simp only [Reports, scan, next, on, count, bytes]
  refine ⟨trivial, trivial, List.forall_mem_cons.mpr ⟨Or.inr rfl, bits⟩, ?_⟩
  simp [selected] at same ⊢
  exact same

private theorem skip {s a : Cursor Fp} {t : Slot Fp} {ts : List (Slot Fp)} {n len : Fp}
    {ms : List A} (next : advance s t = a) (off : a.1[0] = 0)
    (data : t.1 = t.2.1) (rest : Reports emit a ts n len ms) :
    Reports emit s (t :: ts) n (t.2.1 * (len+1)) ms := by
  obtain ⟨count, bytes, bits, same⟩ := rest
  simp only [Reports, scan, next, off, count, bytes, data, sub_self, add_zero]
  refine ⟨trivial, trivial, List.forall_mem_cons.mpr ⟨Or.inl rfl, bits⟩, ?_⟩
  simpa [selected] using same

private def pending (ptr : Nat) (bs : Buffer) (k : Nat) : List A :=
  (List.range' (k/8+1) (bs.length/8 - k/8)).map fun j => emit (word ptr bs j)

private theorem after_bytes (bs : Buffer) (xs : List Buffer) (pad : Nat)
    (tail : ∀ s, Reports emit s (tape xs pad) (xs.length : Fp) 0 (sequence emit xs))
    (k : Nat) (le : k ≤ bs.length) :
    Reports emit (atByte k) ((bs.drop k).map octet ++ tape xs pad) (xs.length : Fp)
      ((bs.length - k : Nat) : Fp) (pending emit (xs.length+1) bs k ++ sequence emit xs) := by
  induction diff : bs.length - k generalizing k with
  | zero =>
    have eq : k = bs.length := by omega
    subst k
    simpa [pending] using tail (atByte bs.length)
  | succ d ih =>
    have inside : k < bs.length := by omega
    rw [List.drop_eq_getElem_cons inside, List.map_cons, List.cons_append]
    have rest := ih (k+1) inside (by omega)
    rw [show d = bs.length - (k+1) by omega] at rest
    have len : bs.length-k = bs.length-(k+1) + 1 := by omega
    rw [← diff, len, Nat.cast_add, Nat.cast_one]
    by_cases boundary : (k+1) % 8 = 0
    · have on : (atByte (k+1)).1[0] = (1 : Fp) := by simp [atByte, boundary]
      have step := hit emit (advance_byte k bs[k]) on rest
      have atWord : (k+1)/8 = k/8 + 1 := by omega
      have exactIndex : (k/8+1)*8 = k+1 := by omega
      have thisWord := frame_eq (p := p) bs xs pad (k/8+1) (by omega)
      rw [exactIndex, ite_eq_right (by omega : ¬ k/8+1 = 0)] at thisWord
      have index : (atByte (k+1)).2 = ((k/8+1 : Nat) : Fp) := by simp only [atByte, atWord]
      have data : (octet (p := p) bs[k]).1 - (octet (p := p) bs[k]).2.1 = 0 := sub_self _
      rw [index, data, thisWord] at step
      have count : bs.length/8 - k/8 = (bs.length/8 - (k+1)/8) + 1 := by omega
      rw [pending, count, List.range'_succ, List.map_cons, List.cons_append, ← atWord]
      simpa only [pending, octet, one_mul, add_zero, atWord] using step
    · have off : (atByte (k+1)).1[0] = (0 : Fp) := by simp [atByte, boundary]
      have step := skip emit (advance_byte k bs[k]) off rfl rest
      have same : (k+1)/8 = k/8 := by omega
      simpa only [pending, same, octet, one_mul] using step

private theorem tape_reports (xs : List Buffer) (pad : Nat) (s : Cursor Fp) :
    Reports emit s (tape xs pad) (xs.length : Fp) 0 (sequence emit xs) := by
  induction xs generalizing s with
  | nil =>
    change Reports emit s (List.replicate pad vacant) (List.length ([] : List Buffer) : Fp)
      0 (sequence emit [])
    induction pad generalizing s with
    | zero => simp [Reports, scan, Binary, selected, sequence]
    | succ pad ih =>
      rw [List.replicate_succ]
      have step := skip emit (s := s) (t := vacant) rfl (by simp [advance, vacant]) rfl (ih _)
      simpa only [vacant, zero_mul] using step
  | cons bs xs ih =>
    have step := hit emit (advance_marker s) (by simp [atByte])
      (after_bytes emit bs xs pad ih 0 (Nat.zero_le _))
    have first := frame_eq (p := p) bs xs pad 0 (Nat.zero_le _)
    simp only [List.drop_zero, atByte, Nat.zero_div, Nat.cast_zero, marker, sub_zero,
      Nat.sub_zero, zero_mul] at step
    simp only [Nat.zero_mul, List.drop_zero, Nat.cast_zero, Nat.sub_zero, ↓reduceIte] at first
    rw [first] at step
    rw [tape_cons, List.length_cons, Nat.cast_add, Nat.cast_one, sequence,
      List.range_eq_range', List.range'_succ, List.map_cons, List.cons_append]
    simpa only [pending, Nat.zero_div, Nat.sub_zero, marker] using step

/-- The same traversal used for word selection counts every buffer once. -/
theorem scan_markers (xs : List (List (BitVec 8))) (pad : Nat) (s : Cursor Fp) :
    (scan emit s (tape xs pad)).1 = (xs.length : Fp) :=
  (tape_reports emit xs pad s).1

/-- Correct for any field characteristic. Consumers bound counts before interpreting a
field coordinate as a natural number or using the rows on a multiset channel. -/
theorem candidates_spec (xs : List (List (BitVec 8))) (pad : Nat) :
    Binary (candidates emit (tape xs pad)) ∧
      selected (candidates emit (tape xs pad)) = sequence emit xs :=
  (tape_reports emit xs pad (Vector.replicate 8 0, 0)).2.2

end Clean.Air.Flat.ChunkRows
