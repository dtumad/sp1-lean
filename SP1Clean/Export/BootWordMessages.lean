module

public import SP1Clean.Export.BootWordScan

/-! # Exact coverage of the native immutable hint words

The proof runs backwards through the bytes of a chunk while retaining the
forward phase at the cut. A chunk and its tail are in the opposite order to
the native provider, so the final comparison is a permutation of messages.
-/

@[expose] public section

namespace SP1Clean.Export.BootWordScan
open Semantics Semantics.HintQueue BootWordOrder BootWordKey
open Gadgets.ByteChunks Air.Flat.PackedRows

private def Reports (s : Cursor Fp) (ts : List (Slot Fp)) (n : Fp) (ms : List (fields 7 Fp)) :=
  (scan s ts).1 = n ∧ Binary (scan s ts).2 ∧ (selected (scan s ts).2).Perm ms

private theorem hit {s a : Cursor Fp} {t : Slot Fp} {ts : List (Slot Fp)} {n : Fp}
    {ms : List (fields 7 Fp)} (next : advance s t = a) (on : a.1[0] = 1)
    (rest : Reports a ts n ms) :
    Reports s (t :: ts) (n + (t.1 - t.2.1)) (message n a.2 ts :: ms) := by
  obtain ⟨count, bits, same⟩ := rest
  simp only [Reports, scan, next, on, count]
  refine ⟨trivial, List.forall_mem_cons.mpr ⟨Or.inr rfl, bits⟩, ?_⟩
  simpa [selected] using same.cons (message n a.2 ts)

private theorem skip {s a : Cursor Fp} {t : Slot Fp} {ts : List (Slot Fp)} {n : Fp}
    {ms : List (fields 7 Fp)} (next : advance s t = a) (off : a.1[0] = 0)
    (data : t.1 = t.2.1) (rest : Reports a ts n ms) :
    Reports s (t :: ts) n ms := by
  obtain ⟨count, bits, same⟩ := rest
  simp only [Reports, scan, next, off, count, data, sub_self, add_zero]
  refine ⟨trivial, List.forall_mem_cons.mpr ⟨Or.inl rfl, bits⟩, ?_⟩
  simpa [selected] using same

private def encode (ptr : Nat) (bs : Bytes) (j : Nat) : fields 7 Fp :=
  compact (WordRecord.encode ptr bs j)

/-- Words strictly after the one begun at or before `k` consumed bytes. -/
private def pending (ptr : Nat) (bs : Bytes) (k : Nat) : List (fields 7 Fp) :=
  (List.range' (k/8+1) (bs.length/8 - k/8)).map (encode ptr bs)

private theorem after_bytes (bs : Bytes) (xs : List Bytes) (pad : Nat)
    (hp : xs.length + 1 < 2^48) (bound : bs.length < 2^48)
    (tail : ∀ s, Reports s (tape xs pad) (xs.length : Fp) ((rows xs).map compact))
    (k : Nat) (le : k ≤ bs.length) :
    Reports (atByte k) ((bs.drop k).map octet ++ tape xs pad) (xs.length : Fp)
      (pending (xs.length+1) bs k ++ (rows xs).map compact) := by
  induction diff : bs.length - k generalizing k with
  | zero =>
    have eq : k = bs.length := by omega
    subst k
    simpa [pending] using tail (atByte bs.length)
  | succ d ih =>
    have inside : k < bs.length := by omega
    rw [List.drop_eq_getElem_cons inside, List.map_cons, List.cons_append]
    have rest := ih (k+1) inside (by omega)
    by_cases boundary : (k+1) % 8 = 0
    · have on : (atByte (k+1)).1[0] = 1 := by simp [atByte, boundary]
      have step := hit (advance_byte k bs[k]) on rest
      have atWord : (k+1)/8 = k/8 + 1 := by omega
      have exactIndex : (k/8+1)*8 = k+1 := by omega
      have thisWord := message_eq bs xs pad (k/8+1) hp (by omega) (by omega)
      rw [exactIndex] at thisWord
      have index : (atByte (k+1)).2 = ((k/8+1 : Nat) : Fp) := by
        simp only [atByte, atWord]
      rw [index, thisWord] at step
      have len : bs.length/8 - k/8 = (bs.length/8 - (k+1)/8) + 1 := by omega
      rw [pending, len, List.range'_succ, List.map_cons, List.cons_append, ← atWord]
      simpa only [pending, encode, octet, sub_self, add_zero, atWord] using step
    · have off : (atByte (k+1)).1[0] = 0 := by simp [atByte, boundary]
      have step := skip (advance_byte k bs[k]) off rfl rest
      have same : (k+1)/8 = k/8 := by omega
      simpa only [pending, same] using step

private theorem tape_reports (xs : List Bytes) (pad : Nat) (fit : cost xs < 2^48)
    (s : Cursor Fp) : Reports s (tape xs pad) (xs.length : Fp) ((rows xs).map compact) := by
  induction xs generalizing s with
  | nil =>
    change Reports s (List.replicate pad vacant) (List.length ([] : List Bytes) : Fp)
      ((rows []).map compact)
    induction pad generalizing s with
    | zero => simp [Reports, scan, Binary, selected, rows]
    | succ pad ih =>
      rw [List.replicate_succ]
      exact skip rfl (by simp [advance, vacant]) rfl (ih _)
  | cons bs xs ih =>
    have room : cost xs < 2^48 := by
      simp only [cost, List.length_cons, List.map_cons, List.sum_cons] at fit ⊢
      omega
    have hp : xs.length + 1 < 2^48 := by
      unfold cost at fit
      simp only [List.length_cons] at fit
      omega
    have bound : bs.length < 2^48 := by
      simp only [cost, List.map_cons, List.sum_cons] at fit
      omega
    have step := hit (advance_marker s) (by simp [atByte])
      (after_bytes bs xs pad hp bound (ih room) 0 (Nat.zero_le _))
    have first := message_eq bs xs pad 0 hp (by decide) (Nat.zero_le _)
    simp only [List.drop_zero, atByte, Nat.zero_div, Nat.cast_zero, marker, sub_zero] at step
    simp only [Nat.zero_mul, List.drop_zero, Nat.cast_zero] at first
    rw [first] at step
    rw [tape_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨step.1, step.2.1, step.2.2.trans ?_⟩
    have order : rows (bs :: xs) = rows xs ++
        (List.range (wordCount bs)).map (WordRecord.encode (xs.length+1) bs) := by
      simp only [rows, List.reverse_cons, List.zipIdx_append, List.length_reverse, Nat.zero_add,
        List.flatMap_append, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    rw [order, List.map_append, List.map_map, List.range_eq_range', wordCount, List.range'_succ,
      List.map_cons]
    simpa only [pending, encode, Nat.zero_div, Nat.sub_zero, List.cons_append, Function.comp_def]
      using! (List.perm_append_comm (l₁ := (encode (xs.length+1) bs 0 ::
        pending (xs.length+1) bs 0)) (l₂ := (rows xs).map compact))

/-- Fixed positions with arbitrary inactive gaps, even between two empty buffers. -/
def candidates {R : Type} [Zero R] [One R] [OfNat R 256] [Mul R] [Sub R] [Add R]
    (ts : List (Slot R)) : List (R × fields 7 R) :=
  (scan (Vector.replicate 8 0, 0) ts).2

theorem candidates_length (ts : List (Slot Fp)) : (candidates ts).length = ts.length :=
  scan_length _ _

theorem candidates_spec (xs : List Bytes) (pad : Nat) (fit : cost xs < 2^48) :
    Binary (candidates (tape (p := SP1Prime) xs pad)) ∧
      (selected (candidates (tape xs pad))).Perm ((rows xs).map compact) :=
  (tape_reports xs pad fit (Vector.replicate 8 0, 0)).2

end SP1Clean.Export.BootWordScan
