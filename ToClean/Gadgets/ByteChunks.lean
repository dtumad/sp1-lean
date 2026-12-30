module

public import ToClean.Gadgets.ByteBuffer

/-! # A list of private byte strings in one bounded buffer

Clean's byte buffer represents one string. A second occupancy bit distinguishes
a data byte from the beginning of a string. An empty string costs one position,
a zero byte remains a byte, and no field element has to encode a length.
-/

@[expose] public section

open Clean

namespace Gadgets.ByteChunks
open Circuit

/-- A prefix mask, the byte values, and the data bits. An occupied position with
data bit zero starts a new chunk. -/
abbrev Input (n : Nat) := ProvablePair (ByteBuffer.Input n) (fields n)

/-- A start marker for each chunk, followed by its data. Even an empty
chunk has exactly one marker. -/
def tokens {α : Type} (xs : List (List α)) : List (Option α) :=
  xs.flatMap fun bs => none :: bs.map some

/-- Total capacity, including a start marker for each empty chunk. -/
def cost {α : Type} (xs : List (List α)) := xs.length + (xs.map List.length).sum

theorem length_tokens {α : Type} (xs : List (List α)) :
    (tokens xs).length = cost xs := by
  induction xs with
  | nil => rfl
  | cons bs xs ih =>
    rw [show tokens (bs :: xs) = (none :: bs.map some) ++ tokens xs from rfl,
      List.length_append, List.length_cons, List.length_map, ih]
    simp only [cost, List.length_cons, List.map_cons, List.sum_cons]
    omega

-- The first component consists of any data before the first marker.
private def parse {α : Type} (ts : List (Option α)) : List α × List (List α) :=
  ts.foldr (fun t s => match t with
    | none => ([], s.1 :: s.2)
    | some b => (b :: s.1, s.2)) ([], [])

private theorem parse_none {α : Type} (ts : List (Option α)) :
    parse (none :: ts) = ([], (parse ts).1 :: (parse ts).2) := rfl

private theorem parse_some {α : Type} (b : α) (ts : List (Option α)) :
    parse (some b :: ts) = (b :: (parse ts).1, (parse ts).2) := rfl

private theorem parse_data {α : Type} (bs : List α) (xs : List (Option α)) :
    parse (bs.map some ++ xs) = (bs ++ (parse xs).1, (parse xs).2) := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp [parse_some, ih]

private theorem parse_tokens {α : Type} (xs : List (List α)) :
    parse (tokens xs) = ([], xs) := by
  induction xs with
  | nil => rfl
  | cons bs xs ih =>
    change parse (none :: (bs.map some ++ tokens xs)) = _
    simp only [parse_none, parse_data, ih, List.append_nil]

private theorem emit_parse {α : Type} (ts : List (Option α)) :
    (parse ts).1.map some ++ tokens (parse ts).2 = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp only [parse_none, parse_some, tokens, List.map_cons, List.map_nil, List.flatMap_cons,
      List.nil_append, List.cons_append] at ih ⊢ <;> rw [ih]

/-- Split at the markers, ignoring any bytes before the first marker. -/
@[no_expose] def ofTokens {α : Type} (ts : List (Option α)) : List (List α) :=
  (parse ts).2

theorem ofTokens_tokens {α : Type} (xs : List (List α)) : ofTokens (tokens xs) = xs :=
  congrArg Prod.snd (parse_tokens xs)

/-- A stream that begins with a marker loses no tokens when split into chunks. -/
theorem tokens_ofTokens {α : Type} (ts : List (Option α)) :
    tokens (ofTokens (none :: ts)) = none :: ts :=
  emit_parse (none :: ts)

variable {p n : Nat} [Fact p.Prime]

private def put (n : Nat) (ts : List (Option (BitVec 8))) : Input n (F p) :=
  let values := ts.toArray
  (ByteBuffer.pack n (ts.map fun t => t.getD 0),
    Vector.ofFn fun i => if values[i.val]?.join.isSome then 1 else 0)

/-- Canonical packing uses one position for each start marker and each byte. -/
@[no_expose] def pack (n : Nat) (xs : List (List (BitVec 8))) : Input n (F p) := put n (tokens xs)

/-- Canonical cells consist of the byte buffer and a bit for every data token.
Padding and chunk markers both have a zero data bit. -/
theorem pack_eq (n : Nat) (xs : List (List (BitVec 8))) :
    pack (p := p) n xs =
      (ByteBuffer.pack n ((tokens xs).map fun t => t.getD 0),
        Vector.ofFn fun i => if (tokens xs).toArray[i.val]?.join.isSome then 1 else 0) := by
  simp only [pack, put]

private def mark (data : Vector (F p) n) (bs : List (BitVec 8)) : List (Option (BitVec 8)) :=
  let values := bs.toArray
  List.ofFn fun i : Fin bs.length =>
    if ByteBuffer.read data i.val = 1 then some (values[i.val]'(by simp [values])) else none

/-- Read each string in order from the same three vectors. -/
@[no_expose] def opened (x : Input n (F p)) : List (List (BitVec 8)) :=
  ofTokens (mark x.2 (ByteBuffer.opened x.1))

private theorem read_bit (d : Vector (F p) n) (i : Fin n) :
    ByteBuffer.read d i.val = d[i] := by simp [ByteBuffer.read]

theorem opened_pack (hp : 2^8 < p) {xs : List (List (BitVec 8))} (room : cost xs ≤ n) :
    opened (pack (p := p) n xs) = xs := by
  let ts := tokens xs
  have bound : ts.length ≤ n := by rwa [show ts = tokens xs from rfl, length_tokens]
  have eq : mark (put (p := p) n ts).2 (ByteBuffer.opened (put (p := p) n ts).1) = ts := by
    rw [show (put (p := p) n ts).1 = ByteBuffer.pack n (ts.map fun t => t.getD 0) from rfl,
      ByteBuffer.opened_pack hp (by simpa using bound)]
    apply List.ext_getElem
    · simp [mark]
    · intro i _ hi
      have small := hi.trans_le bound
      simp only [mark, List.getElem_ofFn, List.getElem_toArray, List.getElem_map, put,
        ByteBuffer.read, List.getElem?_toArray,
        Vector.getElem?_eq_getElem small, Vector.getElem_ofFn, List.getElem?_eq_getElem hi,
        Option.join_some]
      cases ts[i] <;> simp
  unfold opened pack
  rw [eq, ofTokens_tokens]

/-- Even a malformed empty queue contains no chunks. -/
theorem opened_empty (x : Input 0 (F p)) : opened x = [] := by
  have h : x.1.2.toList = [] := List.eq_nil_of_length_eq_zero (Vector.length_toList ..)
  simp [opened, ByteBuffer.opened, h]
  rfl

/-- A start marker ignores its value. Any malformed leading data before the first
marker are discarded by `opened`, so the first value is irrelevant even there. -/
private theorem ignore_first {n : Nat} (d : Vector (F p) n) (k : Nat) (a b : BitVec 8) (xs : List (BitVec 8)) :
    (parse (mark d ((a :: xs).take k))).2 = (parse (mark d ((b :: xs).take k))).2 := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [List.take_succ_cons, mark, List.length_cons, List.ofFn_succ, List.getElem_toArray,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    by_cases h : ByteBuffer.read d 0 = 1 <;> simp only [h, ↓reduceIte]
    rfl

/-- Changing the first value cell preserves the decoded tape on every raw
assignment. It belongs either to a marker or to discarded leading data. -/
theorem opened_set_first (x : Input (n + 1) (F p)) (a : F p) :
    opened ((x.1.1, Vector.ofFn (Fin.cons a (fun i : Fin n => x.1.2[i.succ]))), x.2) =
      opened x := by
  have vals : x.1.2.toList = List.ofFn (fun i : Fin (n + 1) => x.1.2[i]) := by
    rw [← Vector.toList_ofFn]
    congr 1
    ext i hi
    simp
  simp only [opened, ByteBuffer.opened, vals, Vector.toList_ofFn, List.ofFn_succ,
    Fin.cons_zero, Fin.cons_succ, Fin.getElem_fin, List.map_cons]
  exact ignore_first x.2 _ _ _ _

attribute [local instance 2000] FiniteField.instDecidableEq in
/-- If the decoded chunks fill the queue, no ignored prefix or padding can remain.
This holds on raw assignments, before checking that the field encoding is canonical. -/
theorem getElem_of_opened_full {xs : List (List (BitVec 8))} (x : Input n (F p))
    (h : opened x = xs) (fill : cost xs = n) (i : Fin n) :
    x.1.1[i] = 1 ∧
      (if x.2[i] = 1 then some (BitVec.ofNat 8 x.1.2[i].val) else none) =
        (tokens xs)[i.val]'(by rw [length_tokens, fill]; exact i.isLt) := by
  have cap : PrefixMask.length x.1.1 ≤ n := by
    simpa [PrefixMask.length] using List.countP_le_length (l := x.1.1.toList) (p := (· == 1))
  let ts := mark x.2 (ByteBuffer.opened x.1)
  have len : ts.length = PrefixMask.length x.1.1 := by simp [ts, mark, ByteBuffer.opened, cap]
  have enc := emit_parse ts
  change (parse ts).2 = _ at h
  rw [h] at enc
  have eq := congrArg List.length enc
  rw [List.length_append, List.length_map, length_tokens, fill, len] at eq
  have first := List.eq_nil_of_length_eq_zero (show (parse ts).1.length = 0 by omega)
  have counts : x.1.1.toList.countP (· == 1) = x.1.1.toList.length := by
    rw [Vector.length_toList]
    change PrefixMask.length x.1.1 = n
    omega
  refine ⟨beq_iff_eq.mp (List.countP_eq_length.mp counts _ (Vector.mem_toList_iff.mpr
    (Vector.getElem_mem i.isLt))), ?_⟩
  rw [first, List.map_nil, List.nil_append] at enc
  simp only [enc, ts, mark, List.getElem_ofFn, ByteBuffer.opened, List.getElem_toArray,
    List.getElem_take, List.getElem_map, Vector.getElem_toList, ByteBuffer.read,
    Vector.getElem?_eq_getElem i.isLt, Option.getD_some]
  rfl

private theorem canonical (x : Input n (F p))
    (buf : ∃ bytes : List (BitVec 8), bytes.length ≤ n ∧ x.1 = ByteBuffer.pack n bytes)
    (flags : ∀ i : Fin n, IsBool x.2[i])
    (live : ∀ i : Fin n, (1 - x.1.1[i]) * x.2[i] = 0)
    (values : ∀ i : Fin n, (1 - x.2[i]) * x.1.2[i] = 0)
    (first : ByteBuffer.read x.2 0 = 0) (hp : 2^8 < p) :
    ∃ xs : List (List (BitVec 8)), cost xs ≤ n ∧ x = pack n xs := by
  obtain ⟨bs, room, same⟩ := buf
  let ts := mark x.2 bs
  have len : ts.length = bs.length := List.length_ofFn
  have start : (parse ts).1 = [] := by
    by_cases h : bs.length = 0
    · rw [List.eq_nil_of_length_eq_zero (len.trans h)]
      rfl
    have pos : 0 < ts.length := by omega
    have head : ts[0] = none := by simp [ts, mark, first]
    have eq : ts = none :: ts.drop 1 := by
      simpa [head] using (List.cons_getElem_drop_succ (l := ts) (n := 0) (h := pos)).symm
    rw [eq]
    rfl
  have enc := emit_parse ts
  rw [start, List.map_nil, List.nil_append] at enc
  refine ⟨(parse ts).2, ?_, ?_⟩
  · rw [← length_tokens, enc, len]
    exact room
  rw [pack, enc]
  apply Prod.ext
  · have decoded : ts.map (fun t => t.getD 0) = bs := by
      apply List.ext_getElem
      · simp [len]
      · intro i _ h
        simp only [List.getElem_map, ts, mark, List.getElem_ofFn, Fin.getElem_fin, List.getElem_toArray,
          read_bit x.2 ⟨i, h.trans_le room⟩]
        rcases flags ⟨i, h.trans_le room⟩ with zero | one
        · have z := values ⟨i, h.trans_le room⟩
          simp [same, ByteBuffer.pack, h, zero] at z
          have eq := congrArg ZMod.val z
          rw [ZMod.val_natCast_of_lt (bs[i].isLt.trans hp), ZMod.val_zero] at eq
          change x.2[i] = 0 at zero
          simp [zero, ← BitVec.toNat_inj, eq]
        · change x.2[i] = 1 at one
          simp [one]
    exact same.trans (congrArg (ByteBuffer.pack n) decoded.symm)
  · apply Vector.ext
    intro i hi
    by_cases h : i < bs.length
    · have bit : IsBool x.2[i] := flags ⟨i, hi⟩
      rcases bit with flag | flag <;> simp [put, ts, mark, h, ByteBuffer.read, Vector.getElem?_eq_getElem hi, flag]
    · have z := live ⟨i, hi⟩
      simp [same, ByteBuffer.pack, h] at z
      simp [put, List.getElem?_eq_none (by omega : ts.length ≤ i), z]

private theorem pack_bits (xs : List (List (BitVec 8))) (i : Fin n) :
    let x := pack (p := p) n xs
    IsBool x.2[i] ∧ (1 - x.1.1[i]) * x.2[i] = 0 ∧ (1 - x.2[i]) * x.1.2[i] = 0 := by
  let ts := tokens xs
  by_cases h : i.val < ts.length
  · have h' : i.val < (tokens xs).length := h
    cases e : (tokens xs)[i.val] <;> simp [pack, put, h', e, ByteBuffer.pack, IsBool]
  · have h' : (tokens xs).length ≤ i.val := Nat.le_of_not_lt h
    simp [pack, put, ByteBuffer.pack, List.getElem?_eq_none h', IsBool]

private theorem pack_start (n : Nat) (xs : List (List (BitVec 8))) :
    ByteBuffer.read (pack (p := p) n xs).2 0 = 0 := by
  cases n <;> cases xs <;> simp [ByteBuffer.read, pack, put, tokens]

variable [Fact (p > 2)]

/-- Accept exactly the canonical bounded encodings, including an empty buffer.
A data bit requires an occupied slot. A non-data position is zero, and the
first occupied position starts a string. -/
def circuit (n : Nat) (hp : 2^8 < p) : FormalAssertion (F p) (Input n) where
  main x := do
    assertion (ByteBuffer.circuit n hp) x.1
    Circuit.forEach x.2 fun b => assertZero (b * (b - 1))
    Circuit.forEach (Vector.ofFn fun i : Fin n => (1 - x.1.1[i]) * x.2[i]) assertZero
    Circuit.forEach (Vector.ofFn fun i : Fin n => (1 - x.2[i]) * x.1.2[i]) assertZero
    assertZero (ByteBuffer.read x.2 0)
  Spec x := ∃ xs : List (List (BitVec 8)), cost xs ≤ n ∧ x = pack n xs
  soundness := by
    circuit_proof_start [ByteBuffer.circuit]
    subst input
    obtain ⟨buf, flags, live, values, first⟩ := h_holds
    apply canonical _ buf _ _ _ _ hp
    · simpa only [circuit_norm, ProvableType.Clean.getElem_eval_fields, IsBool.iff_mul_sub_one] using flags
    · simpa only [circuit_norm, ProvableType.Clean.getElem_eval_fields] using live
    · simpa only [circuit_norm, ProvableType.Clean.getElem_eval_fields] using values
    · simpa only [circuit_norm, ByteBuffer.eval_read] using first
  completeness := by
    circuit_proof_start [ByteBuffer.circuit]
    obtain ⟨xs, room, rfl⟩ := h_spec
    have eq₁ := congrArg Prod.fst h_input
    have eq₂ := congrArg Prod.snd h_input
    simp only [circuit_norm] at eq₁ eq₂
    have flags := congrArg Prod.fst eq₁
    have data := congrArg Prod.snd eq₁
    simp only [circuit_norm] at flags data
    simp only [circuit_norm, ByteBuffer.eval_read, eq₂, flags, data]
    refine ⟨⟨(tokens xs).map fun t => t.getD 0, ?_, rfl⟩, ?_, ?_, ?_, pack_start n xs⟩
    · rwa [List.length_map, length_tokens]
    · exact fun i => IsBool.iff_mul_sub_one.mp (pack_bits xs i).1
    · exact fun i => (pack_bits xs i).2.1
    · exact fun i => (pack_bits xs i).2.2

end Gadgets.ByteChunks
