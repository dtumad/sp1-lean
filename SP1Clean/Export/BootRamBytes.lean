module

public import SP1Clean.Export.PrivateRamWindow
public import SP1Clean.Export.BootChangeCheck
public import SP1Clean.Export.BootRamPatch
import Mathlib.Tactic.IntervalCases

/-! # Local byte differences on the existing edit opening

Each edit reuses its checked source interval and new word. Nine consecutive
endpoints bind the eight little-endian lanes, including carries at the end
of RAM. The circuit has constant size per edit independently of the physical
interval count.
-/

public section

open Clean

namespace SP1Clean.Export.BootRamBytes
open Semantics FinalMemoryChange Circuit PrivateRamByte BootRamEdges

/-- Extra advice local to one edit. -/
structure Witness (F : Type) where
  /-- The complete lane window, including the exclusive upper endpoint. -/
  points : ProvableVector Word 9 F
  /-- The word supplied by the public source lookup. -/
  before : fields 8 F
  /-- The new word carried by the original opening. -/
  after : fields 8 F
deriving ProvableStruct
provable_struct_eval_lemmas Witness

private abbrev Packed := ProvablePair Word (fields 8)

private def Octets (w : Word SP1Field) (bs : fields 8 SP1Field) : Prop :=
  (∀ i : Fin 8, bs[i.val].val < 256) ∧ w = Word.ofBytes bs

private theorem eval_word (env : Environment SP1Field) (bs : Var (fields 8) SP1Field) :
    eval env (Word.ofBytes bs) = Word.ofBytes (eval env bs) := by
  ext i hi
  interval_cases i <;> simp only [Word.ofBytes, circuit_norm]

private def unpack : FormalAssertion SP1Field Packed where
  main x := do
    Circuit.forEach x.2 fun b => assertion (Gadgets.ToBits.rangeCheck 8 (by decide)) b
    assertion (Gadgets.Equality.circuit Word) (x.1, Word.ofBytes x.2)
  Spec x := Octets x.1 x.2
  computableWitnesses := by computable_witnesses [Word.ofBytes]
  soundness := by
    circuit_proof_start [Gadgets.ToBits.rangeCheck, Gadgets.Equality.circuit, eval_word]
    subst input
    exact h_holds
  completeness := by
    circuit_proof_start [Gadgets.ToBits.rangeCheck, Gadgets.Equality.circuit, eval_word]
    subst input
    exact h_spec

private theorem unpack_byte (v : BitVec 64) {bs : fields 8 SP1Field}
    (ok : Octets (Word.ofBitVec64 v) bs) (i : Fin 8) :
    bs[i.val] = ((v.extractLsb' (8 * i.val) 8).toNat : SP1Field) := by
  have w := congrArg Word.toBitVec64 ok.2
  rw [Word.toBitVec64_ofByteFields _ ok.1, Word.toBitVec64_ofBitVec64] at w
  rw [w, Word.bytesValue_extract _ i, Fin.getElem_fin, Vector.getElem_map, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show bs[i.val].val < 256 from ok.1 i), ZMod.natCast_zmod_val]

private def octets (v : BitVec 64) : fields 8 SP1Field :=
  (Word.toBytes v).map fun b => (b.toNat : SP1Field)

private theorem octets_spec (v : BitVec 64) : Octets (Word.ofBitVec64 v) (octets v) := by
  constructor
  · intro i
    have bound := (Word.toBytes v)[i.val].isLt
    simp only [octets, Vector.getElem_map, ZMod.val_natCast_of_lt
      (lt_of_lt_of_le bound (by decide : 2^8 ≤ SP1Prime))]
    exact bound
  · apply Word.eq_of_toBitVec64_eq (Word.isU64_ofBitVec64 _) (Word.ofBytes_isU64 _)
    rw [Word.toBitVec64_ofBitVec64, Word.toBitVec64_ofBytes, Word.bytesValue_toBytes]

/-- The word and source interval are the physical inputs to the edit checker. -/
abbrev Row := ProvablePair Entry (ProvablePair WordIntervalRow Witness)

/-- Authenticate the endpoints and byte decompositions without querying RAM a second time. -/
def rowCircuit : FormalAssertion SP1Field Row :=
  (windowCircuit.contramap (J := Row) (fun x => (x.1.1.2.address, x.2.2.points))
    (fun x => (x.1.1.2.address, x.2.2.points)) (fun _ _ => by simp only [circuit_norm])).conjunction
    ((unpack.contramap (fun x => (x.2.1.value, x.2.2.before))
      (fun x => (x.2.1.value, x.2.2.before)) (fun _ _ => by simp only [circuit_norm])).conjunction
      (unpack.contramap (fun x => (x.1.2, x.2.2.after)) (fun x => (x.1.2, x.2.2.after))
        (fun _ _ => by simp only [circuit_norm])))

private theorem row_assumptions (x : Row SP1Field) : rowCircuit.Assumptions x :=
  ⟨window_assumptions _, trivial, trivial⟩

/-- A register or vacancy has RAM tag zero, so all its lane weights vanish. -/
@[expose] def pieces {R : Type} [Mul R] [Sub R] (x : Row R) : List (MemoryIntervalRow R) :=
  lanes (n := 8) (fun i => x.2.2.points[i.val]) fun i =>
    x.1.1.2.ram * (x.2.2.after[i.val] - x.2.2.before[i.val])

private theorem pieces_bounded {x : Row SP1Field} (ok : rowCircuit.Spec x) :
    ∀ r ∈ pieces x, Bounded r := by
  have window : windowCircuit.Spec (x.1.1.2.address, x.2.2.points) := ok.1
  intro r mem
  unfold pieces lanes at mem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
  obtain ⟨lo, hi⟩ := window_canonical window i
  refine ⟨lo, hi, ?_⟩
  exact (window_point window i.castSucc).le.trans
    ((Nat.add_le_add_left (Nat.le_succ i.val) _).trans (window_point window i.succ).ge)

private def key (e : Option (MemLoc × BitVec 64)) := (e.getD (.reg 0, 0)).1
private def word (e : Option (MemLoc × BitVec 64)) := (e.getD (.reg 0, 0)).2

private theorem resolve (s : MemorySnapshot) (e : Option (MemLoc × BitVec 64)) (r : WordIntervalRow SP1Field)
    (paid : ((encodeSlot e).1.2.ram, r) ∈ BootChangeSource.bank s)
    (row : BootChangeRows.Spec (encodeSlot e) r) :
    (key e).busAddress + 8 ≤ 2^48 ∧ Word.ofBitVec64 (s.read (key e)) = r.value := by
  obtain ⟨q, eq, bound, old⟩ := row.read paid
  have slot : (encodeSlot (p := SP1Prime) e).1.2 = encode (key e) := by cases e <;> rfl
  have same := encode_injective (eq.trans slot)
  rw [← same]
  refine ⟨?_, old⟩
  cases q with
  | reg i =>
    have := i.isLt
    change i.toNat + 8 ≤ 2^48
    omega
  | ram c =>
    simp only [MemLoc.busAddress] at bound ⊢
    omega

private def fill (s : MemorySnapshot) (e : Option (MemLoc × BitVec 64)) : Witness SP1Field :=
  ⟨populateWindow (key e).busAddress, octets (s.read (key e)), octets (word e)⟩

private theorem fill_ok (s : MemorySnapshot) (e : Option (MemLoc × BitVec 64)) (r : WordIntervalRow SP1Field)
    (room : (key e).busAddress + 8 ≤ 2^48) (old : Word.ofBitVec64 (s.read (key e)) = r.value) :
    rowCircuit.Spec (encodeSlot e, r, fill s e) := by
  have start : (encodeSlot (p := SP1Prime) e).1.2.address = pointWord (key e).busAddress := by cases e <;> rfl
  have new : (encodeSlot (p := SP1Prime) e).2 = Word.ofBitVec64 (word e) := by cases e <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · change windowCircuit.Spec ((encodeSlot e).1.2.address, populateWindow (key e).busAddress)
    rw [start]
    exact window_complete _ room
  · change Octets r.value (octets (s.read (key e)))
    rw [← old]
    exact octets_spec _
  · change Octets (encodeSlot e).2 (octets (word e))
    rw [new]
    exact octets_spec _

private theorem row_total (s : MemorySnapshot) (e : Option (MemLoc × BitVec 64)) (r : WordIntervalRow SP1Field)
    (room : (key e).busAddress + 8 ≤ 2^48) (old : Word.ofBitVec64 (s.read (key e)) = r.value)
    (w : Witness SP1Field) (ok : rowCircuit.Spec (encodeSlot e, r, w)) (q : Nat) :
    total (pieces (encodeSlot e, r, w)) q = (e.map (contribution s q)).getD 0 := by
  have start : (encodeSlot (p := SP1Prime) e).1.2.address = pointWord (key e).busAddress := by cases e <;> rfl
  have window : windowCircuit.Spec ((encodeSlot (p := SP1Prime) e).1.2.address, w.points) := ok.1
  have consecutive (i : Fin 9) : Word.toNat w.points[i.val] = (key e).busAddress + i.val := by
    have step := window_point window i
    simp only [start, pointWord, endpoint_toNat _ (by omega : (key e).busAddress < 2^64)] at step
    exact step
  unfold pieces
  rw [total_lanes (n := 8) (key e).busAddress (fun i => w.points[i.val]) _ consecutive]
  rcases e with _ | ⟨loc, v⟩
  · simp [encodeSlot, encode]
  cases loc with
  | reg i => simp [encodeSlot, live, encode, contribution]
  | ram c =>
    have before : Octets (Word.ofBitVec64 (s.memory.readWord (c.toNat * 8))) w.before := by
      change Octets (Word.ofBitVec64 (s.read (key (some (.ram c, v))))) w.before
      rw [old]
      exact ok.2.1
    have after : Octets (Word.ofBitVec64 v) w.after := ok.2.2
    simp only [Option.map_some, Option.getD_some, contribution, key, encodeSlot, live,
      encode, MemLoc.busAddress, one_mul]
    by_cases inside : c.toNat * 8 ≤ q ∧ q < c.toNat * 8 + 8
    · rw [dite_eq_left inside, ite_eq_left inside]
      let i : Fin 8 := ⟨q - c.toNat * 8, by omega⟩
      rw [unpack_byte _ after i, unpack_byte _ before i, ByteMemory.readWord_byte,
        show c.toNat * 8 + i.val = q by dsimp [i]; omega]
    · rw [dite_eq_right inside, ite_eq_right inside]

variable {n : Nat}

/-- A constant amount of extra advice per edit, shared across every target row. -/
abbrev Input (n : Nat) := ProvablePair (BootChangeRows.Input n) (ProvableVector Witness n)

/-- Project one opening entry and its two local certificates. -/
@[expose] def item {R : Type} (x : Input n R) (i : Fin n) : Row R :=
  (x.1.1[i.val], x.1.2[i.val], x.2[i.val])

private theorem eval_item (env : Environment SP1Field) (x : Var (Input n) SP1Field) (i : Fin n) :
    eval env (item x i) = item (eval env x) i := by
  simp only [item, circuit_norm, getElem_eval_vector (α := Entry)]

/-- Each original slot supplies eight differences once. -/
@[expose] def circuit (n : Nat) : FormalAssertion SP1Field (Input n) :=
  FormalAssertion.all (List.ofFn fun i : Fin n =>
    rowCircuit.contramap (fun x => item x i) (fun x => item x i) (fun env x => by exact eval_item env x i))

theorem assumptions (x : Input n SP1Field) : (circuit n).Assumptions x := by
  simp only [circuit, FormalAssertion.all_assumptions, List.forall_mem_ofFn_iff]
  exact fun i => row_assumptions (item x i)

private theorem circuit_spec (x : Input n SP1Field) :
    (circuit n).Spec x ↔ ∀ i : Fin n, rowCircuit.Spec (item x i) := by
  simp only [circuit, FormalAssertion.all_spec, List.forall_mem_ofFn_iff]
  rfl

/-- Full list of edit endpoints, including every zero-weight lane. -/
@[expose] def rows {R : Type} [Mul R] [Sub R] (x : Input n R) : List (MemoryIntervalRow R) :=
  (List.ofFn (item x)).flatMap pieces

private theorem eval_pieces (env : Environment SP1Field) (x : Var Row SP1Field) :
    (pieces x).map (eval env) = pieces (eval env x) := by
  rw [pieces, lanes, List.map_ofFn, pieces, lanes]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, circuit_norm, getElem_eval_vector (α := Word)]

theorem eval_rows (env : Environment SP1Field) (x : Var (Input n) SP1Field) :
    (rows x).map (eval env) = rows (eval env x) := by
  rw [rows, List.map_flatMap, rows]
  have eq : List.ofFn (item (eval env x)) = (List.ofFn (item x)).map (eval env) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => (eval_item env x i).symm)
  rw [eq, List.flatMap_map]
  exact congrArg (fun f => (List.ofFn (item x)).flatMap f) (funext (eval_pieces env))

theorem rows_length {R : Type} [Mul R] [Sub R] (x : Input n R) :
    (rows x).length = n * 8 := by
  have count (rs : List (Row R)) : (rs.flatMap pieces).length = rs.length * 8 := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [pieces, lanes, List.length_ofFn]
      omega
  rw [rows, count, List.length_ofFn]

theorem rows_bounded {x : Input n SP1Field} (ok : (circuit n).Spec x) : ∀ r ∈ rows x, Bounded r := by
  intro r h
  obtain ⟨e, he, member⟩ := List.mem_flatMap.mp h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  exact pieces_bounded ((circuit_spec x).mp ok i) _ member

private theorem paid {s : MemorySnapshot} {x : BootChangeCheck.Input n SP1Field}
    {counts : BootChangeCheck.Counts s SP1Field} (ok : BootChangeCheck.Valid s x counts)
    (i : Fin n) :
    (x.1.1[i.val].1.2.ram, x.1.2[i.val]) ∈ BootChangeSource.bank s ∧
    BootChangeRows.Spec x.1.1[i.val] x.1.2[i.val] := by
  refine ⟨BootChangeSource.covered s ok.1 ok.2.2.1 ?_, (BootChangeRows.circuit_spec x.1).mp ok.2.1.1 i⟩
  rw [BootChangeRows.queries, Vector.toList_ofFn]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- Each live edit authenticates the original source and replacement bytes. -/
theorem live_bytes {s : MemorySnapshot} {x : BootChangeCheck.Input n SP1Field}
    {counts : BootChangeCheck.Counts s SP1Field} (ok : BootChangeCheck.Valid s x counts)
    {w} (valid : (circuit n).Spec (x.1, w)) (i : Fin n) (loc : MemLoc) (v : BitVec 64)
    (live : x.1.1[i.val] = encodeSlot (some (loc, v))) (j : Fin 8) :
    w[i.val].before[j.val] = (((s.read loc).extractLsb' (8 * j.val) 8).toNat : SP1Field) ∧
    w[i.val].after[j.val] = ((v.extractLsb' (8 * j.val) 8).toNat : SP1Field) := by
  have paidAt := paid ok i
  have checked := (circuit_spec _).mp valid i
  simp only [item, live] at paidAt checked
  have old : Word.ofBitVec64 (s.read loc) = x.1.2[i.val].value :=
    (resolve s (some (loc, v)) _ paidAt.1 paidAt.2).2
  have before : Octets (Word.ofBitVec64 (s.read loc)) w[i.val].before := by
    rw [old]
    exact checked.2.1
  exact ⟨unpack_byte _ before j, unpack_byte v checked.2.2 j⟩

/-- Byte columns for the exact slots authenticated by the two edit channels. -/
def supply (s : MemorySnapshot) (words : Opening n SP1Field) : ProvableVector Witness n SP1Field :=
  (words.map decodeSlot).map (fill s)

theorem supply_valid {s : MemorySnapshot} {x : BootChangeCheck.Input n SP1Field}
    {counts : BootChangeCheck.Counts s SP1Field} (ok : BootChangeCheck.Valid s x counts) :
    (circuit n).Spec (x.1, supply s x.1.1) := by
  obtain ⟨slots, eq, _⟩ := BootChangeCheck.extract ok
  rw [supply, eq, BootChangeCheck.decode_encodeSlots]
  refine (circuit_spec _).mpr fun i => ?_
  have paidAt := paid ok i
  simp only [item, eq, Vector.getElem_map] at paidAt ⊢
  obtain ⟨room, old⟩ := resolve s _ _ paidAt.1 paidAt.2
  exact fill_ok s _ _ room old

private theorem sum_flat {α : Type} (xs : List α) (f : α → List (MemoryIntervalRow SP1Field)) (q : Nat) :
    total (xs.flatMap f) q = (xs.map fun x => total (f x) q).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, total_append, ih, List.map_cons, List.sum_cons]

private theorem filter_sum (es : List (Option (MemLoc × BitVec 64))) (f : MemLoc × BitVec 64 → SP1Field) :
    (es.map fun e => (e.map f).getD 0).sum = ((es.filterMap id).map f).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [ih]

private theorem assembled {α : Type} (pieces : α → List (MemoryIntervalRow SP1Field)) (edits : Fin n → α)
    (slots : Vector (Option (MemLoc × BitVec 64)) n) (f : MemLoc × BitVec 64 → SP1Field) (q : Nat)
    (boundAt : ∀ i : Fin n, total (pieces (edits i)) q = (slots[i.val].map f).getD 0) :
    total ((List.ofFn edits).flatMap pieces) q = ((slots.toList.filterMap id).map f).sum := by
  rw [sum_flat, List.map_ofFn, ← filter_sum]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i hi _
    have bound : i < n := by simpa using hi
    simp only [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList, Function.comp_apply]
    exact boundAt ⟨i, bound⟩

/-- Even on a malicious opening, the per-lane ledger represents the native
patch difference at each address. -/
theorem rows_total {s : MemorySnapshot} {x : BootChangeCheck.Input n SP1Field}
    {counts : BootChangeCheck.Counts s SP1Field} (ok : BootChangeCheck.Valid s x counts)
    {w} (valid : (circuit n).Spec (x.1, w)) (q : Nat) :
    total (rows (x.1, w)) q =
      ((BootChangeCheck.entries x.1.1).map (contribution s q)).sum := by
  obtain ⟨slots, eq, _⟩ := BootChangeCheck.extract ok
  have atSlot (i : Fin n) : total (pieces (item (x.1, w) i)) q =
      (slots[i.val].map (contribution s q)).getD 0 := by
    have paidAt := paid ok i
    have checked := (circuit_spec _).mp valid i
    simp only [item, eq, Vector.getElem_map] at paidAt checked ⊢
    obtain ⟨room, old⟩ := resolve s _ _ paidAt.1 paidAt.2
    exact row_total s _ _ room old _ checked q
  have same : BootChangeCheck.entries x.1.1 = slots.toList.filterMap id := by
    rw [eq, BootChangeCheck.entries_encode]
  rw [same]
  exact assembled pieces (item (x.1, w)) slots (contribution s q) q atSlot

end SP1Clean.Export.BootRamBytes
