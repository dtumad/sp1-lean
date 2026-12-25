module

public import SP1Clean.Export.BootChangeSource
public import SP1Clean.Native.Operations.WordOrder

/-! # Canonical final-memory slots

Each slot borrows one old word from the public source bank, including a fixed
register-zero read for vacancies. A live RAM address must be aligned. The interval
bound and the change in value are checked locally. This does not order edits.
-/

public section

open Clean

namespace SP1Clean.Export.BootChangeRows
open Air.Flat Circuit Semantics FinalMemoryChange BootChangeSource

private theorem aligned_iff (a : Word SP1Field) (addr : Word.isU64 a) (tag : SP1Field) (binary : IsBool tag) :
    (tag * a[0] * (8 : SP1Field)⁻¹).val < 2^13 ↔ (tag = 1 → Word.toNat a % 8 = 0) := by
  rcases binary with rfl | rfl
  · simp
  simp only [one_mul, forall_const, Word.toNat_def]
  have nonzero : (8 : SP1Field) ≠ 0 := by decide
  have prime : 2^16 < SP1Prime := by decide
  have small : a[0].val < 2^16 := addr 0
  constructor
  · intro bound
    have eq : a[0].val = (a[0] * (8 : SP1Field)⁻¹).val * 8 := by
      conv_lhs => rw [show a[0] = (a[0] * (8 : SP1Field)⁻¹) * 8 by
        rw [mul_assoc, inv_mul_cancel₀ nonzero, mul_one]]
      rw [ZMod.val_mul, show (8 : SP1Field).val = 8 by decide, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro aligned
    have eq : ((a[0].val / 8 : Nat) : SP1Field) * (8 : SP1Field) = a[0] := by
      rw [← Nat.cast_ofNat (R := SP1Field) (n := 8), ← Nat.cast_mul,
        show a[0].val / 8 * 8 = a[0].val by omega, ZMod.natCast_zmod_val]
    have scale : a[0] * (8 : SP1Field)⁻¹ = ((a[0].val / 8 : Nat) : SP1Field) := by
      conv_lhs => rw [← eq]
      rw [mul_assoc, mul_inv_cancel₀ nonzero, mul_one]
    rw [scale, ZMod.val_natCast_of_lt (by omega)]
    omega

private def Changed (e : Entry SP1Field) (r : WordIntervalRow SP1Field) : Prop :=
  e = encodeSlot none ∨ e.1.1 = 1 ∧ e.2 ≠ r.value

private theorem change_iff (e : Entry SP1Field) (r : WordIntervalRow SP1Field) (vacant same : SP1Field)
    (off : vacant = if e = encodeSlot none then 1 else 0)
    (eq : same = if e.2 = r.value then 1 else 0) :
    (1 - e.1.1) * (1 - vacant) = 0 ∧ e.1.1 * same = 0 ↔ Changed e r := by
  by_cases empty : e = encodeSlot none
  · rw [off, ite_eq_left empty, Changed]
    simp [empty, encodeSlot]
  rw [off, ite_eq_right empty, sub_zero, mul_one, sub_eq_zero, Changed, or_iff_right empty, eq_comm (a := 1)]
  exact and_congr_right fun on => by simp [on, eq]

/-- Slot-local unsigned checks, interval membership and canonical occupancy. -/
def Spec (e : Entry SP1Field) (r : WordIntervalRow SP1Field) : Prop :=
  Word.isU64 e.1.2.address ∧ Word.isU64 e.2 ∧ Word.isU64 r.lower ∧ Word.isU64 r.upper ∧
    Inside e.1.2.address r ∧ IsBool e.1.2.ram ∧ (e.1.2.ram = 1 → Word.toNat e.1.2.address % 8 = 0) ∧ Changed e r

/-- Occupancy is forced by exact equality to the vacancy or by a changed word.
The source tag may not be changed independently of the slot key. -/
@[expose] def row : FormalAssertion SP1Field (ProvablePair Entry WordIntervalRow) where
  main x := do
    let e := x.1
    let r := x.2
    let k := e.1.2
    assertion WordRangeCheck.circuit k.address
    assertion WordRangeCheck.circuit e.2
    assertion WordRangeCheck.circuit r.lower
    assertion WordRangeCheck.circuit r.upper
    assertion (WordOrder.circuit false) (r.lower, k.address)
    assertion (WordOrder.circuit true) (k.address, r.upper)
    assertBool k.ram
    assertion (Gadgets.ToBits.rangeCheck 13 (by decide)) (k.ram * k.address[0] * .const ((8 : SP1Field)⁻¹))
    let vacant ← Gadgets.IsEqual.circuit (α := Entry) (e, const (M := Entry) (encodeSlot none))
    let same ← Gadgets.IsEqual.circuit (α := Word) (e.2, r.value)
    assertZero ((1 - e.1.1) * (1 - vacant))
    assertZero (e.1.1 * same)
  Spec x := Spec x.1 x.2
  computableWitnesses := by computable_witnesses
  soundness := by
    circuit_proof_start [WordRangeCheck.circuit, WordRangeCheck.Spec, WordRangeCheck.Assumptions,
      WordOrder.circuit, assertBool, Gadgets.ToBits.rangeCheck, Gadgets.IsEqual.circuit,
      Gadgets.IsEqual.Spec, Gadgets.IsEqual.Assumptions, ProvableType.Clean.eval_const]
    subst input
    obtain ⟨a, v, l, u, lo, hi, tag, align, off, eq, gate⟩ := h_holds
    exact ⟨a, v, l, u, ⟨lo ⟨l, a⟩, hi ⟨a, u⟩⟩, tag, (aligned_iff _ a _ tag).mp align,
      (change_iff _ _ _ _ off eq).mp gate⟩
  completeness := by
    circuit_proof_start [WordRangeCheck.circuit, WordRangeCheck.Spec, WordRangeCheck.Assumptions,
      WordOrder.circuit, assertBool, Gadgets.ToBits.rangeCheck, Gadgets.IsEqual.circuit,
      Gadgets.IsEqual.Spec, Gadgets.IsEqual.Assumptions, ProvableType.Clean.eval_const]
    subst input
    obtain ⟨a, v, l, u, ⟨lo, hi⟩, tag, align, gate⟩ := h_spec
    exact ⟨a, v, l, u, ⟨⟨l, a⟩, lo⟩, ⟨⟨a, u⟩, hi⟩, tag, (aligned_iff _ a _ tag).mpr align,
      (change_iff _ _ _ _ h_env.1 h_env.2).mpr gate⟩

private def Valid (s : MemorySnapshot) (x : Option (MemLoc × BitVec 64)) : Prop :=
  ∀ e, x = some e → e.1.busAddress < 2^48 ∧ s.read e.1 ≠ e.2

/-- A checked, funded row recovers the addressed word in the original snapshot. -/
theorem Spec.read {s : MemorySnapshot} {e : Entry SP1Field} {r : WordIntervalRow SP1Field}
    (ok : Spec e r) (member : (e.1.2.ram, r) ∈ bank s) :
    ∃ q : MemLoc, encode q = e.1.2 ∧ q.busAddress < 2^48 ∧ Word.ofBitVec64 (s.read q) = r.value := by
  obtain ⟨addr, _, _, _, inside, _, align, _⟩ := ok
  exact BootChangeSource.read s member addr align inside

private theorem sound {s : MemorySnapshot} {e : Entry SP1Field} {r : WordIntervalRow SP1Field}
    (member : (e.1.2.ram, r) ∈ bank s) (ok : Spec e r) :
    ∃ x, e = encodeSlot x ∧ Valid s x := by
  obtain ⟨q, key, bound, old⟩ := ok.read member
  obtain ⟨_, value, _, _, _, _, _, empty | ⟨on, diff⟩⟩ := ok
  · exact ⟨none, empty, fun _ h => by contradiction⟩
  have word : Word.ofBitVec64 (Word.toBitVec64 e.2) = e.2 :=
    Word.eq_of_toBitVec64_eq (Word.isU64_ofBitVec64 _) value (Word.toBitVec64_ofBitVec64 _)
  refine ⟨some (q, Word.toBitVec64 e.2), ?_, ?_⟩
  · simp only [encodeSlot, live, key, word, ← on]
  · rintro _ h
    obtain rfl := Option.some.inj h
    refine ⟨bound, fun eq => diff (word.symm.trans ?_)⟩
    exact (congrArg Word.ofBitVec64 eq.symm).trans old

private theorem key_shape (q : MemLoc) (bound : q.busAddress < 2^48) :
    let k := encode (p := SP1Prime) q
    Word.isU64 k.address ∧ IsBool k.ram ∧ (k.ram = 1 → Word.toNat k.address % 8 = 0) := by
  refine ⟨Word.isU64_ofBitVec64 _, ?_⟩
  simp only [encode, endpoint_toNat q.busAddress (by omega)]
  cases q
  · exact ⟨Or.inl rfl, fun h => (zero_ne_one h).elim⟩
  · exact ⟨Or.inr rfl, fun _ => by simp [MemLoc.busAddress]⟩

private theorem complete (s : MemorySnapshot) (x : Option (MemLoc × BitVec 64)) (ok : Valid s x) :
    let e := encodeSlot (p := SP1Prime) x
    ∃ r, (e.1.2.ram, r) ∈ bank s ∧ Spec e r := by
  cases x with
  | none =>
    have bound : (MemLoc.reg 0).busAddress < 2^48 := by decide
    obtain ⟨r, mem, inside⟩ := lookup s (.reg 0) bound
    obtain ⟨l, u⟩ := bounds s mem
    obtain ⟨addr, tag, align⟩ := key_shape _ bound
    exact ⟨r, mem, addr, Word.isU64_ofBitVec64 _, l, u, inside, tag, align, Or.inl rfl⟩
  | some e =>
    obtain ⟨bound, diff⟩ := ok e rfl
    obtain ⟨r, mem, inside⟩ := lookup s e.1 bound
    obtain ⟨l, u⟩ := bounds s mem
    obtain ⟨addr, tag, align⟩ := key_shape _ bound
    obtain ⟨q, eq, _, old⟩ := BootChangeSource.read s mem addr align inside
    obtain rfl := encode_injective eq
    refine ⟨r, mem, addr, Word.isU64_ofBitVec64 _, l, u, inside, tag, align, Or.inr ⟨rfl, ?_⟩⟩
    intro same
    have out : Word.ofBitVec64 e.2 = r.value := same
    apply diff
    simpa only [Word.toBitVec64_ofBitVec64] using congrArg Word.toBitVec64 (old.trans out.symm)

/-- One borrowed interval per original slot. The RAM tags are already in the opening. -/
abbrev Advice (n : Nat) := ProvableVector WordIntervalRow n

/-- The opening is shared with the two target providers. -/
abbrev Input (n : Nat) := ProvablePair (Opening n) (Advice n)

variable {n : Nat}

/-- Each source read is wired to the tag of the corresponding checked edit. -/
@[expose] def queries {F : Type} (x : Input n F) : ProvableVector Origin n F :=
  Vector.ofFn fun i => (x.1[i.val].1.2.ram, x.2[i.val])

theorem eval_queries (env : Environment SP1Field) (x : Var (Input n) SP1Field) :
    eval env (queries x) = queries (eval env x) := by
  apply Vector.ext
  intro i hi
  rw [← getElem_eval_vector (α := Origin)]
  simp only [queries, Vector.getElem_ofFn, circuit_norm]
  rw [← getElem_eval_vector (α := Entry)]
  simp only [circuit_norm]

/-- Assert the same change predicate on each of the original slots. -/
@[expose] def circuit (n : Nat) : FormalAssertion SP1Field (Input n) :=
  FormalAssertion.all (List.ofFn fun i : Fin n =>
    row.contramap (fun x => (x.1[i.val], x.2[i.val])) (fun x => (x.1[i.val], x.2[i.val]))
      (fun _ _ => by simp only [circuit_norm, getElem_eval_vector (α := Entry)]))

theorem assumptions (x : Input n SP1Field) : (circuit n).Assumptions x := by
  simp only [circuit, FormalAssertion.all_assumptions, List.forall_mem_ofFn_iff]
  exact fun _ => trivial

theorem circuit_spec (x : Input n SP1Field) :
    (circuit n).Spec x ↔ ∀ i : Fin n, Spec x.1[i.val] x.2[i.val] := by
  simp only [circuit, FormalAssertion.all_spec, List.forall_mem_ofFn_iff]
  rfl

/-- An exact source ledger supplies old values. The local checks turn them into
canonical vacancies or genuine changed words throughout the 48-bit window. -/
theorem extract {s : MemorySnapshot} {x : Input n SP1Field} {weights : fields (bank s).length SP1Field}
    (fits : n < SP1Prime) (balanced : LogUpBalanced (ledger s weights (queries x)))
    (ok : (circuit n).Spec x) :
    ∃ slots : Vector (Option (MemLoc × BitVec 64)) n, x.1 = slots.map encodeSlot ∧
      ∀ e ∈ slots.toList.filterMap id, e.1.busAddress < 2^48 ∧ s.read e.1 ≠ e.2 := by
  have paid : ∀ i : Fin n, (x.1[i.val].1.2.ram, x.2[i.val]) ∈ bank s := by
    intro i
    apply covered s fits balanced
    rw [queries, Vector.toList_ofFn]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  choose fill eq valid using fun i : Fin n => sound (paid i) ((circuit_spec x).mp ok i)
  refine ⟨Vector.ofFn fill, ?_, ?_⟩
  · apply Vector.ext
    intro i hi
    rw [Vector.getElem_map, Vector.getElem_ofFn]
    exact eq ⟨i, hi⟩
  · intro e h
    obtain ⟨y, member, someEntry⟩ := List.mem_filterMap.mp h
    rw [Vector.toList_ofFn] at member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact valid i e someEntry

private instance (e : Entry SP1Field) (r : WordIntervalRow SP1Field) : Decidable (Spec e r) := by
  unfold Spec Word.isU64 Inside IsBool Changed
  infer_instance

private def matchesRow (s : MemorySnapshot) (e : Entry SP1Field) (i : Fin (bank s).length) : Bool :=
  decide ((bank s)[i].1 = e.1.2.ram ∧ Spec e (bank s)[i].2)

/-- Read a suitable interval when possible. The fallback makes the advice total
on malformed openings, which must still pass the original circuit and ledgers. -/
def index (s : MemorySnapshot) (e : Entry SP1Field) : Fin (bank s).length :=
  ((List.finRange _).find? (matchesRow s e)).getD ⟨0, bank_pos s⟩

private theorem index_ok (s : MemorySnapshot) (x : Option (MemLoc × BitVec 64)) (ok : Valid s x) :
    let e := encodeSlot (p := SP1Prime) x
    let q := (bank s)[index s e]
    q.1 = e.1.2.ram ∧ Spec e q.2 := by
  let e := encodeSlot (p := SP1Prime) x
  suffices matchesRow s e (index s e) = true from of_decide_eq_true this
  unfold index
  cases found : (List.finRange _).find? (matchesRow s e) with
  | some i => exact List.find?_some found
  | none =>
    obtain ⟨r, mem, spec⟩ := complete s x ok
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    exact False.elim (List.find?_eq_none.mp found ⟨i, hi⟩ (by simp) (by
      simp only [matchesRow, Fin.getElem_fin, eq, decide_eq_true_eq]
      exact ⟨rfl, spec⟩))

/-- Source intervals and exact read counts are determined by the original edit slots. -/
def supply (s : MemorySnapshot) (words : Opening n SP1Field) :
    Advice n SP1Field × fields (bank s).length SP1Field :=
  let is := words.map (index s)
  (is.map (fun i => (bank s)[i].2), weights s is.toList)

/-- This construction needs no upper bound on the number of reads. -/
theorem supply_valid {s : MemorySnapshot} {slots : Vector (Option (MemLoc × BitVec 64)) n}
    (valid : ∀ e ∈ slots.toList.filterMap id, e.1.busAddress < 2^48 ∧ s.read e.1 ≠ e.2) :
    let words := slots.map (encodeSlot (p := SP1Prime))
    let a := supply s words
    LogUpBalanced (ledger s a.2 (queries (words, a.1))) ∧ (circuit n).Spec (words, a.1) := by
  have each (i : Fin n) : Valid s slots[i.val] := by
    intro e h
    exact valid _ (List.mem_filterMap.mpr ⟨_, Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt), h⟩)
  constructor
  · apply fund
    rw [← Vector.toList_map]
    apply congrArg Vector.toList
    apply Vector.ext
    intro i hi
    simp only [supply, queries, Vector.getElem_map, Vector.getElem_ofFn]
    exact Prod.ext (index_ok s _ (each ⟨i, hi⟩)).1 rfl
  · apply (circuit_spec _).mpr
    intro i
    simp only [supply, Vector.getElem_map]
    exact (index_ok s _ (each i)).2

end SP1Clean.Export.BootChangeRows
