module

public import SP1Clean.Export.BootRamShape
import SP1Clean.Math.WordEquality
public import ToClean.Gadgets.TablePadding

/-! # From checked neighboring rows to a maximal partition

The virtual successor closes the RAM window even at full capacity. The
virtual predecessor carries no authentic byte and fixes the first address.
Every slot after the eligible prefix is canonical zero padding.
-/

public section

open Clean

namespace SP1Clean.Export.BootRamShape
open Circuit Semantics PrivateRamByte

private def prior : Option (BitVec 8) → SP1Field
  | none => 256
  | some b => b.toNat

private theorem value_eq (prev : Option (BitVec 8)) (b : BitVec 8) :
    prior prev = (b.toNat : SP1Field) ↔ prev = some b := by
  have small (b : BitVec 8) : b.toNat < SP1Prime := b.isLt.trans (by decide)
  constructor
  · intro h
    have eq := congrArg ZMod.val h
    cases prev with
    | none =>
      rw [prior, show (256 : SP1Field).val = 256 by decide, ZMod.val_natCast_of_lt (small _)] at eq
      have := b.isLt
      omega
    | some x =>
      rw [prior, ZMod.val_natCast_of_lt (small _), ZMod.val_natCast_of_lt (small _)] at eq
      exact congrArg some (BitVec.eq_of_toNat_eq eq)
  · rintro rfl
    rfl

private def Header (a : Mark SP1Field) (lo : Nat) (prev : Option (BitVec 8)) : Prop :=
  a.1 = 1 ∧ a.2.upper.isU64 ∧ a.2.upper.toNat = lo ∧ a.2.value = prior prev

private theorem header_active {r : MemoryInterval} (bound : r.upper < 2^64) :
    Header (active r) r.upper (some r.value) :=
  ⟨rfl, Word.isU64_ofBitVec64 _, endpoint_toNat _ bound, rfl⟩

private theorem decode_word (w : Word SP1Field) (ok : w.isU64) :
    w = pointWord w.toNat := by
  apply Word.eq_of_toNat_eq ok (Word.isU64_ofBitVec64 _)
  exact (endpoint_toNat w.toNat (by rw [← Word.toBitVec64_toNat ok]; exact BitVec.isLt _)).symm

private theorem decode (e : Mark SP1Field) (on : e.1 = 1) (proper : Proper e) :
    ∃ r, e = active r ∧ r.lower = Word.toNat e.2.lower ∧ r.upper = Word.toNat e.2.upper := by
  obtain ⟨l, u, _, b, _⟩ := proper
  refine ⟨⟨e.2.lower.toNat, e.2.upper.toNat, BitVec.ofNat 8 e.2.value.val⟩, ?_, rfl, rfl⟩
  have byte : e.2.value = ((BitVec.ofNat 8 e.2.value.val).toNat : SP1Field) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b, ZMod.natCast_zmod_val]
  have pair := congrArg₂ (fun x y => MemoryIntervalRow.mk x y e.2.value) (decode_word _ l) (decode_word _ u)
  exact Prod.ext on (pair.trans (congrArg (MemoryIntervalRow.mk _ _) byte))

variable {a : Mark SP1Field} {lo : Nat} {prev : Option (BitVec 8)}

private theorem real_iff (head : Header a lo prev) (e : Mark SP1Field) (on : e.1 = 1) :
    Proper e ∧ Link a e ↔
    ∃ r, e = active r ∧ r.lower = lo ∧ lo < r.upper ∧ prev ≠ some r.value ∧ r.upper < 2^64 := by
  obtain ⟨_, valid, pos, before⟩ := head
  constructor
  · rintro ⟨ok, touch, changed, _⟩
    obtain ⟨r, enc, lower, upper⟩ := decode e on ok
    obtain ⟨l, u, le, _, strict, _⟩ := ok
    have nz : e.1 ≠ 0 := by rw [on]; exact one_ne_zero
    have start : Word.toNat e.2.lower = lo := (congrArg Word.toNat (touch nz)).symm.trans pos
    refine ⟨r, enc, lower.trans start, ?_, ?_, ?_⟩
    · rw [upper, ← start]
      exact lt_of_le_of_ne le (fun eq => strict nz (Word.eq_of_toNat_eq l u eq))
    · intro same
      apply changed nz
      rw [enc, before]
      exact (value_eq _ _).mpr same
    · rw [upper, ← Word.toBitVec64_toNat u]
      exact BitVec.isLt _
  · rintro ⟨r, rfl, lower, lt, change, bound⟩
    obtain ⟨l, u⟩ := r.encode_endpoints (p := SP1Prime) (by omega) bound
    rw [lower] at l
    have left := Word.isU64_ofBitVec64 (p := SP1Prime) (BitVec.ofNat 64 r.lower)
    have right := Word.isU64_ofBitVec64 (p := SP1Prime) (BitVec.ofNat 64 r.upper)
    refine ⟨⟨left, right, l.le.trans (lt.le.trans u.ge), ?_, ?_, fun h => (h rfl).elim⟩,
      fun _ => Word.eq_of_toNat_eq valid left (pos.trans l.symm), ?_, fun _ h => (h rfl).elim⟩
    · change (r.value.toNat : SP1Field).val < 256
      rw [ZMod.val_natCast_of_lt (r.value.isLt.trans (by decide))]
      exact r.value.isLt
    · exact fun _ eq => lt.ne (l.symm.trans ((congrArg Word.toNat eq).trans u))
    · intro _ eq
      rw [before] at eq
      exact change ((value_eq _ _).mp eq)

private theorem stop_iff (head : Header a lo prev) : Link a blank ↔ lo = 2^48 := by
  obtain ⟨on, word, address, _⟩ := head
  have endpt := endpoint_toNat (p := SP1Prime) (2^48) (by decide)
  constructor
  · intro ok
    have eq := ok.2.2 (by rw [on]; exact one_ne_zero) zero_ne_one
    exact address.symm.trans ((congrArg Word.toNat eq).trans endpt)
  · intro h
    exact ⟨fun off => (off rfl).elim, fun off => (off rfl).elim, fun _ _ =>
      Word.eq_of_toNat_eq word (Word.isU64_ofBitVec64 _) (address.trans (h.trans endpt.symm))⟩

private def Chain (a : Mark SP1Field) : List (Mark SP1Field) → Prop
  | [] => Link a blank
  | e :: es => (Proper e ∧ Link a e) ∧ Chain e es

private theorem padding (n : Nat) : Chain blank (List.replicate n blank) := by
  have linkOff : Link blank blank :=
    ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun h => (h rfl).elim⟩
  induction n with
  | zero => exact linkOff
  | succ n ih =>
    have ok : Proper blank := ⟨Word.isU64_ofBitVec64 _, Word.isU64_ofBitVec64 _, le_rfl,
      by change (0 : SP1Field).val < 256; decide, fun h => (h rfl).elim, fun _ => rfl⟩
    rw [List.replicate_succ, Chain]
    exact ⟨⟨ok, linkOff⟩, ih⟩

private theorem off_iff (a : Mark SP1Field) {k : Nat} {es : List (Mark SP1Field)}
    (off : es.map Prod.fst = List.replicate k 0) :
    Chain a es ↔ Link a blank ∧ es = List.replicate k blank := by
  induction es generalizing a k with
  | nil =>
    cases k <;> simp [List.replicate_succ] at off
    exact iff_of_eq (by simp [Chain])
  | cons e es ih =>
    cases k with
    | zero => simp at off
    | succ k =>
      rw [List.map_cons, List.replicate_succ, List.cons.injEq] at off
      rw [Chain, List.replicate_succ, List.cons.injEq]
      constructor
      · rintro ⟨⟨proper, adjacent⟩, tail⟩
        have b : e = blank := Prod.ext off.1 (proper.2.2.2.2.2 (by rw [off.1]; exact zero_ne_one))
        exact ⟨b ▸ adjacent, b, ((ih e off.2).mp tail).2⟩
      · rintro ⟨adjacent, rfl, rfl⟩
        have pad := padding (k+1)
        rw [List.replicate_succ, Chain] at pad
        exact ⟨⟨pad.1.1, adjacent⟩, pad.2⟩

private theorem chain_iff (head : Header a lo prev) {n k : Nat} {es : List (Mark SP1Field)}
    (tags : es.map Prod.fst = List.replicate n 1 ++ List.replicate k 0) :
    Chain a es ↔ ∃ rs : List MemoryInterval, MemoryInterval.Partition (2^48) lo prev rs ∧
      rs.length = n ∧ es = rs.map active ++ List.replicate k blank := by
  induction n generalizing es lo prev a with
  | zero =>
    rw [List.replicate_zero, List.nil_append] at tags
    rw [off_iff a tags, stop_iff head]
    constructor
    · rintro ⟨last, pad⟩
      exact ⟨[], last, rfl, pad⟩
    · rintro ⟨rs, part, len, pad⟩
      obtain rfl := List.eq_nil_of_length_eq_zero len
      exact ⟨part, pad⟩
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append] at tags
    cases es with
    | nil => simp at tags
    | cons e es =>
      rw [List.map_cons, List.cons.injEq] at tags
      rw [Chain, real_iff head e tags.1]
      constructor
      · rintro ⟨⟨r, rfl, lower, lt, changed, bound⟩, chain⟩
        obtain ⟨rs, tail, len, pad⟩ := (ih (header_active bound) tags.2).mp chain
        exact ⟨r :: rs, ⟨lower, lt, changed, tail⟩, congrArg Nat.succ len, congrArg (active r :: ·) pad⟩
      · rintro ⟨_ | ⟨r, rs⟩, part, len, pad⟩
        · simp at len
        obtain ⟨lower, lt, changed, tail⟩ := part
        have bound : r.upper < 2^64 := tail.le.trans_lt (by decide)
        rw [List.map_cons, List.cons_append, List.cons.injEq] at pad
        rw [pad.1]
        exact ⟨⟨r, rfl, lower, lt, changed, bound⟩,
          (ih (header_active bound) tags.2).mpr ⟨rs, tail, Nat.succ.inj len, pad.2⟩⟩

variable {m : Nat}

/-- The full padded interval vector, with the physical occupancy mask. -/
abbrev Input (m : Nat) := ProvablePair (fields m) (ProvableVector Mark m)

private def neighbors {R : Type} (a b : Mark R) (es : Vector (Mark R) m) (i : Fin (m+1)) : Mark R × Mark R :=
  ((a :: es.toList)[i.val]'(by simpa using i.isLt), (es.toList ++ [b])[i.val]'(by simpa using i.isLt))

private theorem eval_neighbors (env : Environment SP1Field) (x : Var (Input m) SP1Field) (i : Fin (m+1)) :
    eval env (neighbors (const (M := Mark) first) (const (M := Mark) blank) x.2 i) =
      neighbors first blank (eval env x).2 i := by
  have step (a b : Var Mark SP1Field) : eval env (a, b) = (eval env a, eval env b) := by
    simp only [circuit_norm]
  have projected : (eval env x).2 = x.2.map (eval env) := by
    rw [← eval_vector (α := Mark)]
    simp only [circuit_norm]
  unfold neighbors
  rw [step, projected]
  simp only [Vector.toList_map]
  congr 1
  · rw [← List.getElem_map (f := (eval env : Var Mark SP1Field → Mark SP1Field))]
    simp only [List.map_cons, ProvableType.Clean.eval_const]
    simp [i.isLt]
  · rw [← List.getElem_map (f := (eval env : Var Mark SP1Field → Mark SP1Field))]
    simp only [List.map_append, List.map_cons, List.map_nil, ProvableType.Clean.eval_const]
    simp [i.isLt]

private def masks {R : Type} (x : Input m R) : Gadgets.TablePadding.Masks m R := (x.1, x.2.map Prod.fst)

private theorem eval_masks (env : Environment SP1Field) (x : Var (Input m) SP1Field) :
    eval env (masks x) = masks (eval env x) := by
  simp only [masks, circuit_norm]
  congr 1
  ext i hi
  simp only [Vector.getElem_map, circuit_norm]
  rw [← getElem_eval_vector (α := Mark)]
  simp only [circuit_norm]

/-- One public circuit, parameterized only by capacity. Every neighbor
is checked, including the last interval when the bank has no padding. -/
def circuit (m : Nat) : FormalAssertion SP1Field (Input m) :=
  ((Gadgets.TablePadding.circuit m).contramap masks masks eval_masks).conjunction
    ((FormalAssertion.all (List.ofFn fun i : Fin m =>
      row.contramap (J := Input m) (fun x => x.2[i.val]) (fun x => x.2[i.val])
        (fun _ _ => by simp only [circuit_norm, getElem_eval_vector (α := Mark)]))).conjunction
      (FormalAssertion.all (List.ofFn fun i : Fin (m+1) =>
        link.contramap (fun x => neighbors (const (M := Mark) first) (const (M := Mark) blank) x.2 i)
          (fun x => neighbors first blank x.2 i) (fun env x => eval_neighbors env x i))))

theorem assumptions (x : Input m SP1Field) : (circuit m).Assumptions x := by
  refine ⟨Gadgets.TablePadding.assumptions _, ?_, ?_⟩
  all_goals
    rw [FormalAssertion.all_assumptions, List.forall_mem_ofFn_iff]
    exact fun _ => trivial

private theorem pointwise (a : Mark SP1Field) (es : List (Mark SP1Field)) :
    Chain a es ↔ (∀ e ∈ es, Proper e) ∧
      ∀ z ∈ (a :: es).zip (es ++ [blank]), Link z.1 z.2 := by
  induction es generalizing a with
  | nil => simp [Chain]
  | cons e es ih =>
    simp only [Chain, ih, List.forall_mem_cons, List.cons_append, List.zip_cons_cons]
    tauto

private theorem circuit_chain (x : Input m SP1Field) :
    (circuit m).Spec x ↔ (Gadgets.TablePadding.circuit m).Spec (masks x) ∧ Chain first x.2.toList := by
  simp only [circuit, FormalAssertion.conjunction, FormalAssertion.all_spec, List.forall_mem_ofFn_iff,
    FormalAssertion.contramap, pointwise]
  apply and_congr_right
  intro _
  apply and_congr
  · simp only [List.forall_mem_iff_getElem, Vector.length_toList, Vector.getElem_toList]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩
  · simp only [List.forall_mem_iff_getElem, List.length_zip, List.length_cons, List.length_append,
      Vector.length_toList, List.length_nil, Nat.zero_add, min_self, List.getElem_zip]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩

private theorem flags (x : Input m SP1Field) {n : Nat} (fit : n ≤ m) :
    (∀ i : Fin m, (masks x).2[i.val] = if i.val < n then 1 else 0) ↔
      x.2.toList.map Prod.fst = List.replicate n 1 ++ List.replicate (m-n) 0 := by
  have sizes : (List.replicate n (1 : SP1Field) ++ List.replicate (m-n) 0).length = m := by
    simp [Nat.add_sub_of_le fit]
  have slot (i : Fin m) :
      (List.replicate n (1 : SP1Field) ++ List.replicate (m-n) 0)[i.val]'(by rw [sizes]; exact i.isLt) =
      if i.val < n then 1 else 0 := by
    split
    · rw [List.getElem_append_left (by simpa), List.getElem_replicate]
    · rw [List.getElem_append_right (by rw [List.length_replicate]; omega), List.getElem_replicate]
  constructor
  · intro live
    apply List.ext_getElem
    · rw [sizes, List.length_map, Vector.length_toList]
    · intro i _ hi
      have lt : i < m := sizes ▸ hi
      rw [List.getElem_map, Vector.getElem_toList, slot ⟨i, lt⟩]
      simpa only [masks, Vector.getElem_map] using live ⟨i, lt⟩
  · intro eq i
    have same := congrArg (fun xs : List SP1Field => xs[i.val]?) eq
    rw [List.getElem?_eq_getElem (by simp), List.getElem_map, Vector.getElem_toList,
      List.getElem?_eq_getElem (by rw [sizes]; exact i.isLt), Option.some.injEq, slot i] at same
    simpa only [masks, Vector.getElem_map] using same

/-- The circuit enforces a complete maximal interval partition, followed by
exactly the required padding and enough zero rows to fill the public capacity. -/
theorem circuit_spec (x : Input m SP1Field) :
    (circuit m).Spec x ↔ ∃ rs : List MemoryInterval, MemoryInterval.Partition (2^48) 0 none rs ∧
      rs.length ≤ m ∧ 2 ^ Nat.clog 2 rs.length ≤ m ∧
      (∀ i : Fin m, x.1[i.val] = if i.val < 2 ^ Nat.clog 2 rs.length then 1 else 0) ∧
      x.2.toList = rs.map active ++ List.replicate (m-rs.length) blank := by
  have head : Header first 0 none :=
    ⟨rfl, Word.isU64_ofBitVec64 _, endpoint_toNat _ (by decide), rfl⟩
  rw [circuit_chain, Gadgets.TablePadding.circuit_spec]
  constructor
  · rintro ⟨⟨n, fit, live, padded, occupied⟩, shape⟩
    obtain ⟨rs, part, rfl, pad⟩ := (chain_iff head ((flags x fit).mp live)).mp shape
    exact ⟨rs, part, fit, padded, occupied, pad⟩
  · rintro ⟨rs, part, fit, padded, occupied, pad⟩
    have tags : x.2.toList.map Prod.fst = List.replicate rs.length 1 ++ List.replicate (m-rs.length) 0 := by
      rw [pad, List.map_append, List.map_replicate, List.map_map]
      simp [active, blank, Function.comp_def, List.map_const']
    exact ⟨⟨_, fit, (flags x fit).mpr tags, padded, occupied⟩,
      (chain_iff head tags).mpr ⟨rs, part, rfl, pad⟩⟩

end SP1Clean.Export.BootRamShape
