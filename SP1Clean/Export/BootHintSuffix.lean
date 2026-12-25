module

public import SP1Clean.Export.BootHintShape
public import SP1Clean.Native.Operations.HintOccupancySource
public import ToClean.Air.StaticProviderCells

/-! # Suffix receipts from the checked incoming node bank

Pointer zero denotes the empty suffix. Pointer `j+1` prepends node `j` to
the suffix at `j`. One address addition per slot accumulates unpadded byte
lengths in pointer order. The shared node bank supplies both eligibility
and length. Its tape offsets run in the opposite direction.
-/

public section

open Clean

namespace SP1Clean.Export.BootHintSuffix
open Air.Flat Circuit Gadgets Semantics Semantics.HintQueue HintNodeOccupancy BootHintShape

variable {m q width : Nat}

/-- Shift real nodes by one to include the empty root. The index can also be
the first slot beyond the suffix capacity, to detect a truncated inventory. -/
@[expose] def tag (bank : Bank m) : Nat → SP1Field
  | 0 => 1
  | j+1 => if h : j < m then bank.tags[j] else 0

/-- A node beyond the bank contributes zero bytes. -/
@[expose] def increment (bank : Bank m) (j : Nat) : fields 3 SP1Field :=
  if h : j < m then bank.spans[j].bytes else Address.ofNat 0

/-- Gate the previous total so the first padding row resets the sum to zero. -/
@[expose] def step (bank : Bank m) (bytes : Vector (fields 3 SP1Field) q) : Fin q → AddressSum.Inputs SP1Field
  | ⟨0, h⟩ => ⟨Address.ofNat 0, Address.ofNat 0, bytes[0]'h⟩
  | ⟨j+1, h⟩ => ⟨(bytes[j]'(Nat.lt_of_succ_lt h)).map (tag bank (j+1) * ·),
      increment bank j, bytes[j+1]'h⟩

/-- Pointer and node count coincide at every real root, including zero. -/
@[expose] def entry (bank : Bank m) (bytes : Vector (fields 3 SP1Field) q) (i : Fin q) :
    StaticTable.Entry Receipt SP1Field :=
  let bit := tag bank i.val
  let ptr := (Address.ofNat (p := SP1Prime) i.val).map (bit * ·)
  ⟨⟨ptr, ⟨ptr, bytes[i.val]⟩⟩, bit⟩

/-- The suffix capacity is independent of the public capacity of the node bank. -/
@[expose] def Valid (add : AddressSum.Inputs SP1Field → Prop) (bank : Bank m) (flags : Vector SP1Field q)
    (bytes : Vector (fields 3 SP1Field) q) : Prop :=
  (tag bank q = 0 ∧
    TablePadding.Equations (flags, Vector.ofFn fun i => tag bank i.val)) ∧
  ∀ i : Fin q, add (step bank bytes i)

/-- Supply one byte total and the original provider multiplicity at each slot. -/
@[expose] def Installed (add : AddressSum.Inputs SP1Field → Prop) (bank : Bank m) (q : Nat)
    (flags : List SP1Field) (rows : List (Array SP1Field)) : Prop :=
  ∃ (bits : Vector SP1Field q) (bytes : Vector (fields 3 SP1Field) q), ∃ counts, bits.toList = flags ∧
    Valid add bank bits bytes ∧ StaticTable.Wired bits (entry bank bytes) counts rows

variable {ns : List Nat} {nodeFlags : Vector SP1Field m} {bank : Bank m}

private theorem tag_at (ok : Canonical ns nodeFlags bank) (i : Nat) :
    tag bank i = if i < ns.length + 1 then 1 else 0 := by
  cases i with
  | zero => simp [tag]
  | succ j =>
    change (if h : j < m then bank.tags[j] else 0) = if j.succ < ns.length.succ then 1 else 0
    simp only [Nat.succ_lt_succ_iff]
    by_cases h : j < m
    · rw [dite_eq_left h]
      exact ok.2.1 ⟨j, h⟩
    · have outside : ¬ j < ns.length := fun hj => h (hj.trans_le ok.1)
      rw [dite_eq_right h, ite_eq_right outside]

private theorem shape_iff (ok : Canonical ns nodeFlags bank) (flags : Vector SP1Field q) :
    (tag bank q = 0 ∧ TablePadding.Equations (flags, Vector.ofFn fun i => tag bank i.val)) ↔
      2 ^ Nat.clog 2 (ns.length + 1) ≤ q ∧
        ∀ i : Fin q, flags[i.val] = if i.val < 2 ^ Nat.clog 2 (ns.length + 1) then 1 else 0 := by
  let tags := Vector.ofFn fun i : Fin q => tag bank i.val
  have real (i : Fin q) : tags[i.val] = if i.val < ns.length + 1 then 1 else 0 := by
    simp only [tags, Vector.getElem_ofFn]
    exact tag_at ok _
  rw [TablePadding.equations_spec]
  constructor
  · rintro ⟨stop, k, fit, bits, room, mask⟩
    have full : ns.length + 1 ≤ q := by
      by_contra! short
      rw [tag_at ok, ite_eq_left short] at stop
      exact one_ne_zero stop
    have same := (PrefixMask.count_eq tags fit bits).symm.trans (PrefixMask.count_eq tags full real)
    subst k
    exact ⟨room, mask⟩
  · rintro ⟨room, mask⟩
    have full : ns.length + 1 ≤ q := (Nat.le_pow_clog (by decide : 1 < 2) _).trans room
    exact ⟨by rw [tag_at ok, ite_eq_right (Nat.not_lt.mpr full)], _, full, real, room, mask⟩

private theorem off (x : fields 3 SP1Field) : x.map ((0 : SP1Field) * ·) = Address.ofNat 0 := by
  rw [Address.ofNat_zero]
  ext i hi
  simp

/-- Deterministic cumulative byte counts for the authenticated node lengths. -/
def offsets (ns : List Nat) (q : Nat) : Vector (fields 3 SP1Field) q :=
  Vector.ofFn fun i =>
    if i.val ≤ ns.length then Address.ofNat (ns.reverse.take i.val).sum else Address.ofNat 0

private theorem checked (ok : Canonical ns nodeFlags bank) (small : ns.sum < 2^48) (q : Nat) :
    ∀ i : Fin q, AddressSum.Spec (step bank (offsets ns q) i) := by
  rintro ⟨i, inside⟩
  cases i with
  | zero =>
    simp only [step, offsets, Vector.getElem_ofFn, Nat.zero_le, ↓reduceIte, List.take_zero, List.sum_nil]
    exact AddressSum.spec_ofNat 0 0 (by decide)
  | succ j =>
    by_cases live : j < ns.length
    · have here := live.trans_le ok.1
      have index : j < ns.reverse.length := by simpa using live
      have len : increment bank j = Address.ofNat ns.reverse[j] := by
        rw [increment, dite_eq_left here]
        exact length_at ok ⟨j, here⟩ live
      have bound : (ns.reverse.take j).sum + ns.reverse[j] < 2^48 := by
        have split := congrArg (fun ks : List Nat => ks.sum) (List.take_append_drop (j+1) ns.reverse)
        simp only [List.take_succ_eq_append_getElem index, List.sum_append, List.sum_cons,
          List.sum_nil, Nat.add_zero, List.sum_reverse] at split
        omega
      simp only [step, offsets, Vector.getElem_ofFn, tag_at ok, ite_eq_left (Nat.succ_lt_succ live),
        ite_eq_left live.le, ite_eq_left (show j+1 ≤ ns.length from live), one_mul, Vector.map_id', len,
        List.take_succ_eq_append_getElem index, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact AddressSum.spec_ofNat _ _ bound
    · have len : increment bank j = Address.ofNat 0 := by
        unfold increment
        split
        next h => exact congrArg BootHintSpans.Span.bytes (blank_at ok ⟨j, h⟩ (Nat.le_of_not_lt live))
        rfl
      have dead : ¬ j+1 < ns.length+1 := by omega
      simp only [step, offsets, Vector.getElem_ofFn, tag_at ok, ite_eq_right dead, off, len,
        ite_eq_right (show ¬ j+1 ≤ ns.length from live)]
      exact AddressSum.spec_ofNat 0 0 (by decide)

private theorem unique {xs ys : Vector (fields 3 SP1Field) q}
    (left : ∀ i, AddressSum.Spec (step bank xs i)) (right : ∀ i, AddressSum.Spec (step bank ys i)) :
    xs = ys := by
  have same {a b c d : fields 3 SP1Field} (x : AddressSum.Spec ⟨a,b,c⟩) (y : AddressSum.Spec ⟨a,b,d⟩) :
      c = d := by
    have eq : Address.toNat c = Address.toNat d := x.2.2.2.trans y.2.2.2.symm
    exact (Address.ofNat_toNat x.2.2.1).symm.trans
      ((congrArg (Address.ofNat (p := SP1Prime)) eq).trans (Address.ofNat_toNat y.2.2.1))
  apply Vector.ext
  intro j hj
  induction j with
  | zero => exact same (left ⟨0, hj⟩) (right ⟨0, hj⟩)
  | succ j ih =>
    have next := right ⟨j+1, hj⟩
    rw [step, ← ih (Nat.lt_of_succ_lt hj)] at next
    exact same (left ⟨j+1, hj⟩) next

/-- The local adder fixes all suffix columns, including disabled positions. -/
theorem offsets_eq (ok : Canonical ns nodeFlags bank) (small : ns.sum < 2^48)
    {flags : Vector SP1Field q} {bytes : Vector (fields 3 SP1Field) q}
    (valid : Valid AddressSum.Spec bank flags bytes) : offsets ns q = bytes :=
  unique (checked ok small q) valid.2

private abbrev table (xs : List Bytes) := HintNodeOccupancy.sourceTable (p := SP1Prime) xs

private theorem length_table (xs : List Bytes) (fit : SourceEncodable xs) :
    (table xs).length = xs.length + 1 := by
  simp [table, HintNodeOccupancy.sourceTable, StaticTable.ofRows, sourceRows_eq_suffixes fit]

private theorem native (xs : List Bytes) (fit : SourceEncodable xs) (i : Fin (table xs).length) :
    (table xs).row i = Receipt.encode i.val (Occupancy.ofHints (suffixAt xs i.val)) := by
  unfold table HintNodeOccupancy.sourceTable at i ⊢
  change (HintNodeOccupancy.sourceRows (p := SP1Prime) xs)[i.val]'(i.isLt) = _
  simp only [sourceRows_eq_suffixes fit, List.getElem_ofFn]

private theorem fresh (xs : List Bytes) (fit : SourceEncodable xs) (i j : Fin (table xs).length)
    (prior : j.val < i.val) : (table xs).row j ≠ (table xs).row i := by
  intro eq
  rw [native xs fit, native xs fit] at eq
  have small (k : Fin (table xs).length) : k.val < 2^48 := by
    have inside := k.isLt.trans_le (length_table xs fit).le
    exact (Nat.le_of_lt_succ inside).trans_lt fit.1
  have ptr := congrArg (fun r => Address.toNat r.pointer) eq
  simp only [Receipt.encode, Address.toNat_ofNat _ (small j), Address.toNat_ofNat _ (small i)] at ptr
  exact prior.ne ptr

private theorem at_index (xs : List Bytes) (fit : SourceEncodable xs)
    (ok : Canonical (xs.map List.length) nodeFlags bank) (i : Fin q) :
    entry bank (offsets (xs.map List.length) q) i = (table xs).fixedEntry i.val := by
  have bit := tag_at ok i.val
  rw [List.length_map] at bit
  by_cases live : i.val < xs.length + 1
  · have index : i.val < (table xs).length := by rwa [length_table xs fit]
    have le := Nat.le_of_lt_succ live
    rw [(table xs).fixedEntry_of_fresh ⟨_, index⟩ (fresh xs fit _), native xs fit, entry, bit, ite_eq_left live]
    simp only [one_mul, Vector.map_id', offsets, Vector.getElem_ofFn, List.length_map, ite_eq_left le,
      Receipt.encode, Totals.encode, Occupancy.ofHints, suffixAt, List.length_reverse,
      List.length_take, Nat.min_eq_left le, List.map_reverse, List.sum_reverse, List.map_take]
  · have outside : ¬ i.val < (table xs).length := by rwa [length_table xs fit]
    have zero : Receipt.mk (Address.ofNat (p := SP1Prime) 0) ⟨Address.ofNat 0, Address.ofNat 0⟩ =
        fromElements (M := Receipt) (Vector.replicate (size Receipt) 0) := by
      apply ProvableType.toElements_inj_iff.mp
      rw [ProvableType.toElements_fromElements]
      decide +kernel
    rw [StaticTable.fixedEntry, dite_eq_right outside, entry, bit, ite_eq_right live]
    simp only [off, offsets, Vector.getElem_ofFn, List.length_map,
      ite_eq_right (show ¬ i.val ≤ xs.length by omega)]
    exact congrArg (fun r => StaticTable.Entry.mk r (0 : SP1Field)) zero

/-- The checked node bank determines every fixed suffix cell. The physical
provider's counts remain free, including for unused roots and padding. -/
theorem installed_iff (xs : List Bytes) (fit : ByteChunks.cost xs < 2^48)
    (ok : Canonical (xs.map List.length) nodeFlags bank)
    (input : TableSlots.Input width q SP1Field) (mask : (PrefixMask.circuit q).Spec input.1) :
    Installed AddressSum.Spec bank q input.1.toList (input.2.toList.map Vector.toArray) ↔
      WitnessGeneration.Fits (HintNodeOccupancy.source xs) ((TableSlots.opened input).map Vector.toArray) := by
  have enc : SourceEncodable xs := ⟨(Nat.le_add_right _ _).trans_lt fit, (Nat.le_add_left _ _).trans_lt fit⟩
  have sums := checked ok enc.2 q
  have shape : (∃ bytes, Valid AddressSum.Spec bank input.1 bytes) ↔
      (table xs).height ≤ q ∧
        ∀ i : Fin q, input.1[i.val] = if i.val < (table xs).height then 1 else 0 := by
    have padded := shape_iff ok input.1
    rw [List.length_map] at padded
    rw [StaticTable.height, length_table xs enc, ← padded]
    exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨_, h, sums⟩⟩
  have cells (bytes : Vector (fields 3 SP1Field) q) (h : Valid AddressSum.Spec bank input.1 bytes)
      (i : Fin q) (_ : i.val < (table xs).height) : entry bank bytes i = (table xs).fixedEntry i.val := by
    rw [unique h.2 sums]
    exact at_index xs enc ok i
  erw [HintNodeOccupancy.source, StaticTable.payload_fits_iff,
    ← (table xs).wired_opened_iff input mask _ (entry bank) shape cells]
  constructor
  · rintro ⟨flags, bytes, cs, eq, valid, wired⟩
    have same := Vector.toList_inj.mp eq
    subst flags
    exact ⟨bytes, cs, valid, wired⟩
  · rintro ⟨bytes, cs, valid, wired⟩
    exact ⟨_, bytes, cs, rfl, valid, wired⟩

end SP1Clean.Export.BootHintSuffix
