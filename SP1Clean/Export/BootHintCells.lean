module

public import SP1Clean.Export.BootHintShape
public import SP1Clean.Native.Operations.HintQueueSource
public import ToClean.Air.StaticProviderCells

/-! # Wiring the node provider from bounded offsets

The physical pointer and predecessor columns depend only on the row index
and the eligibility bit. The length comes from the marker scan. All three
fields are constrained even for nodes that are never read.
-/

public section

open Clean

namespace SP1Clean.Export.BootHintCells

open Air.Flat Circuit Gadgets Semantics Semantics.HintQueue
open BootHintSpans BootHintShape

variable {m n width : Nat}

/-- The two pointers are public constants gated by the real-node mask. -/
@[expose] def entry (bank : Bank m) (i : Fin m) : StaticTable.Entry NodeRecord SP1Field :=
  let bit := bank.tags[i.val]
  ⟨⟨(Address.ofNat (i.val+1)).map (bit * ·), (Address.ofNat i.val).map (bit * ·),
    Address.asWord bank.spans[i.val].bytes⟩, bit⟩

private abbrev table (xs : List Bytes) := sourceTable (p := SP1Prime) xs

private theorem length_table (xs : List Bytes) (fit : xs.length < 2^48) :
    (table xs).length = xs.length := by
  simp only [table, sourceTable, StaticTable.ofRows, sourceRows, ite_eq_left fit,
    List.length_ofFn, ofList_size]

private theorem native (xs : List Bytes) (fit : xs.length < 2^48) (j : Fin (table xs).length) :
    (table xs).row j = NodeRecord.encode (j.val + 1)
      ⟨xs.reverse[j.val]'(by rw [List.length_reverse, ← length_table xs fit]; exact j.isLt), j.val⟩ := by
  have inside : j.val < xs.reverse.length := by
    rw [List.length_reverse, ← length_table xs fit]
    exact j.isLt
  have index : j.val < (ofList xs).1.size := by
    rw [ofList_size, ← List.length_reverse]; exact inside
  have read := node?_prepend_at #[] 0 xs (List.getElem?_eq_getElem inside)
  have get : node? (ofList xs).1 (j.val+1) = some (ofList xs).1[j.val] := Array.getElem?_eq_getElem index
  have same : (ofList xs).1[j.val] = ⟨xs.reverse[j.val], j.val⟩ := by
    apply Option.some.inj
    rw [← get]
    have tail : (if j.val = 0 then 0 else j.val) = j.val := by split <;> omega
    simpa only [Array.size_empty, Nat.zero_add, ofList, tail] using read
  unfold table sourceTable at j ⊢
  change (sourceRows xs)[j.val]'(show j.val < (sourceRows xs).length from by
    simpa only [sourceRows, ite_eq_left fit, List.length_ofFn] using index) = _
  simp only [sourceRows, ite_eq_left fit, List.getElem_ofFn, same]

private theorem fresh (xs : List Bytes) (fit : xs.length < 2^48) (i j : Fin (table xs).length)
    (prior : j.val < i.val) : (table xs).row j ≠ (table xs).row i := by
  intro eq
  rw [native xs fit, native xs fit] at eq
  have small (k : Fin (table xs).length) : k.val + 1 < 2^48 :=
    Nat.lt_of_le_of_lt (Nat.le_trans k.isLt (length_table xs fit).le) fit
  have ptr := congrArg (fun r => Address.toNat r.pointer) eq
  simp only [NodeRecord.encode, Address.toNat_ofNat _ (small i), Address.toNat_ofNat _ (small j)] at ptr
  omega

private theorem length_word (k : Nat) (small : k < 2^48) :
    Word.ofBitVec64 (p := SP1Prime) (BitVec.ofNat 64 k) = Address.asWord (Address.ofNat k) := by
  simp [Word.ofBitVec64_eq_limbs, Address.asWord, Address.ofNat, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.div_eq_of_lt (by omega : k < 281474976710656)]
  rfl

private theorem disabled (i : Nat) :
    (NodeRecord.mk ((Address.ofNat (p := SP1Prime) (i+1)).map ((0 : SP1Field) * ·))
      ((Address.ofNat i).map ((0 : SP1Field) * ·)) (Address.asWord blank.bytes)) =
    fromElements (M := NodeRecord) (Vector.replicate (size NodeRecord) 0) := by
  have off (j : Nat) : (Address.ofNat j).map ((0 : SP1Field) * ·) = Vector.replicate 3 0 := by
    ext k hk
    simp
  rw [off, off]
  apply ProvableType.toElements_inj_iff.mp
  rw [ProvableType.toElements_fromElements]
  decide +kernel

private theorem at_index (xs : List Bytes) (fit : ByteChunks.cost xs < 2^48)
    {flags : Vector SP1Field m} {bank : Bank m} (ok : Canonical (xs.map List.length) flags bank) (i : Fin m) :
    entry bank i = (table xs).fixedEntry i.val := by
  have bound : xs.length < 2^48 := (Nat.le_add_right _ _).trans_lt fit
  have tag := ok.2.1 i
  rw [List.length_map] at tag
  by_cases h : i.val < xs.length
  · have index : i.val < (table xs).length := by rw [length_table xs bound]; exact h
    have inside : i.val < xs.reverse.length := by simpa using h
    have len := length_at ok i (by simpa using h)
    simp only [← List.map_reverse, List.getElem_map] at len
    have mem : xs.reverse[i.val].length ∈ xs.map List.length :=
      List.mem_map_of_mem (List.mem_reverse.mp (List.getElem_mem inside))
    have small : xs.reverse[i.val].length < 2^48 :=
      ((List.le_sum_of_mem mem).trans (Nat.le_add_left _ _)).trans_lt fit
    rw [(table xs).fixedEntry_of_fresh ⟨_, index⟩ (fresh xs bound _), native xs bound,
      entry, tag, ite_eq_left h, len, ← length_word _ small]
    simp [NodeRecord.encode]
  · have outside : ¬ i.val < (table xs).length := by rw [length_table xs bound]; exact h
    rw [StaticTable.fixedEntry, dite_eq_right outside, entry, tag, ite_eq_right h,
      blank_at ok i (by simpa using Nat.le_of_not_lt h)]
    exact congrArg (fun r => StaticTable.Entry.mk r (0 : SP1Field)) (disabled i.val)

/-- Physical rows including their original counts, at the public capacity. -/
@[expose] def Installed (add : AddressSum.Inputs SP1Field → Prop) (weights : Vector SP1Field (n+1))
    (next : ∀ m : Nat, Bank m → Prop) (m : Nat) (flags : List SP1Field) (rows : List (Array SP1Field)) : Prop :=
  ∃ (bits : Vector SP1Field m) (bank : Bank m), ∃ counts, bits.toList = flags ∧
    Valid add weights bits bank ∧ StaticTable.Wired bits (entry bank) counts rows ∧ next m bank

/-- All dependent providers can use the very same length columns. -/
theorem shared_iff (xs : List Bytes) (room : ByteChunks.cost xs ≤ n) (small : n < 2^48)
    (weights : Vector SP1Field (n+1))
    (bits : weights = Vector.ofFn fun i => if i.val ∈ ByteChunks.cuts (xs.map List.length) then 1 else 0)
    (next : ∀ m : Nat, Bank m → Prop) (p : Prop)
    (same : ∀ (flags : Vector SP1Field m) (bank : Bank m),
      Canonical (xs.map List.length) flags bank → (next m bank ↔ p))
    (flags : List SP1Field) (rows : List (Array SP1Field)) :
    Installed AddressSum.Spec weights next m flags rows ↔
      Installed AddressSum.Spec weights (fun _ _ => True) m flags rows ∧ p := by
  have space : total (xs.map List.length) ≤ n := by simpa [total, ByteChunks.cost] using room
  have eq (bs : Vector SP1Field m) (b : Bank m) (h : Valid AddressSum.Spec weights bs b) :=
    same bs b ((valid_iff bs b _ space small weights bits).mp h)
  constructor
  · rintro ⟨bs, b, cs, sameBits, ok, wired, extra⟩
    exact ⟨⟨bs, b, cs, sameBits, ok, wired, trivial⟩, (eq bs b ok).mp extra⟩
  · rintro ⟨⟨bs, b, cs, sameBits, ok, wired, _⟩, extra⟩
    exact ⟨bs, b, cs, sameBits, ok, wired, (eq bs b ok).mpr extra⟩

/-- Fixed-input equivalence holds before any lookup balance is assumed. -/
theorem installed_iff (xs : List Bytes) (room : ByteChunks.cost xs ≤ n) (small : n < 2^48)
    (weights : Vector SP1Field (n+1))
    (bits : weights = Vector.ofFn fun i => if i.val ∈ ByteChunks.cuts (xs.map List.length) then 1 else 0)
    (input : TableSlots.Input width m SP1Field) (mask : (PrefixMask.circuit m).Spec input.1) :
    Installed AddressSum.Spec weights (fun _ _ => True) m input.1.toList (input.2.toList.map Vector.toArray) ↔
      WitnessGeneration.Fits (HostHintQueue.source xs) ((TableSlots.opened input).map Vector.toArray) := by
  have fit := room.trans_lt small
  have bound : xs.length < 2^48 := (Nat.le_add_right _ _).trans_lt fit
  have space : total (xs.map List.length) ≤ n := by simpa [total, ByteChunks.cost] using room
  have shape : (∃ bank, Canonical (xs.map List.length) input.1 bank) ↔
      (table xs).height ≤ m ∧
        ∀ i : Fin m, input.1[i.val] = if i.val < (table xs).height then 1 else 0 := by
    rw [canonical_iff, StaticTable.height, length_table xs bound, List.length_map]
  erw [HostHintQueue.source, StaticTable.payload_fits_iff,
    ← (table xs).wired_opened_iff input mask _ entry shape (fun _ ok i _ => at_index xs fit ok i)]
  have valid := fun b => valid_iff input.1 b (xs.map List.length) space small weights bits
  constructor
  · rintro ⟨bs, bank, cs, eq, ok, wired, _⟩
    have same := Vector.toList_inj.mp eq
    subst bs
    exact ⟨bank, cs, (valid bank).mp ok, wired⟩
  · rintro ⟨bank, cs, ok, wired⟩
    exact ⟨_, bank, cs, rfl, (valid bank).mpr ok, wired, trivial⟩

end SP1Clean.Export.BootHintCells
