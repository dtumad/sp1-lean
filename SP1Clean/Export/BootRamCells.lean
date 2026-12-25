module

public import SP1Clean.Export.BootRamTarget
public import ToClean.Air.StaticProviderCells
public import ToClean.Air.TableSlots

/-! # Certifying the physical target RAM provider

The public slot mask distinguishes padded rows of the static table from
unused capacity. Every occupied row is tied to the original eleven cells.
The count is arbitrary, including zero, and remains visible to the original
physical channel ledger. Eligibility is fixed by the ordered partition.
-/

public section

open Clean

namespace SP1Clean.Export.BootRamCells
open Air.Flat Circuit Semantics BootRamShape BootRamTarget FinalMemoryChange

/-- The native target table, used only on the semantic side of the equivalence. -/
abbrev table (t : ByteMemory) :=
  InitialMemoryLookup.membership (p := SP1Prime) t (2^48) "sp1.native.target_memory"

/-- The complete fixed RAM component. -/
abbrev provider (t : ByteMemory) :=
  (table t).component (InitialMemoryLookup.membership_height_lt_uint64 t "sp1.native.target_memory")

private theorem unique {lo : Nat} {prev : Option (BitVec 8)} {rs : List MemoryInterval}
    (part : MemoryInterval.Partition (2^48) lo prev rs) :
    (∀ r ∈ rs, lo ≤ r.lower ∧ r.lower < 2^48) ∧
    (rs.map (MemoryInterval.encode (p := SP1Prime))).Nodup := by
  induction rs generalizing lo prev with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨lower, strict, _, tail⟩ := part
    obtain ⟨bounds, nodup⟩ := ih tail
    have lt := strict.trans_le tail.le
    rw [List.forall_mem_cons, List.map_cons, List.nodup_cons]
    refine ⟨⟨by rw [lower]; exact ⟨le_rfl, lt⟩, fun s mem =>
      ⟨strict.le.trans (bounds s mem).1, (bounds s mem).2⟩⟩, ?_, nodup⟩
    intro duplicate
    obtain ⟨s, mem, eq⟩ := List.mem_map.mp duplicate
    obtain ⟨slo, shi⟩ := bounds s mem
    have same := congrArg (fun x : MemoryIntervalRow SP1Field => Word.toNat x.lower) eq
    simp only [MemoryInterval.encode, endpoint_toNat _ (by omega : s.lower < 2^64),
      endpoint_toNat _ (by omega : r.lower < 2^64)] at same
    omega

private theorem table_eq (t : ByteMemory) : table t =
    StaticTable.ofRows "sp1.native.target_memory" ((t.intervals (2^48)).map MemoryInterval.encode) := by
  unfold table InitialMemoryLookup.membership ByteMemory.fixedTable
  rfl

private theorem height (t : ByteMemory) :
    (table t).height = 2 ^ Nat.clog 2 (t.intervals (2^48)).length := by
  rw [StaticTable.height]
  exact congrArg (fun n => 2 ^ Nat.clog 2 n) (t.fixedTable_length (2^48) (p := SP1Prime))

variable {m n width : Nat}

/-- Restore Clean's physical column order from a checked interval and its eligibility bit. -/
@[expose] def tagged {R : Type} (e : Mark R) : StaticTable.Entry MemoryIntervalRow R := ⟨e.2, e.1⟩

private theorem blank_payload :
    blank.2 = fromElements (M := MemoryIntervalRow) (Vector.replicate (size MemoryIntervalRow) 0) := by
  apply ProvableType.toElements_inj_iff.mp
  rw [ProvableType.toElements_fromElements]
  decide +kernel

private theorem at_index {t : ByteMemory} {bank : BootRamShape.Input m SP1Field}
    (valid : Canonical t bank) (i : Fin m) :
    tagged bank.2[i.val] = (table t).fixedEntry i.val := by
  let rs := t.intervals (2^48)
  let raw := rs.map (MemoryInterval.encode (p := SP1Prime))
  let tab := StaticTable.ofRows "sp1.native.target_memory" raw
  rw [table_eq]
  change tagged bank.2[i.val] = tab.fixedEntry i.val
  have same := congrArg (fun es : List (Mark SP1Field) => es[i.val]?) valid.2.2.2
  rw [List.getElem?_eq_getElem (by simp), Vector.getElem_toList,
    List.getElem?_eq_getElem (by
      rw [List.length_append, List.length_map, List.length_replicate, Nat.add_sub_of_le valid.1]
      exact i.isLt), Option.some.injEq] at same
  rw [same]
  by_cases h : i.val < rs.length
  · have index : i.val < tab.length := by
      change i.val < raw.length
      simpa only [raw, List.length_map] using h
    have fresh (j : Fin tab.length) (before : j.val < i.val) : tab.row j ≠ tab.row ⟨i.val, index⟩ := by
      intro same
      exact before.ne (((unique (t.intervals_partition (2^48))).2.getElem_inj_iff
        (hi := j.isLt) (hj := index)).mp same)
    rw [tab.fixedEntry_of_fresh ⟨_, index⟩ fresh, List.getElem_append_left (by rw [List.length_map]; exact h),
      List.getElem_map]
    change _ = StaticTable.Entry.mk ((rs.map (MemoryInterval.encode (p := SP1Prime)))[i.val]'
      (by rw [List.length_map]; exact h)) 1
    rw [List.getElem_map]
    rfl
  · have outside : ¬ i.val < tab.length := by
      change ¬ i.val < raw.length
      simpa only [raw, List.length_map] using h
    rw [List.getElem_append_right (by rw [List.length_map]; exact Nat.le_of_not_lt h),
      List.getElem_replicate, StaticTable.fixedEntry, dite_eq_right outside]
    exact congrArg (fun x => StaticTable.Entry.mk x (0 : SP1Field)) blank_payload

/-- Every public position with active mask must agree with the same physical row. -/
@[expose] def Wired (bank : BootRamShape.Input m SP1Field) (counts : Vector SP1Field m) (rows : List (Array SP1Field)) : Prop :=
  StaticTable.Wired bank.1 (fun i => tagged bank.2[i.val]) counts rows

/-- Fixed-size arithmetic form of the cell wiring. The mask gates one equality
per column. The two endpoint words, byte, eligibility and count occupy eleven cells. -/
theorem wired_iff_zero (bank : BootRamShape.Input m SP1Field) (counts : Vector SP1Field m)
    (rows : Vector (Vector SP1Field 11) m) :
    Wired bank counts (rows.toList.map Vector.toArray) ↔
      ∀ i : Fin m, ∀ j : Fin 11,
        bank.1[i.val] * (rows[i.val][j.val] -
          (toElements (M := ProvablePair (StaticTable.Entry MemoryIntervalRow) field)
            (tagged bank.2[i.val], counts[i.val]))[j.val]) = 0 := by
  exact StaticTable.wired_iff_zero bank.1 (fun i => tagged bank.2[i.val]) counts rows

private theorem canonical_exists (t : ByteMemory) (flags : Vector SP1Field m)
    (room : (table t).height ≤ m)
    (live : ∀ i : Fin m, flags[i.val] = if i.val < (table t).height then 1 else 0) :
    ∃ es, Canonical t (flags, es) := by
  rw [height] at room live
  let rs := t.intervals (2^48)
  have fit : rs.length ≤ m := (Nat.le_pow_clog (by decide : 1 < 2) _).trans room
  let padded := rs.map active ++ List.replicate (m-rs.length) blank
  have len : padded.length = m := by simp [padded, Nat.add_sub_of_le fit]
  refine ⟨⟨padded.toArray, by simpa using len⟩, fit, room, live, ?_⟩
  exact List.toList_toArray

/-- Wiring at public capacities, before any proof relating the rows to a target. -/
@[expose] def WithChecks (s : MemorySnapshot) (words : Opening n SP1Field) (m : Nat)
    (changes : BootChangeCheck.Input n SP1Field → BootChangeCheck.Counts s SP1Field → Prop)
    (target : BootRamBytes.Input n SP1Field → BootRamShape.Input m SP1Field → Prop)
    (flags : List SP1Field) (rows : List (Array SP1Field)) (extra : BootRamBytes.Input n SP1Field → Prop) : Prop :=
  ∃ intervals sorted counts, ∃ bank : BootRamShape.Input m SP1Field, ∃ w cs,
    changes ((words, intervals), sorted) counts ∧
    target ((words, intervals), w) bank ∧ bank.1.toList = flags ∧ Wired bank cs rows ∧
    extra ((words, intervals), w)

/-- Use the local contracts of the edit and target circuits for semantic proofs. -/
@[expose] def WithBytes (s : MemorySnapshot) (words : Opening n SP1Field) (m : Nat) (flags : List SP1Field)
    (rows : List (Array SP1Field)) (extra : BootRamBytes.Input n SP1Field → Prop) : Prop :=
  WithChecks s words m (BootChangeCheck.Valid s) (BootRamTarget.Valid s) flags rows extra

/-- The physical RAM provider, with no further consumers of its byte decomposition. -/
@[expose] def Installed (s : MemorySnapshot) (words : Opening n SP1Field) (m : Nat) (flags : List SP1Field)
    (rows : List (Array SP1Field)) : Prop :=
  WithBytes s words m flags rows (fun _ => True)

/-- A consumer can use the original authenticated bytes without allocating a
duplicate copy of the words, intervals, order check, weights or byte lanes. -/
theorem withBytes_iff {s : MemorySnapshot} {words : Opening n SP1Field} {flags rows}
    {extra : BootRamBytes.Input n SP1Field → Prop} {P : Prop}
    (agree : ∀ intervals sorted counts w,
      BootChangeCheck.Valid s ((words, intervals), sorted) counts →
      (BootRamBytes.circuit n).Spec ((words, intervals), w) →
      (extra ((words, intervals), w) ↔ P)) :
    WithBytes s words m flags rows extra ↔ Installed s words m flags rows ∧ P := by
  constructor
  · rintro ⟨i, order, counts, bank, w, cs, edit, checked, bits, wired, more⟩
    exact ⟨⟨i, order, counts, bank, w, cs, edit, checked, bits, wired, trivial⟩,
      (agree i order counts w edit checked.1).mp more⟩
  · rintro ⟨⟨i, order, counts, bank, w, cs, edit, checked, bits, wired, _⟩, ok⟩
    exact ⟨i, order, counts, bank, w, cs, edit, checked, bits, wired,
      (agree i order counts w edit checked.1).mpr ok⟩

/-- Reuse the edit check in the RAM opening instead of asking for a second copy. -/
theorem Installed.accepts {s : MemorySnapshot} {words : Opening n SP1Field} {flags rows}
    (ok : Installed s words m flags rows) : BootChangeCheck.Accepts s words := by
  obtain ⟨intervals, sorted, counts, _, _, _, edit, _⟩ := ok
  exact ⟨intervals, sorted, counts, edit⟩

/-- The public relation recovers exactly the native fixed rows on a checked mask. -/
theorem installed_iff (s t : MemorySnapshot) (words : Opening n SP1Field)
    (good : BootChangeCheck.Accepts s words) (decoded : t = s.applyPatch (BootChangeCheck.entries words))
    (input : TableSlots.Input width m SP1Field) (mask : (Gadgets.PrefixMask.circuit m).Spec input.1) :
    Installed s words m input.1.toList (input.2.toList.map Vector.toArray) ↔
      WitnessGeneration.Fits (provider t.memory) ((TableSlots.opened input).map Vector.toArray) := by
  rw [provider, StaticTable.membership_fits_iff]
  have shape : (∃ es, Canonical t.memory (input.1, es)) ↔
      (table t.memory).height ≤ m ∧
        ∀ i : Fin m, input.1[i.val] = if i.val < (table t.memory).height then 1 else 0 := by
    constructor
    · rintro ⟨_, _, fit, flags, _⟩
      rw [height]
      exact ⟨fit, flags⟩
    · exact fun h => canonical_exists t.memory input.1 h.1 h.2
  rw [← (table t.memory).wired_opened_iff input mask (fun es => Canonical t.memory (input.1, es))
    (fun es i => tagged es[i.val]) shape (fun _ ok i _ => at_index ok i)]
  constructor
  · rintro ⟨intervals, sorted, counts, ⟨bits, es⟩, w, cs, edit, ok, flags, physical, _⟩
    have same : bits = input.1 := Vector.toList_inj.mp flags
    subst bits
    rw [decoded]
    exact ⟨es, cs, (BootRamTarget.accepts_iff edit _).mp ⟨w, ok⟩, physical⟩
  · rintro ⟨es, cs, canonical, physical⟩
    obtain ⟨intervals, sorted, counts, edit⟩ := good
    rw [decoded] at canonical
    obtain ⟨w, ok⟩ := (BootRamTarget.accepts_iff edit (input.1, es)).mpr canonical
    exact ⟨intervals, sorted, counts, _, w, cs, edit, ok, rfl, physical, trivial⟩

end SP1Clean.Export.BootRamCells
