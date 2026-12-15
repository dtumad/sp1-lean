import SP1Clean.Export.BootRamTarget
import ToClean.Air.StaticMembershipCells
import ToClean.Air.TableSlots

/-! # Certifying the physical target RAM provider

The public slot mask distinguishes padded rows of the static table from
unused capacity. Every occupied row is tied to the original eleven cells.
The count is arbitrary, including zero, and remains visible to the original
physical channel ledger. Eligibility is fixed by the ordered partition.
-/

namespace SP1Clean.Export.BootRamCells
open Air.Flat Circuit Semantics Soundness.Target BootRamShape BootRamTarget FinalMemoryChange
private abbrev Fp := ZMod SP1Prime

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
    have same := congrArg (fun x : MemoryIntervalRow Fp => Word.toNat x.lower) eq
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
def tagged {R : Type} (e : Mark R) : StaticTable.Entry MemoryIntervalRow R := ⟨e.2, e.1⟩

private theorem blank_payload :
    blank.2 = fromElements (M := MemoryIntervalRow) (Vector.replicate (size MemoryIntervalRow) 0) := by
  apply ProvableType.toElements_inj_iff.mp
  rw [ProvableType.toElements_fromElements]
  decide +kernel

private theorem at_index {t : ByteMemory} {bank : BootRamShape.Input m Fp}
    (valid : Canonical t bank) (i : Fin m) :
    tagged bank.2[i.val] = (table t).fixedEntry i.val := by
  let rs := t.intervals (2^48)
  let raw := rs.map (MemoryInterval.encode (p := SP1Prime))
  let tab := StaticTable.ofRows "sp1.native.target_memory" raw
  rw [table_eq]
  change tagged bank.2[i.val] = tab.fixedEntry i.val
  have same := congrArg (fun es : List (Mark Fp) => es[i.val]?) valid.2.2.2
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
    exact congrArg (fun x => StaticTable.Entry.mk x (0 : Fp)) blank_payload

/-- The original row representation. The checker does not consume the count
as an enable bit, so zero demand never excuses an incorrect fixed column. -/
def cells (e : Mark Fp) (count : Fp) : Array Fp :=
  (toElements (M := ProvablePair (StaticTable.Entry MemoryIntervalRow) field) (tagged e, count)).toArray

/-- Every public position with active mask must agree with the same physical row. -/
def Wired (bank : BootRamShape.Input m Fp) (counts : Vector Fp m) (rows : List (Array Fp)) : Prop :=
  ∀ i : Fin m, bank.1[i.val] ≠ 0 → rows[i.val]? = some (cells bank.2[i.val] counts[i.val])

/-- Fixed-size arithmetic form of the cell wiring. The mask gates one equality
per column. The two endpoint words, byte, eligibility and count occupy eleven cells. -/
theorem wired_iff_zero (bank : BootRamShape.Input m Fp) (counts : Vector Fp m)
    (rows : Vector (Vector Fp 11) m) :
    Wired bank counts (rows.toList.map Vector.toArray) ↔
      ∀ i : Fin m, ∀ j : Fin 11,
        bank.1[i.val] * (rows[i.val][j.val] -
          (toElements (M := ProvablePair (StaticTable.Entry MemoryIntervalRow) field)
            (tagged bank.2[i.val], counts[i.val]))[j.val]) = 0 := by
  apply forall_congr'
  intro i
  rw [List.getElem?_eq_getElem (by simp), List.getElem_map,
    Vector.getElem_toList, Option.some.injEq, cells, Vector.toArray_inj]
  by_cases off : bank.1[i.val] = 0
  · simp [off]
  simp only [off, ne_eq, not_false_eq_true, forall_const, mul_eq_zero, false_or, sub_eq_zero]
  exact ⟨fun eq j => congrArg (fun v : Vector Fp 11 => v[j.val]) eq,
    fun eq => Vector.ext fun j h => eq ⟨j, h⟩⟩

private theorem wired_iff {t : ByteMemory} {bank : BootRamShape.Input m Fp} (ok : Canonical t bank)
    (rows : List (Array Fp)) (full : rows.length = m) :
    (∃ counts, Wired bank counts rows) ↔
    (∃ counts : Vector Fp (table t).height, rows.take (table t).height = (table t).payloadCells counts.toList) := by
  have room : (table t).height ≤ m := (height t).le.trans ok.2.1
  have flag (i : Fin m) : bank.1[i.val] = if i.val < (table t).height then 1 else 0 := by
    rw [height]
    exact ok.2.2.1 i
  constructor
  · rintro ⟨cs, wired⟩
    refine ⟨Vector.ofFn fun i => cs[i.val]'(i.isLt.trans_le room), ?_⟩
    apply List.ext_getElem
    · simp [StaticTable.payloadCells, full, room]
    · intro j h _
      have lt : j < (table t).height := h.trans_le (List.length_take_le _ _)
      let i : Fin m := ⟨j, lt.trans_le room⟩
      have atCell := wired i (by rw [flag, ite_eq_left lt]; exact one_ne_zero)
      rw [List.getElem?_eq_getElem (by rw [full]; exact i.isLt), Option.some.injEq,
        cells, at_index ok] at atCell
      simp only [List.getElem_take, StaticTable.payloadCells, List.getElem_mapIdx, Vector.getElem_toList,
        Vector.getElem_ofFn]
      exact atCell
  · rintro ⟨cs, physical⟩
    refine ⟨Vector.ofFn (fun i : Fin m => if h : i.val < (table t).height then cs[i.val] else 0), ?_⟩
    intro i live
    have lt : i.val < (table t).height := by
      by_contra h
      exact live ((flag i).trans (ite_eq_right h))
    have same := congrArg (fun rows : List (Array Fp) => rows[i.val]?) physical
    rw [List.getElem?_eq_getElem (by simp [full, lt, i.isLt]), List.getElem_take,
      List.getElem?_eq_getElem (by simp [StaticTable.payloadCells, lt])] at same
    rw [Vector.getElem_ofFn, dite_eq_left lt, cells, at_index ok,
      List.getElem?_eq_getElem (by rw [full]; exact i.isLt)]
    simpa only [StaticTable.payloadCells, List.getElem_mapIdx, Vector.getElem_toList] using same

private theorem canonical_exists (t : ByteMemory) (flags : Vector Fp m)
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
def Installed (s : MemorySnapshot) (words : Opening n Fp) (m : Nat) (flags : List Fp)
    (rows : List (Array Fp)) : Prop :=
  ∃ intervals sorted counts, ∃ bank : BootRamShape.Input m Fp, ∃ w cs,
    BootChangeCheck.Valid s ((words, intervals), sorted) counts ∧
    BootRamTarget.Valid s ((words, intervals), w) bank ∧ bank.1.toList = flags ∧ Wired bank cs rows

/-- Reuse the edit check in the RAM opening instead of asking for a second copy. -/
theorem Installed.accepts {s : MemorySnapshot} {words : Opening n Fp} {flags rows}
    (ok : Installed s words m flags rows) : BootChangeCheck.Accepts s words := by
  obtain ⟨intervals, sorted, counts, _, _, _, edit, _⟩ := ok
  exact ⟨intervals, sorted, counts, edit⟩

/-- The public relation recovers exactly the native fixed rows on a checked mask. -/
theorem installed_iff (s t : MemorySnapshot) (words : Opening n Fp)
    (good : BootChangeCheck.Accepts s words) (decoded : t = s.applyPatch (BootChangeCheck.entries words))
    (input : TableSlots.Input width m Fp) (mask : (Gadgets.PrefixMask.circuit m).Spec input.1) :
    Installed s words m input.1.toList (input.2.toList.map Vector.toArray) ↔
      WitnessGeneration.Fits (provider t.memory) ((TableSlots.opened input).map Vector.toArray) := by
  rw [provider, StaticTable.membership_fits_iff, TableSlots.opened, List.map_take]
  have full : (input.2.toList.map Vector.toArray).length = m := by simp
  constructor
  · rintro ⟨intervals, sorted, counts, bank, w, cs, edit, ok, flags, physical⟩
    have canonical : Canonical t.memory bank := by
      rw [decoded]
      exact (BootRamTarget.accepts_iff edit bank).mp ⟨w, ok⟩
    have h : TableSlots.height input = (table t.memory).height := by
      rw [height]
      apply TableSlots.height_eq _ canonical.2.1
      rw [← Vector.toList_inj.mp flags]
      exact canonical.2.2.1
    rw [h]
    exact (wired_iff canonical _ full).mp ⟨cs, physical⟩
  · rintro ⟨cs, physical⟩
    obtain ⟨k, fit, flags⟩ := mask
    rw [TableSlots.height_eq input fit flags] at physical
    have eq : k = (table t.memory).height := by
      simpa [full, fit, StaticTable.payloadCells] using congrArg List.length physical
    subst k
    obtain ⟨es, canonical⟩ := canonical_exists t.memory input.1 fit flags
    obtain ⟨cs', wired⟩ := (wired_iff canonical _ full).mpr ⟨cs, physical⟩
    obtain ⟨intervals, sorted, counts, edit⟩ := good
    rw [decoded] at canonical
    obtain ⟨w, ok⟩ := (BootRamTarget.accepts_iff edit (input.1, es)).mpr canonical
    exact ⟨intervals, sorted, counts, _, w, cs', edit, ok, rfl, wired⟩

end SP1Clean.Export.BootRamCells
