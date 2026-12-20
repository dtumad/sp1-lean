/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.BootStreamRows
public import ToClean.Air.StaticProviderCells
public import ToClean.Gadgets.TablePadding

/-! # Installing the WRITE metadata provider at position 105

The metadata array has a public order. Its eligibility bits identify the real
records. One additional bit tests overflow, even at capacities below three.
The padded physical prefix retains a count for every row and leaves all
unused slots unrestricted.
-/

public section

open Clean

namespace SP1Clean.Export.BootStreamCells

open Air.Flat Circuit Gadgets Semantics FormalModel BootExecution WriteEffects BootStreamRows

variable {cap : AdviceCapacity} {width m : Nat}

/-- Extend the array by the fixed provider's inactive payload. -/
@[expose] def entry (bank : Array Entry) (i : Nat) : Entry := bank[i]?.getD blank

private theorem at_index (name : String) (rs : List (Record SP1Field)) (fresh : rs.Nodup)
    (tail : List Entry) (off : ∀ e ∈ tail, e = blank) (i : Nat) :
    let bank := (rs.map (fun r => StaticTable.Entry.mk r (1 : SP1Field)) ++ tail).toArray
    let t : StaticTable SP1Field Record := StaticTable.ofRows name rs
    entry bank i = t.fixedEntry i ∧ (entry bank i).eligible = if i < t.length then 1 else 0 := by
  intro bank t
  let real := rs.map (fun r => StaticTable.Entry.mk r (1 : SP1Field))
  have len : real.length = rs.length := List.length_map _
  have read : entry bank i = (real ++ tail)[i]?.getD blank := by
    change (real ++ tail).toArray[i]?.getD blank = _
    rw [List.getElem?_toArray]
  rw [read]
  by_cases h : i < rs.length
  · have inside : i < t.length := h
    have distinct (j : Fin t.length) (prior : j.val < i) : t.row j ≠ t.row ⟨i, inside⟩ :=
      fun eq => prior.ne (fresh.eq_of_getElem_eq j.isLt h eq)
    rw [List.getElem?_append_left (by omega : i < real.length), t.fixedEntry_of_fresh ⟨i, inside⟩ distinct,
      ite_eq_left inside]
    rw [show real[i]? = some (StaticTable.Entry.mk rs[i] 1) by simp [real, h]; rfl]
    exact ⟨rfl, rfl⟩
  · have outside : ¬i < t.length := h
    rw [List.getElem?_append_right (by omega : real.length ≤ i), StaticTable.fixedEntry,
      dite_eq_right outside, ite_eq_right outside]
    cases he : tail[i - real.length]? with
    | none => exact ⟨rfl, rfl⟩
    | some e =>
      rw [off e (List.mem_of_getElem? he)]
      exact ⟨rfl, rfl⟩

private theorem fixed (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)
    (valid : Advice.Valid x) (small : publicCost c cap < 2^48) (source target : HostState)
    (same : WriteStreams.fromEndpoints source target = streams c (Advice.endpoint c x)) (i : Nat) :
    let t := streamTable (p := SP1Prime) source target
    entry (entries c x) i = t.fixedEntry i ∧
      (entry (entries c x) i).eligible = if i < t.length then 1 else 0 := by
  obtain ⟨tail, off, bank⟩ := entries_eq c x valid
  have ok := inventory c x valid small
  simp only [streamTable, same, ok, ite_true, bank]
  exact at_index _ _ (nodup_metadata _ ok) tail off i

/-- Check the first omitted tag as well as the exact physical occupancy. -/
@[expose] def Valid (bank : Array Entry) (bits : Vector SP1Field m) : Prop :=
  (entry bank m).eligible = 0 ∧
    TablePadding.Equations (bits, Vector.ofFn fun i => (entry bank i.val).eligible)

private theorem shape (bank : Array Entry) (bits : Vector SP1Field m) (t : StaticTable SP1Field Record)
    (tags : ∀ i, (entry bank i).eligible = if i < t.length then 1 else 0) :
    Valid bank bits ↔ t.height ≤ m ∧
      ∀ i : Fin m, bits[i.val] = if i.val < t.height then 1 else 0 := by
  have sentinel : (entry bank m).eligible = 0 ↔ t.length ≤ m := by
    rw [tags]
    by_cases h : m < t.length
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.le_of_not_lt h]
  let real := Vector.ofFn fun i : Fin m => (entry bank i.val).eligible
  have realBits (i : Fin m) : real[i.val] = if i.val < t.length then 1 else 0 := by
    simp only [real, Vector.getElem_ofFn, tags]
  rw [Valid, sentinel, TablePadding.equations_spec]
  constructor
  · rintro ⟨room, k, bound, pattern, pad, flags⟩
    have eq := (PrefixMask.count_eq real bound pattern).symm.trans
      (PrefixMask.count_eq real room realBits)
    subst k
    exact ⟨pad, flags⟩
  · rintro ⟨pad, flags⟩
    have room := t.length_le_height.trans pad
    exact ⟨room, t.length, room, realBits, pad, flags⟩

/-- Bind every occupied row to its metadata and the original free count column. -/
@[expose] def Installed (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)
    (m : Nat) (flags : List SP1Field) (rows : List (Array SP1Field)) : Prop :=
  let bank := entries c x
  ∃ (bits : Vector SP1Field m), ∃ counts, bits.toList = flags ∧ Valid bank bits ∧
    StaticTable.Wired bits (fun i => entry bank i.val) counts rows

/-- Agreement with the native fixed cells precedes channel balance. In particular,
an unfunded row is still required to carry all its fixed fields. -/
theorem installed_iff (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)
    (input : TableSlots.Input width m SP1Field) (mask : (PrefixMask.circuit m).Spec input.1)
    (valid : Advice.Valid x) (small : publicCost c cap < 2^48) (source target : HostState)
    (same : WriteStreams.fromEndpoints source target = streams c (Advice.endpoint c x)) :
    Installed c x m input.1.toList (input.2.toList.map Vector.toArray) ↔
      WitnessGeneration.Fits (streamComponent (p := SP1Prime) source target)
        ((TableSlots.opened input).map Vector.toArray) := by
  let t := streamTable (p := SP1Prime) source target
  let bank := entries c x
  have cells := fixed c x valid small source target same
  have size : (∃ _ : Unit, Valid bank input.1) ↔ t.height ≤ m ∧
      ∀ i : Fin m, input.1[i.val] = if i.val < t.height then 1 else 0 := by
    rw [exists_const]
    exact shape bank input.1 t (fun i => (cells i).2)
  erw [streamComponent, StaticTable.payload_fits_iff, ← t.wired_opened_iff input mask
    (fun _ : Unit => Valid bank input.1) (fun _ i => entry bank i.val) size
    (fun _ _ i _ => (cells i.val).1)]
  constructor
  · rintro ⟨bs, counts, eq, ok, wired⟩
    have sameBits := Vector.toList_inj.mp eq
    subst bs
    exact ⟨(), counts, ok, wired⟩
  · rintro ⟨_, counts, ok, wired⟩
    exact ⟨_, counts, rfl, ok, wired⟩

end SP1Clean.Export.BootStreamCells
