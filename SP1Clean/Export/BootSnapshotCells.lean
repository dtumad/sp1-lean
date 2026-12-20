module

public import SP1Clean.Export.BootSnapshotBank
public import SP1Clean.Export.BootSnapshotFits
public import ToClean.Air.SlotWiring

/-! # Physical outgoing queue cells

Each live word gets its two global ordinals from its position in the
compacted bank. The native power-of-two padding is an occupied zero
shape. Neither the two private links nor the received multiplicity are
fixed here. The original component still checks their four channel sites.
-/

public section

open Clean

namespace SP1Clean.Export.BootSnapshotCells
open Air.Flat Circuit Gadgets Semantics HostHintSnapshot BootSnapshotOrder BootSnapshotBank
variable {m n width : Nat}

/-- The same gate multiplies every field of the physical shape. -/
@[expose] def entry (b : PackedRows.Bank Payload m SP1Field) (i : Fin m) : Shape SP1Field :=
  let bit := b.1[i.val]
  let r := b.2[i.val]
  ⟨bit, bit * r.first, bit * r.last,
    (Address.ofNat i.val).map (bit * ·), (Address.ofNat (i.val+1)).map (bit * ·),
    r.index.map (bit * ·), r.length.map (bit * ·), r.value.map (bit * ·)⟩

private theorem entry_eq (xs : List Bytes) (fit : ByteChunks.cost xs < SP1Prime)
    {flags : Vector SP1Field m} {b : PackedRows.Bank Payload m SP1Field}
    (ok : PackedRows.Canonical (rows xs) flags b)
    (i : Fin m) (hi : i.val < (inventory (p := SP1Prime) xs).height) :
    entry b i = (fixedShapes (p := SP1Prime) xs)[i.val] := by
  rw [fixedShapes, Vector.getElem_ofFn, schedule_getD xs fit i.val, entry, ok.2.1 i]
  by_cases inside : i.val < (rows xs).length
  · rw [ite_eq_left inside, ok.value i inside, List.getElem?_eq_getElem inside]
    simp only [Option.map_some, Option.getD_some, atOrdinal, one_mul, Vector.map_id']
  · have off {k : Nat} (a : Vector SP1Field k) : a.map (fun _ => (0 : SP1Field)) = 0 := by
      ext j h
      simp
    rw [ite_eq_right inside, List.getElem?_eq_none (Nat.le_of_not_gt inside)]
    simp only [Option.map_none, Option.getD_none, Shape.padding, zero_mul, off]

/-- A complete shape prefix followed by the original private suffix. -/
@[expose] def cell (s : Shape SP1Field) (r : Option (Array SP1Field)) : Prop :=
  ∃ (links : Links SP1Field) (count : SP1Field), r = some (toElements (M := Inputs) (s, links, count)).toArray

/-- All dimensions and slot offsets are public, including the length of the byte tape. -/
@[expose] def Installed (coord : fields 3 SP1Field → Prop) (x : ByteChunks.Input n SP1Field) (m : Nat)
    (flags : List SP1Field) (cells : List (Array SP1Field)) : Prop :=
  ∃ (bits : Vector SP1Field m) (b : PackedRows.Bank Payload m SP1Field),
    bits.toList = flags ∧ Valid coord x bits b ∧ TableSlots.Wired bits cells (fun i => cell (entry b i))

theorem installed_iff (xs : List Bytes) (room : ByteChunks.cost xs ≤ n) (small : n + m < SP1Prime)
    (input : TableSlots.Input width m SP1Field) (mask : (PrefixMask.circuit m).Spec input.1) :
    Installed BootWordCheck.coordinate (ByteChunks.pack n xs) m
      input.1.toList (input.2.toList.map Vector.toArray) ↔
    WitnessGeneration.Fits (component (p := SP1Prime) xs) ((TableSlots.opened input).map Vector.toArray) := by
  let h := (inventory (p := SP1Prime) xs).height
  have fit : ByteChunks.cost xs < SP1Prime := (room.trans (Nat.le_add_right _ _)).trans_lt small
  have height : h = 2 ^ Nat.clog 2 (rows xs).length := by
    change 2 ^ Nat.clog 2 (schedule (p := SP1Prime) xs).length = _
    rw [schedule_eq xs fit, List.length_mapIdx]
  have shape : (∃ b, PackedRows.Canonical (rows xs) input.1 b) ↔ h ≤ m ∧
      ∀ i : Fin m, input.1[i.val] = if i.val < h then 1 else 0 := by
    rw [height]
    exact PackedRows.canonical_iff _ _
  rw [BootSnapshotFits.fits_iff, List.length_map]
  have same := TableSlots.wired_iff input mask h (PackedRows.Canonical (rows xs) input.1)
    (fun b i => cell (entry b i)) (fun i => cell ((fixedShapes (p := SP1Prime) xs)[i.val]))
    shape (fun _ ok i hi r => by rw [entry_eq xs fit ok i hi])
  refine Iff.trans ?_ same
  constructor
  · rintro ⟨bits, b, eq, ok, cells⟩
    have ident := Vector.toList_inj.mp eq
    subst bits
    exact ⟨b, (valid_iff xs room small _ b).mp ok, cells⟩
  · rintro ⟨b, ok, cells⟩
    exact ⟨input.1, b, rfl, (valid_iff xs room small _ b).mpr ok, cells⟩

end SP1Clean.Export.BootSnapshotCells
