module

public import SP1Clean.Export.BootWordKey
public import SP1Clean.Native.Operations.AddressSum
public import SP1Clean.Native.Operations.WordOrder
public import ToClean.Air.PackedProvider

/-! # Checking the physical order of incoming hint words

Two address additions bound the coordinates of each active key below the
field characteristic. One unsigned comparison per adjacent pair checks
strict order. The bank's prefix mask gates both tests, so the contents of
inactive rows are arbitrary. The compact channel can then recover the
ordered native inventory without transmitting the original address limbs.
-/

public section

open Clean

namespace SP1Clean.Export.BootWordCheck
open Air.Flat Circuit Gadgets Semantics Semantics.HintQueue BootWordOrder BootWordKey

variable {m : Nat}

/-- A three-limb slack witnesses the distance to the largest field representative. -/
@[expose] def coordinate (a : fields 3 SP1Field) : Prop :=
  ∃ slack : fields 3 SP1Field, (AddressSum.circuit (p := SP1Prime)).Spec
    ⟨a, slack, Address.ofNat (SP1Prime - 1)⟩

/-- Mask the limbs before range checking so an inactive key is always zero. -/
@[expose] def keys (w : SP1Field) (r : WordRecord SP1Field) : Prop :=
  coordinate (r.pointer.map (w * ·)) ∧ coordinate (r.index.map (w * ·))

/-- If the second row is inactive, compare zero to a word of four unit limbs.
Otherwise the prefix property ensures both keys are active. -/
@[expose] def pair (b : PackedRows.Bank WordRecord m SP1Field) (i : Fin (m-1)) : ProvablePair Word Word SP1Field :=
  let w := b.1[i.val+1]
  ((rank b.2[i.val]).map (w * ·), (rank b.2[i.val+1]).map (fun x => w*x + (1-w)))

/-- Every addition and comparison is indexed by the public capacity. -/
@[expose] def check (b : PackedRows.Bank WordRecord m SP1Field) : Prop :=
  (∀ i : Fin m, keys b.1[i.val] b.2[i.val]) ∧
  ∀ i : Fin (m-1), (WordOrder.circuit true).Spec (pair b i)

theorem coordinate_iff (a : fields 3 SP1Field) :
    coordinate a ↔ Address.Bounded a ∧ Address.toNat a < SP1Prime := by
  have limit : SP1Prime - 1 < 2^48 := by decide
  constructor
  · rintro ⟨slack, h⟩
    have eq : Address.toNat (Address.ofNat (p := SP1Prime) (SP1Prime - 1)) =
        Address.toNat a + Address.toNat slack := h.2.2.2
    rw [Address.toNat_ofNat _ limit] at eq
    have pos : 0 < SP1Prime := by decide
    exact ⟨h.1, by omega⟩
  · rintro ⟨ha, small⟩
    let k := SP1Prime - 1 - Address.toNat a
    have same : Address.toNat a + k = SP1Prime - 1 := by unfold k; omega
    have add := AddressSum.spec_ofNat (p := SP1Prime) (Address.toNat a) k (by rw [same]; exact limit)
    rw [Address.ofNat_toNat ha, same] at add
    exact ⟨Address.ofNat k, add⟩

private theorem keys_off (r : WordRecord SP1Field) : keys 0 r := by
  have off (a : fields 3 SP1Field) : a.map ((0 : SP1Field) * ·) = Address.ofNat 0 := by
    rw [Address.ofNat_zero]
    ext i hi
    simp
  have valid : coordinate (Address.ofNat 0) :=
    (coordinate_iff _).mpr ⟨Address.bounded_ofNat _,
      by rw [Address.toNat_ofNat _ (by decide)]; decide⟩
  rw [keys, off, off]
  exact ⟨valid, valid⟩

private theorem keys_iff (b : PackedRows.Bank WordRecord m SP1Field) {k : Nat}
    (flags : ∀ i : Fin m, b.1[i.val] = if i.val < k then 1 else 0) :
    (∀ i : Fin m, keys b.1[i.val] b.2[i.val]) ↔
      ∀ i : Fin m, i.val < k → Small b.2[i.val] := by
  apply forall_congr'
  intro i
  rw [flags i]
  by_cases live : i.val < k
  · rw [ite_eq_left live]
    simp only [keys, one_mul, Vector.map_id', coordinate_iff, BootWordKey.Small, live, forall_const]
  · rw [ite_eq_right live]
    exact iff_of_true (keys_off _) (fun h => (live h).elim)

private theorem pair_iff (b : PackedRows.Bank WordRecord m SP1Field) {k : Nat}
    (flags : ∀ i : Fin m, b.1[i.val] = if i.val < k then 1 else 0)
    (small : ∀ i : Fin m, i.val < k → Small b.2[i.val]) (i : Fin (m-1)) :
    (WordOrder.circuit true).Assumptions (pair b i) ∧
      ((WordOrder.circuit true).Spec (pair b i) ↔
        (i.val+1 < k → follows b.2[i.val] b.2[i.val+1])) := by
  have tag : b.1[i.val+1] = if i.val+1 < k then 1 else 0 := flags ⟨i.val+1, by omega⟩
  by_cases live : i.val+1 < k
  · have l : Small b.2[i.val] := small ⟨i.val, by omega⟩ (Nat.lt_of_succ_lt live)
    have r : Small b.2[i.val+1] := small ⟨i.val+1, by omega⟩ live
    have same : pair b i = (rank b.2[i.val], rank b.2[i.val+1]) := by
      simp only [pair, tag, ite_eq_left live, one_mul, sub_self, add_zero, Vector.map_id']
    rw [same]
    exact ⟨⟨rank_bounded l, rank_bounded r⟩,
      (rank_lt l r).trans ⟨fun h _ => h, fun h => h live⟩⟩
  · have same : pair b i = (Vector.replicate 4 0, Vector.replicate 4 1) := by
      apply Prod.ext <;> ext j hj <;> simp [pair, tag, live]
    rw [same]
    have good : (Word.isU64 (Vector.replicate 4 (0 : SP1Field)) ∧
        Word.isU64 (Vector.replicate 4 (1 : SP1Field))) ∧
        Word.toNat (Vector.replicate 4 (0 : SP1Field)) < Word.toNat (Vector.replicate 4 (1 : SP1Field)) := by
      norm_num [Word.isU64, Word.toNat, ZMod.val_one]
    exact ⟨good.1, iff_of_true good.2 (fun h => (live h).elim)⟩

/-- The two key checks per row discharge the unsigned comparator's assumptions. -/
theorem assumptions (b : PackedRows.Bank WordRecord m SP1Field) (mask : (PrefixMask.circuit m).Spec b.1)
    (bounds : ∀ i : Fin m, keys b.1[i.val] b.2[i.val]) (i : Fin (m-1)) :
    (WordOrder.circuit true).Assumptions (pair b i) := by
  obtain ⟨k, _, flags⟩ := mask
  exact (pair_iff b flags ((keys_iff b flags).mp bounds) i).1

/-- The checked physical bank describes a strictly increasing list of canonical keys. -/
theorem check_spec (b : PackedRows.Bank WordRecord m SP1Field) (mask : (PrefixMask.circuit m).Spec b.1) :
    check b ↔ (∀ r ∈ PackedRows.selected (b.1.toList.zip b.2.toList), Small r) ∧
      (PackedRows.selected (b.1.toList.zip b.2.toList)).Pairwise follows := by
  obtain ⟨k, fit, flags⟩ := mask
  rw [TablePadding.prefix_eq b.1 fit flags, PackedRows.selected_prefix, check, keys_iff b flags,
    List.forall_mem_iff_getElem, ordered_iff]
  simp only [List.length_take, Vector.length_toList, Nat.min_eq_left fit,
    List.getElem_take, Vector.getElem_toList]
  constructor
  · rintro ⟨small, adj⟩
    refine ⟨fun i h => small ⟨i, h.trans_le fit⟩ h, ?_⟩
    intro i hi
    let j : Fin (m-1) := ⟨i, by omega⟩
    exact (pair_iff b flags small j).2.mp (adj j) hi
  · rintro ⟨small, adj⟩
    have all : ∀ i : Fin m, i.val < k → Small b.2[i.val] := fun i h => small _ h
    exact ⟨all, fun i => (pair_iff b flags all i).2.mpr (adj i.val)⟩

private theorem recover {xs ys : List (WordRecord SP1Field)}
    (left : ∀ x ∈ xs, Small x) (right : ∀ y ∈ ys, Small y)
    (same : (xs.map compact).Perm (ys.map compact)) : xs ⊆ ys := by
  intro x hx
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp (same.mem_iff.mp (List.mem_map_of_mem hx))
  exact compact_inj (right y hy) (left x hx) eq ▸ hy

/-- Ordering and a permutation of the seven-cell messages recover complete word records. -/
theorem check_iff (xs : List Bytes) (fit : ByteChunks.cost xs < SP1Prime)
    (b : PackedRows.Bank WordRecord m SP1Field) (mask : (PrefixMask.circuit m).Spec b.1) :
    check b ∧ ((PackedRows.selected (b.1.toList.zip b.2.toList)).map compact).Perm
      ((sourceWordRows (p := SP1Prime) xs).map compact) ↔
    PackedRows.selected (b.1.toList.zip b.2.toList) = sourceWordRows (p := SP1Prime) xs := by
  have fit48 : ByteChunks.cost xs < 2^48 := fit.trans (by decide)
  have native := BootWordOrder.ordered xs fit48
  have sizes := small_rows xs fit
  rw [BootWordOrder.source_eq xs fit48, check_spec b mask]
  constructor
  · rintro ⟨⟨bounds, order⟩, perm⟩
    exact List.Subset.antisymm_of_pairwise order native
      (recover bounds sizes perm) (recover sizes bounds perm.symm)
  · intro eq
    rw [eq]
    exact ⟨⟨sizes, native⟩, .rfl⟩

end SP1Clean.Export.BootWordCheck
