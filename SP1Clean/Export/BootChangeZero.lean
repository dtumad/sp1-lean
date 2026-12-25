module

public import SP1Clean.Export.BootChangeCheck

/-! # Excluding x0 from the boot memory opening

For a real register edit the low address limb must be invertible. A RAM edit or
a vacant slot has zero register weight, including at RAM address zero. The change
checker already establishes canonical tags, addresses, occupancy and minimality.
-/

public section

open Clean

namespace SP1Clean.Export.BootChangeZero
open Circuit Semantics FinalMemoryChange

/-- On a canonical slot, only an occupied register row needs a nonzero address. -/
@[expose] def Allowed (e : Entry SP1Field) : Prop :=
  e.1.1 = 0 ∨ e.1.2.ram = 1 ∨ e.1.2.address[0] ≠ 0

/-- Use a single witness for the register weight divided by the low address limb. -/
@[expose] def row : FormalAssertion SP1Field Entry where
  main e := do
    let low := e.1.2.address[0]
    let reg := e.1.1 * (1 - e.1.2.ram)
    let q ← witness (.ite (low =? 0) 0 (.mul (.expr reg) (.inv (.expr low))))
    assertZero (low * q - reg)
  Spec := Allowed
  soundness := by
    circuit_proof_start
    subst input
    simp only [Allowed, or_iff_not_imp_left]
    intro active register zero
    rw [zero, zero_mul, sub_eq_zero] at h_holds
    exact (mul_ne_zero active (sub_ne_zero.mpr (Ne.symm register))) h_holds.symm
  completeness := by
    circuit_proof_start
    subst input
    rw [h_env, sub_eq_zero]
    split
    · next zero =>
      rw [mul_zero, eq_comm, mul_eq_zero, sub_eq_zero]
      rcases h_spec with inactive | ram | nonzero
      · exact Or.inl inactive
      · exact Or.inr ram.symm
      · exact (nonzero zero).elim
    · next nonzero => rw [mul_left_comm, mul_inv_cancel₀ nonzero, mul_one]

variable {n : Nat}

/-- Apply the x0 check directly to the shared opening in its original order. -/
@[expose] def circuit (n : Nat) : FormalAssertion SP1Field (Opening n) :=
  FormalAssertion.all (List.ofFn fun i : Fin n =>
    row.contramap (fun x => x[i.val]) (fun x => x[i.val])
      (fun _ _ => by simp only [getElem_eval_vector (α := Entry)]))

theorem assumptions (words : Opening n SP1Field) : (circuit n).Assumptions words := by
  simp only [circuit, FormalAssertion.all_assumptions, List.forall_mem_ofFn_iff]
  exact fun _ => trivial

theorem circuit_spec (words : Opening n SP1Field) :
    (circuit n).Spec words ↔ ∀ i : Fin n, Allowed words[i.val] := by
  simp only [circuit, FormalAssertion.all_spec, List.forall_mem_ofFn_iff]
  rfl

private theorem reg_low (i : BitVec 5) : (encode (p := SP1Prime) (.reg i)).address[0] = 0 ↔ i = 0 := by
  change (((BitVec.ofNat 64 i.toNat).extractLsb' 0 16).toNat : SP1Field) = 0 ↔ _
  have h : ((BitVec.ofNat 64 i.toNat).extractLsb' 0 16).toNat = i.toNat := by
    have := i.isLt
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    omega
  rw [h]
  constructor
  · intro z
    have v := congrArg ZMod.val z
    rw [ZMod.val_natCast_of_lt (lt_trans i.isLt (by decide)), ZMod.val_zero] at v
    exact BitVec.eq_of_toNat_eq v
  · rintro rfl
    rfl

private theorem allowed_encode (x : Option (MemLoc × BitVec 64)) :
    Allowed (encodeSlot x) ↔ ∀ e, x = some e → e.1 ≠ .reg 0 := by
  rcases x with _ | ⟨i,w⟩
  · simp [Allowed, encodeSlot]
  cases i with
  | reg i =>
    change (1 = (0 : SP1Field) ∨ (0 : SP1Field) = 1 ∨ (encode (p := SP1Prime) (.reg i)).address[0] ≠ 0) ↔ _
    simp [reg_low]
  | ram i => simp [Allowed, encodeSlot, live, encode]

private theorem encoded_iff (slots : Vector (Option (MemLoc × BitVec 64)) n) :
    (circuit n).Spec (slots.map encodeSlot) ↔
      MemLoc.reg 0 ∉ (slots.toList.filterMap id).map Prod.fst := by
  rw [circuit_spec]
  simp only [Vector.getElem_map, allowed_encode]
  constructor
  · intro good hit
    obtain ⟨e, he, key⟩ := List.mem_map.mp hit
    obtain ⟨x, hx, eq⟩ := List.mem_filterMap.mp he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [Vector.getElem_toList] at eq
    exact good ⟨i, by simpa using hi⟩ e eq key
  · intro free i e eq key
    apply free
    exact List.mem_map.mpr ⟨e, List.mem_filterMap.mpr
      ⟨_, Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt), eq⟩, key⟩

private theorem unchanged_iff {s : MemorySnapshot} (sourceValid : s.Valid) (t : MemorySnapshot) :
    MemLoc.reg 0 ∉ s.changes t ↔ t.Valid := by
  have src : s.read (.reg 0) = 0 := sourceValid
  have bound : (MemLoc.reg 0).busAddress < 2^48 := by decide
  simp only [MemorySnapshot.mem_changes_iff, src, bound, true_and, ne_eq, not_not]
  exact eq_comm

/-- For any accepted opening, the x0 assertion precisely characterizes validity
of the reconstructed register file. -/
theorem iff_valid {s : MemorySnapshot} {words : Opening n SP1Field} (sourceValid : s.Valid)
    (ok : BootChangeCheck.Accepts s words) :
    (circuit n).Spec words ↔ (s.applyPatch (words.toList.filterMap decodeSlot)).Valid := by
  obtain ⟨_, slots, rfl, minimal⟩ := (BootChangeCheck.accepts_iff ..).mp ok
  rw [encoded_iff, ← BootChangeCheck.entries, BootChangeCheck.entries_encode,
    (MemorySnapshot.keys_perm_changes minimal).mem_iff, unchanged_iff sourceValid]

/-- The two arithmetic checks together preserve the source snapshot's x0 invariant. -/
theorem valid {s : MemorySnapshot} {words : Opening n SP1Field} (sourceValid : s.Valid)
    (ok : BootChangeCheck.Accepts s words) (zero : (circuit n).Spec words) :
    (s.applyPatch (words.toList.filterMap decodeSlot)).Valid :=
  (iff_valid sourceValid ok).mp zero

/-- The canonical opening between valid snapshots satisfies the assertion,
including when the opening contains no edits. -/
theorem of_opened {s t : MemorySnapshot} {slots} (sv : s.Valid) (tv : t.Valid)
    (opened : s.openPatch? t n = some slots) :
    (circuit n).Spec (slots.map encodeSlot) := by
  rw [encoded_iff, MemorySnapshot.openPatch?_entries opened, MemorySnapshot.patch_keys, unchanged_iff sv]
  exact tv

end SP1Clean.Export.BootChangeZero
