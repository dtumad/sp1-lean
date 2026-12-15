module

public import SP1Clean.Export.BootRamEdges

/-! # Reading and reconstructing a complete sparse RAM bank

Exact endpoint balance determines the byte function. The physical order and
maximality checks then recover every interval, including all zero-valued runs.
-/

@[expose] public section

namespace SP1Clean.Export.BootRamEdges
open Semantics Soundness.Target

variable {p : Nat} [Fact p.Prime] [Fact (2^17 < p)]
variable {lo : Nat} {prev : Option (BitVec 8)} {rs : List MemoryInterval}

/-- The endpoint key of every physical interval is canonical. -/
theorem encoded_bounded (part : MemoryInterval.Partition (2^48) lo prev rs) :
    ∀ r ∈ rs.map (MemoryInterval.encode (p := p)), Bounded r := by
  induction rs generalizing lo prev with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lower, lt, _, tail⟩ := part
    have le := MemoryInterval.Partition.le tail
    simp only [List.map_cons, List.forall_mem_cons]
    refine ⟨⟨isU64_bitVecToWord _, isU64_bitVecToWord _, ?_⟩, ih tail⟩
    obtain ⟨l, u⟩ := x.encode_endpoints (p := p) (by omega) (by omega)
    rw [l, u, lower]
    exact lt.le

private theorem atByte_encode (r : MemoryInterval) (lo hi : Nat)
    (start : r.lower = lo) (lt : lo < r.upper) (bound : r.upper ≤ 2^48) :
    atByte hi (r.encode (p := p)) = if lo ≤ hi ∧ hi < r.upper then (r.value.toNat : ZMod p) else 0 := by
  obtain ⟨l, u⟩ := r.encode_endpoints (p := p) (by omega) (by omega)
  rw [atByte, l, u, start]
  rfl

private theorem off_window (part : MemoryInterval.Partition (2^48) lo prev rs) (q : Nat)
    (outside : q < lo ∨ 2^48 ≤ q) : total (rs.map (MemoryInterval.encode (p := p))) q = 0 := by
  induction rs generalizing lo prev with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨start, lt, _, tail⟩ := part
    have le := MemoryInterval.Partition.le tail
    rw [List.map_cons, total, List.map_cons, List.sum_cons, atByte_encode r lo q start lt le,
      ite_eq_right (by omega), zero_add]
    exact ih tail (by omega)

private theorem at_row (part : MemoryInterval.Partition (2^48) lo prev rs)
    (x : MemoryInterval) (member : x ∈ rs) (q : Nat) (inside : x.Contains q) :
    lo ≤ q ∧ q < 2^48 ∧ total (rs.map (MemoryInterval.encode (p := p))) q = (x.value.toNat : ZMod p) := by
  induction rs generalizing lo prev with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨start, lt, _, tail⟩ := part
    have le := MemoryInterval.Partition.le tail
    rw [List.map_cons, total, List.map_cons, List.sum_cons, atByte_encode r lo q start lt le, ← total]
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨low, hi⟩ := inside
      rw [ite_eq_left (by omega)]
      exact ⟨by omega, hi.trans_le le, by rw [off_window tail q (Or.inl hi), add_zero]⟩
    · have next := ih tail later
      rw [ite_eq_right (by have := next.1; omega), zero_add]
      exact ⟨lt.le.trans next.1, next.2⟩

/-- Read the public image or a native target through its sparse interval rows. -/
theorem total_image (m : ByteMemory) (q : Nat) :
    total ((m.intervals (2^48)).map (MemoryInterval.encode (p := p))) q =
      if q < 2^48 then ((m.read q).toNat : ZMod p) else 0 := by
  have part := m.intervals_partition (2^48)
  split
  · next h =>
    obtain ⟨x, mem, inside⟩ := m.intervals_complete _ q h
    rw [(m.intervals_sound _ x mem q inside).2]
    exact (at_row part x mem q inside).2.2
  · exact off_window part q (Or.inr (by omega))

/-- Agreement of signed byte masses suffices at a complete ordered partition.
The inverse direction also supplies the honest ordered rows. -/
theorem canonical_iff (m : ByteMemory) (part : MemoryInterval.Partition (2^48) 0 none rs) :
    (∀ q < 2^64, total (rs.map (MemoryInterval.encode (p := p))) q =
      if q < 2^48 then ((m.read q).toNat : ZMod p) else 0) ↔ rs = m.intervals (2^48) := by
  constructor
  · intro agree
    apply part.unique (read := m.read) (m.intervals_partition _)
    · intro x h q inside
      obtain ⟨_, bound, value⟩ := at_row (p := p) part x h q inside
      rw [agree _ (by omega), ite_eq_left bound] at value
      have hp := Fact.out (p := 2^17 < p)
      have small (b : BitVec 8) : b.toNat < p := by have := b.isLt; omega
      exact BitVec.eq_of_toNat_eq (by
        simpa only [ZMod.val_natCast_of_lt (small _)] using congrArg ZMod.val value)
    · exact fun r mem q h => (m.intervals_sound _ r mem q h).2
  · rintro rfl q _
    exact total_image m q

end SP1Clean.Export.BootRamEdges
