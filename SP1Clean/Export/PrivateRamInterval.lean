module

public import SP1Clean.Export.PrivateRamInterior
public import SP1Clean.Export.PrivateRamInventory

/-! # Fixed-setup membership in the native target RAM interval table

The verifier takes the sorted public source change points followed by nine addresses
per private word slot. Equalities bind the requested addresses of all cut tests to
this schedule. Register and empty slots contribute harmless additional checks.
-/

public section

open Clean

namespace SP1Clean.Export.PrivateRamInterval
open Circuit Semantics FinalMemoryChange PrivateRamByte

variable {p : Nat} [Fact p.Prime] [Fact (2^17 < p)]

/-- The same physical row, word slots and change queries feed all constituent assertions. -/
abbrev Input (s : MemorySnapshot) (n : Nat) := ProvablePair (EndsInput n) (ProvableVector Exclusion (count s n))

/-- Forget the per-row side decisions while retaining each shared cut witness. -/
@[expose] def inventory {R : Type} (s : MemorySnapshot) {n : Nat} (x : Input s n R) : Inventory s n R :=
  (x.1.1,x.2.map Exclusion.cut)

omit [Fact (2^17 < p)] in
private theorem eval_inventory (s : MemorySnapshot) {n : Nat} (env : Environment (ZMod p))
    (x : Var (Input s n) (ZMod p)) : eval env (inventory s x) = inventory s (eval env x) := by
  apply Prod.ext
  · simp only [inventory,circuit_norm]
  · apply Vector.ext
    intro i hi
    simp only [inventory,circuit_norm]

/-- Arithmetic membership assertion for the complete nine-field payload. Setup depends only
on the public source memory and the number of change slots. -/
@[expose] def circuit (s : MemorySnapshot) (n : Nat) : FormalAssertion (ZMod p) (Input s n) :=
  (batchCircuit s n (count s n)).conjunction ((scheduleCircuit s n).contramap (inventory s) (inventory s) (by exact eval_inventory s))

theorem assumptions (s : MemorySnapshot) {n : Nat} (x : Input s n (ZMod p)) : (circuit s n).Assumptions x :=
  ⟨batch_assumptions s x,schedule_assumptions s _⟩

/-- Any accepted private certificate represents an actual eligible row of the original
native target RAM table, including its maximal zero gaps. -/
theorem sound (s : MemorySnapshot) {n : Nat} {x : Input s n (ZMod p)} (ok : (circuit s n).Spec x) :
    ((s.applyPatch (x.1.1.toList.filterMap decodeSlot)).memory.fixedTable (2^48)).Spec x.1.2.row := by
  apply (native_iff_noInterior s ok.1.1).mpr
  intro a cut inside
  obtain ⟨i,eq⟩ := covered s (inventory s x) ok.2 cut
  simp only [inventory,Vector.getElem_map] at eq
  have rejects := batch_excludes s ok.1 i
  simp only [Fin.getElem_fin,eq] at rejects
  exact rejects cut inside

/-- Construct all private interval witnesses from the actual native row and opening. -/
@[expose] def populate (s t : MemorySnapshot) {n : Nat} (slots : Vector (Option (MemLoc × BitVec 64)) n)
    (r : MemoryInterval) : Input s n (ZMod p) :=
  ((slots.map encodeSlot,populateEnds t r),(schedule s slots).map (populateExclusion t r))

omit [Fact (2^17 < p)] in
private theorem inventory_populate (s t : MemorySnapshot) {n : Nat} (slots : Vector (Option (MemLoc × BitVec 64)) n)
    (r : MemoryInterval) : inventory (R := ZMod p) s (populate s t slots r) = populateInventory s t slots := by
  apply Prod.ext
  · rfl
  · apply Vector.ext
    intro i hi
    simp only [inventory,populate,populateInventory,Vector.getElem_map,populateExclusion]

/-- Every eligible native row of every honestly opened target satisfies this fixed assertion. -/
theorem complete (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (r : MemoryInterval) (member : r ∈ t.memory.intervals (2^48)) :
    (circuit (p := p) s n).Spec (populate s t slots r) := by
  refine ⟨batch_complete s t opened r member _ (schedule_bound s t opened),?_⟩
  change (scheduleCircuit s n).Spec (inventory s (populate s t slots r))
  rw [inventory_populate]
  exact (inventory_complete s t opened).1

/-- At an honest opening, a physical row has an arithmetic certificate exactly when the
original target snapshot publishes it. -/
theorem language_iff (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (row : MemoryIntervalRow (ZMod p)) :
    (∃ x : Input s n (ZMod p), x.1.1 = slots.map encodeSlot ∧ x.1.2.row = row ∧ (circuit s n).Spec x) ↔
      (t.memory.fixedTable (2^48)).Spec row := by
  constructor
  · rintro ⟨x,fields,rfl,ok⟩
    have member := sound s ok
    rw [fields] at member
    let m := s.applyPatch ((slots.map (encodeSlot (p := p))).toList.filterMap decodeSlot)
    have same : m.Equivalent t := MemorySnapshot.equivalent_of_reads fun q h => by
      rw [← read_decodes (p := p) s _ q h, read_encoded s t opened q h, Word.toBitVec64_ofBitVec64]
    rw [ByteMemory.fixedTable_spec] at member ⊢
    exact (ByteMemory.intervals_congr ((ByteMemory.agreesBelow_iff ..).mpr same.2)) ▸ member
  · intro member
    obtain ⟨r,hr,rfl⟩ := (ByteMemory.fixedTable_spec ..).mp member
    exact ⟨populate s t slots r,rfl,rfl,complete s t opened r hr⟩

end SP1Clean.Export.PrivateRamInterval
