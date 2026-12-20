module

public import SP1Clean.Export.PrivateRamInterval
public import SP1Clean.Math.SP1Field

/-! # Batch membership in private target RAM

Every physical publication uses the same word opening and change classifications. Only
the endpoints and order comparisons depend on an individual row.
-/

public section

open Clean

namespace SP1Clean.Export.PrivateRamBatch
open Circuit Semantics FinalMemoryChange PrivateRamByte PrivateRamInterval

/-- A distinct row supplies its endpoints and the side of each shared cut. -/
abbrev Row (m : Nat) := ProvablePair Endpoints (fields m)

/-- Every row shares the same classified memory changes. -/
abbrev Input (s : MemorySnapshot) (n k : Nat) := ProvablePair (Inventory s n) (ProvableVector (Row (count s n)) k)

/-- One physical row paired with the common change inventory. -/
abbrev RowInput (s : MemorySnapshot) (n : Nat) := ProvablePair (Inventory s n) (Row (count s n))

/-- Recover the corresponding single-row certificate from shared and row-specific fields. -/
def join {R : Type} (s : MemorySnapshot) {n : Nat} (x : RowInput s n R) : PrivateRamInterval.Input s n R :=
  ((x.1.1,x.2.1),Vector.ofFn fun i => ⟨x.1.2[i.val],x.2.2[i.val]⟩)

/-- Reattaching shared changes preserves both the changes and the interval row. -/
theorem join_fields {R : Type} (s : MemorySnapshot) {n : Nat} (x : RowInput s n R) :
    (join s x).1 = (x.1.1,x.2.1) := by rfl

private theorem eval_join (s : MemorySnapshot) {n : Nat} (env : Environment SP1Field) (x : Var (RowInput s n) SP1Field) :
    eval env (join s x) = join s (eval env x) := by
  apply Prod.ext
  · simp only [join,circuit_norm]
  · apply Vector.ext
    intro i hi
    simp only [join,circuit_norm]

private def endpoints (s : MemorySnapshot) (n : Nat) : FormalAssertion SP1Field (RowInput s n) :=
  (endsCircuit s n).contramap (fun x => (x.1.1,x.2.1)) (fun x => (x.1.1,x.2.1))
    (fun env x => by simp only [circuit_norm])

private def routes (s : MemorySnapshot) (n : Nat) : FormalAssertion SP1Field (RowInput s n) :=
  ((routeCircuit s n).forEachWith (count s n)).contramap (join s) (join s) (eval_join s)

private theorem ready (s : MemorySnapshot) {n : Nat} (x : RowInput s n SP1Field) (bank : (inventoryCircuit s n).Spec x.1)
    (ends : (endpoints s n).Spec x) : (routes s n).Assumptions x := by
  apply (FormalAssertion.forEachWith_assumptions ..).mpr
  intro i
  apply route_assumptions s ends
  simpa only [join,Vector.getElem_ofFn] using (FormalAssertion.forEachWith_spec ..).mp bank.2 i

private def rowCircuit (s : MemorySnapshot) (n : Nat) : FormalAssertion SP1Field (RowInput s n) where
  main x := do
    assertion (endpoints s n) x
    assertion (routes s n) x
  channelsWithRequirements := (endpoints s n).channelsWithRequirements ++ (routes s n).channelsWithRequirements
  Assumptions x := (inventoryCircuit s n).Spec x.1
  Spec x := (endpoints s n).Spec x ∧ (routes s n).Spec x
  soundness := by
    circuit_proof_start
    subst input
    obtain ⟨ends,route⟩ := h_holds
    have first := ends (endsCircuit_assumptions s _)
    have prepared := ready s _ h_assumptions first
    exact ⟨⟨first,route prepared⟩,Or.inr (endsCircuit_assumptions s _),Or.inr prepared⟩
  completeness := by
    circuit_proof_start
    subst input
    obtain ⟨ends,route⟩ := h_spec
    exact ⟨⟨endsCircuit_assumptions s _,ends⟩,ready s _ h_assumptions ends,route⟩

/-- Check the entire cut inventory once before processing all requested intervals. -/
def circuit (s : MemorySnapshot) (n k : Nat) : FormalAssertion SP1Field (Input s n k) :=
  ((inventoryCircuit s n).contramap (J := Input s n k) Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).andThen
    ((rowCircuit s n).forEachWith k) (fun _ bank => (FormalAssertion.forEachWith_assumptions ..).mpr fun _ => bank)

theorem assumptions (s : MemorySnapshot) {n k : Nat} (x : Input s n k SP1Field) : (circuit s n k).Assumptions x :=
  inventory_assumptions s x.1

private theorem inventory_join (s : MemorySnapshot) {n : Nat} (x : RowInput s n SP1Field) :
    inventory s (join s x) = x.1 := by
  apply Prod.ext
  · rfl
  · apply Vector.ext
    intro i hi
    simp only [inventory,join,Vector.getElem_map,Vector.getElem_ofFn]

private theorem row_iff (s : MemorySnapshot) {n : Nat} (x : RowInput s n SP1Field) (bank : (inventoryCircuit s n).Spec x.1) :
    (rowCircuit s n).Spec x ↔ (PrivateRamInterval.circuit s n).Spec (join s x) := by
  let single := join s x
  have scheduled : (scheduleCircuit s n).Spec (inventory s single) := (inventory_join s x) ▸ bank.1
  change (_ ∧ ((routeCircuit s n).forEachWith _).Spec single) ↔
    ((_ ∧ ((interiorCircuit s n).forEachWith _).Spec single) ∧ _)
  simp only [FormalAssertion.forEachWith_spec, interior_spec]
  constructor
  · rintro ⟨ends,route⟩
    refine ⟨⟨ends,fun i => ⟨?_,route i⟩⟩,scheduled⟩
    simpa only [single,join,Vector.getElem_ofFn] using (FormalAssertion.forEachWith_spec ..).mp bank.2 i
  · rintro ⟨⟨ends,each⟩,_⟩
    exact ⟨ends,fun i => (each i).2⟩

/-- The optimized batch and all independent interval membership checks have the same
language over this one opening and these classified cuts, including an empty batch. -/
theorem circuit_spec (s : MemorySnapshot) {n k : Nat} (x : Input s n k SP1Field) :
    (circuit s n k).Spec x ↔ (inventoryCircuit s n).Spec x.1 ∧
      ∀ i : Fin k, (PrivateRamInterval.circuit s n).Spec (join s (x.1,x.2[i.val])) := by
  change (_ ∧ ((rowCircuit s n).forEachWith k).Spec x) ↔ _
  rw [FormalAssertion.forEachWith_spec]
  exact and_congr_right fun bank => forall_congr' fun i => row_iff s (x.1,x.2[i.val]) bank

/-- Every row in an accepted batch belongs to the native table decoded from the shared opening. -/
theorem sound (s : MemorySnapshot) {n k : Nat} {x : Input s n k SP1Field} (ok : (circuit s n k).Spec x) (i : Fin k) :
    ((s.applyPatch (x.1.1.toList.filterMap decodeSlot)).memory.fixedTable (2^48)).Spec x.2[i.val].1.row := by
  exact PrivateRamInterval.sound s (x := join s (x.1,x.2[i.val])) (((circuit_spec s x).mp ok).2 i)

/-- Generate only the endpoint and side witnesses for one interval. -/
@[expose] def rowWitness {m : Nat} (t : MemorySnapshot) (points : Vector Nat m) (r : MemoryInterval) : Row m SP1Field :=
  (populateEnds t r,points.map fun a => if a ≤ r.lower then 1 else 0)

/-- Construct the shared inventory once, then populate the requested rows in order. -/
@[expose] def populate (s t : MemorySnapshot) {n k : Nat} (slots : Vector (Option (MemLoc × BitVec 64)) n)
    (rows : Vector MemoryInterval k) : Input s n k SP1Field :=
  (populateInventory s t slots,rows.map (rowWitness t (schedule s slots)))

private theorem join_populate (s t : MemorySnapshot) {n : Nat} (slots : Vector (Option (MemLoc × BitVec 64)) n)
    (r : MemoryInterval) : join s (populateInventory s t slots,rowWitness t (schedule s slots) r) =
      PrivateRamInterval.populate s t slots r := by
  apply Prod.ext
  · rfl
  · apply Vector.ext
    intro i hi
    simp only [join,rowWitness,populateInventory,PrivateRamInterval.populate,populateExclusion,
      Vector.getElem_ofFn,Vector.getElem_map]

/-- Every vector of native rows has a certificate at the same word and row capacities. -/
theorem complete (s t : MemorySnapshot) {n k : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (rows : Vector MemoryInterval k) (member : ∀ i : Fin k, rows[i.val] ∈ t.memory.intervals (2^48)) :
    (circuit s n k).Spec (populate s t slots rows) := by
  apply (circuit_spec s _).mpr
  refine ⟨inventory_complete s t opened,fun i => ?_⟩
  simp only [populate,Vector.getElem_map,join_populate]
  exact PrivateRamInterval.complete s t opened _ (member i)

end SP1Clean.Export.PrivateRamBatch
