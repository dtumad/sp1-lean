module

public import SP1Clean.Export.PrivateRamBatch
public import SP1Clean.Export.PrivateRamPort
public import ToClean.Air.TaggedLookup
public import Mathlib.Data.List.Dedup

/-! # All signed target RAM publications against a shared set of genuine intervals

A dictionary row can service any number of physical slots. Repeated positive and negative
weights retain their original order and zero-weight slots carry unconstrained messages.
Neither the distinct-row allocation nor the physical port allocation depends on the witness.
-/

public section

open Clean

namespace SP1Clean.Export.PrivateRamPublications
open Circuit Air.Flat Semantics FinalMemoryChange
private abbrev Tagged := StaticTable.Entry MemoryIntervalRow

/-- The interval witnesses and the complete physical ledger have independent public capacities. -/
abbrev Input (s : MemorySnapshot) (n rows ports : Nat) :=
  ProvablePair (PrivateRamBatch.Input s n rows) (ProvableVector PrivateRamPort.Port ports)

private def rows (s : MemorySnapshot) (n k : Nat) : FiniteLookup.TaggedRows SP1Field (PrivateRamBatch.Input s n k) Tagged k where
  wires x i := (⟨x.2[i.val].1.row,1⟩,1)
  values x i := (⟨x.2[i.val].1.row,1⟩,1)
  eval_wires env x i := by
    simp only [circuit_norm]
    rw [← getElem_eval_vector (α := PrivateRamBatch.Row (PrivateRamInterval.count s n))]
    simp only [circuit_norm]

/-- Validate distinct intervals once and bind every nonzero physical message to one of them. -/
def circuit (s : MemorySnapshot) (n k m : Nat) : FormalAssertion SP1Field (Input s n k m) :=
  ((PrivateRamBatch.circuit s n k).contramap (J := Input s n k m) Prod.fst Prod.fst
    (fun _ _ => by simp only [circuit_norm])).conjunction ((rows s n k).publications m)

theorem assumptions (s : MemorySnapshot) {n k m : Nat} (x : Input s n k m SP1Field) : (circuit s n k m).Assumptions x :=
  ⟨PrivateRamBatch.assumptions s _,(rows s n k).publications_assumptions x⟩

theorem circuit_spec (s : MemorySnapshot) {n k m : Nat} (x : Input s n k m SP1Field) : (circuit s n k m).Spec x ↔
    (PrivateRamBatch.circuit s n k).Spec x.1 ∧ ∀ e ∈ x.2.toList, e.2 ≠ 0 →
      ∃ i : Fin k, x.1.2[i.val].1.row = e.1.payload ∧ e.1.eligible = 1 := by
  change (_ ∧ ((rows s n k).publications m).Spec x) ↔ _
  rw [FiniteLookup.TaggedRows.publications_spec]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  apply exists_congr
  intro i
  cases e with
  | mk msg weight =>
    cases msg
    simp only [rows,Prod.mk.injEq,StaticTable.Entry.mk.injEq,and_true,eq_comm (a := (1 : SP1Field))]

/-- Sound on all raw inputs, including signed cancellation and arbitrary unused slots. -/
theorem sound (s : MemorySnapshot) {n k m : Nat} {x : Input s n k m SP1Field} (ok : (circuit s n k m).Spec x)
    (e : PrivateRamPort.Port SP1Field) (mem : e ∈ x.2.toList) :
    PrivateFinalMemory.checkRamPort s (x.1.1.1.toList.filterMap decodeSlot) e.1 e.2 = true := by
  obtain ⟨valid,hits⟩ := (circuit_spec s x).mp ok
  simp only [PrivateFinalMemory.checkRamPort,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,PrivateFinalMemory.checkRamRow_iff]
  by_cases inactive : e.2 = 0
  · exact Or.inl inactive
  · obtain ⟨i,row,on⟩ := hits e mem inactive
    exact Or.inr ⟨on,row ▸ PrivateRamBatch.sound s (x := x.1) valid i⟩

/-- Distinct funded payloads in the submitted physical vector. -/
@[expose] def requests {m : Nat} (ports : ProvableVector PrivateRamPort.Port m SP1Field) : List (MemoryIntervalRow SP1Field) :=
  ((ports.toList.filter fun e => e.2 != 0).map (fun e => e.1.payload)).dedup

theorem requests_length_le {m : Nat} (ports : ProvableVector PrivateRamPort.Port m SP1Field) : (requests ports).length ≤ m := by
  apply List.Sublist.length_le (List.dedup_sublist _) |>.trans
  simpa only [List.length_map,Vector.length_toList] using List.length_filter_le (fun e : PrivateRamPort.Port SP1Field => e.2 != 0) ports.toList

private theorem requested {m : Nat} {ports : ProvableVector PrivateRamPort.Port m SP1Field}
    {e : PrivateRamPort.Port SP1Field} (mem : e ∈ ports.toList) (paid : e.2 ≠ 0) : e.1.payload ∈ requests ports := by
  apply List.mem_dedup.mpr
  exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨mem,by simpa using paid⟩,rfl⟩

private def fallback (t : MemorySnapshot) : MemoryInterval :=
  (t.memory.intervalAt? (2^48) 0).getD ⟨0,0,0⟩

private theorem fallback_mem (t : MemorySnapshot) : fallback t ∈ t.memory.intervals (2^48) := by
  obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp ((t.memory.intervalAt?_isSome_iff _ _).mpr (by decide : 0 < 2^48))
  simpa only [fallback,h,Option.getD_some] using (t.memory.intervalAt?_sound _ _ r h).1

private def choose (t : MemorySnapshot) (r : MemoryIntervalRow SP1Field) : MemoryInterval :=
  ((t.memory.intervals (2^48)).find? fun x => x.encode == r).getD (fallback t)

private theorem choose_mem (t : MemorySnapshot) (r : MemoryIntervalRow SP1Field) : choose t r ∈ t.memory.intervals (2^48) := by
  unfold choose
  cases h : (t.memory.intervals (2^48)).find? (fun x => x.encode == r) with
  | none => exact fallback_mem t
  | some x => exact List.mem_of_find?_eq_some h

private theorem choose_encode (t : MemorySnapshot) (r : MemoryIntervalRow SP1Field) (valid : (t.memory.fixedTable (2^48)).Spec r) :
    (choose t r).encode = r := by
  obtain ⟨run,member,eq⟩ := (t.memory.fixedTable_spec ..).mp valid
  have found := List.find?_isSome.mpr (⟨run,member,by simpa using eq⟩ :
      ∃ x ∈ t.memory.intervals (2^48), (x.encode == r) = true)
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp found
  simpa only [choose,ha,Option.getD_some] using eq_of_beq (List.find?_some (p := fun x : MemoryInterval => x.encode == r) ha)

private def selected (t : MemorySnapshot) (ks : List (MemoryIntervalRow SP1Field)) (k : Nat) : Vector MemoryInterval k :=
  let rs := ks.map (choose t)
  Vector.ofFn fun i => rs[i.val]?.getD (fallback t)

/-- Populate witnesses for distinct funded intervals, including canonical padding. -/
def populate (s t : MemorySnapshot) {n m : Nat} (slots : Vector (Option (MemLoc × BitVec 64)) n)
    (ports : ProvableVector PrivateRamPort.Port m SP1Field) (k : Nat) : PrivateRamBatch.Input s n k SP1Field :=
  PrivateRamBatch.populate s t slots (selected t (requests ports) k)

/-- Selecting funded intervals never changes the authenticated edit slots. -/
theorem populate_slots (s t : MemorySnapshot) {n m : Nat} (slots : Vector (Option (MemLoc × BitVec 64)) n)
    (ports : ProvableVector PrivateRamPort.Port m SP1Field) (k : Nat) :
    (populate s t slots ports k).1.1 = slots.map encodeSlot := by rfl

/-- Native eligibility at the original, unmodified field weights. -/
@[expose] def Funded (t : MemorySnapshot) {m : Nat} (ports : ProvableVector PrivateRamPort.Port m SP1Field) :=
  ∀ e ∈ ports.toList, e.2 ≠ 0 → e.1.eligible = 1 ∧ (t.memory.fixedTable (2^48)).Spec e.1.payload

theorem complete (s t : MemorySnapshot) {n k m : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (ports : ProvableVector PrivateRamPort.Port m SP1Field) (funded : Funded t ports) (room : (requests ports).length ≤ k) :
    (circuit s n k m).Spec (populate s t slots ports k,ports) := by
  apply (circuit_spec s _).mpr
  constructor
  · apply PrivateRamBatch.complete s t opened
    intro i
    simp only [selected,Vector.getElem_ofFn,List.getElem?_map]
    cases (requests ports)[i.val]? <;> first | exact fallback_mem t | exact choose_mem t _
  · intro e mem paid
    obtain ⟨j,hj,atIndex⟩ := List.mem_iff_getElem.mp (requested (ports := ports) mem paid)
    have valid := funded e mem paid
    refine ⟨⟨j,lt_of_lt_of_le hj room⟩,?_,valid.1⟩
    simp only [populate,PrivateRamBatch.populate,PrivateRamBatch.rowWitness,PrivateRamByte.populateEnds,selected,
      Vector.getElem_map,Vector.getElem_ofFn,List.getElem?_map,List.getElem?_eq_getElem hj,atIndex,
      Option.map_some,Option.getD_some,choose_encode t _ valid.2]

/-- An accepted dictionary must contain at least as many rows as there are distinct
funded payloads, including when multiple physical counts cancel. -/
theorem capacity (s : MemorySnapshot) {n k m : Nat} {x : Input s n k m SP1Field} (ok : (circuit s n k m).Spec x) :
    (requests x.2).length ≤ k := by
  let payloads := x.1.2.toList.map fun r => r.1.row
  have subset : requests x.2 ⊆ payloads := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
    obtain ⟨present,paid⟩ := List.mem_filter.mp he
    obtain ⟨i,eq,_⟩ := ((circuit_spec s x).mp ok).2 e present (by simpa using paid)
    exact List.mem_map.mpr ⟨_,List.mem_iff_getElem.mpr ⟨i.val,by simp,rfl⟩,eq⟩
  have bound := (List.subperm_of_subset (List.nodup_dedup _) subset).length_le
  simpa only [payloads,requests,List.length_map,Vector.length_toList] using bound

/-- Exact language at a canonical opening. Reserving one interval per physical port always
suffices, and a tighter allocation needs only the number of distinct nonzero payloads. -/
theorem language_iff (s t : MemorySnapshot) {n k m : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (ports : ProvableVector PrivateRamPort.Port m SP1Field) :
    (∃ bank : PrivateRamBatch.Input s n k SP1Field, bank.1.1 = slots.map encodeSlot ∧ (circuit s n k m).Spec (bank,ports)) ↔
    (requests ports).length ≤ k ∧ Funded t ports := by
  constructor
  · rintro ⟨bank,fields,accepted⟩
    obtain ⟨ok,hits⟩ := (circuit_spec s _).mp accepted
    refine ⟨capacity s accepted,?_⟩
    intro e mem paid
    obtain ⟨i,row,on⟩ := hits e mem paid
    have checks := ((PrivateRamBatch.circuit_spec s bank).mp ok).2 i
    refine ⟨on,(PrivateRamInterval.language_iff s t opened _).mp ⟨_,?_,?_,checks⟩⟩
    · rw [PrivateRamBatch.join_fields]
      exact fields
    · rw [PrivateRamBatch.join_fields]
      exact row
  · rintro ⟨room,funded⟩
    exact ⟨_,rfl,complete s t opened ports funded room⟩

end SP1Clean.Export.PrivateRamPublications
