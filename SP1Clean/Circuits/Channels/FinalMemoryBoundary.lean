module

public import SP1Clean.Circuits.Channels.FinalMemoryRead
public import ToClean.Air.TaggedLookup

/-! # Final-memory agreement and coverage on one private opening

Every active final receipt must read its complete word from the same private
opening over the source ROM. Conversely, every active opening slot must occur
as a unit-weight physical receipt with the same tagged address and word.
Together these directions authenticate the target on and off the finalized footprint.
-/

@[expose] public section

namespace SP1Clean.FinalMemoryChange
open Circuit Semantics Air.Flat
variable {p : Nat} [Fact p.Prime] {n m : Nat}

/-- The claimed memory changes and the finalizer receipts that authenticate them. -/
abbrev Boundary (changes receipts : Nat) := ProvablePair (Opening changes) (Opening receipts)

/-- Read the word named by a finalizer whenever its physical weight is nonzero. -/
def asQuery {R : Type} (x : Opening n R × Entry R) : Query n R :=
  (x.1,(x.2.1.2,(x.2.2,x.2.1.1)))

/-- Wire a single finalizer to the shared memory opening. -/
def readReceipt (s : MemorySnapshot) (n : Nat) :
    FormalAssertion (ZMod p) (ProvablePair (Opening n) Entry) :=
  (readCircuit s n).contramap asQuery asQuery (fun _ _ => by simp only [asQuery, circuit_norm])

/-- A tagged architectural location and its complete word. -/
abbrev Payload := ProvablePair Key Word

/-- The payload contains the actual word as well as its tagged address. -/
def paid {R : Type} (e : Entry R) : ProvablePair Payload field R := ((e.1.2,e.2),e.1.1)

/-- Expose the physical finalizers as a weighted lookup table. -/
def finalRows (m : Nat) : FiniteLookup.TaggedRows (ZMod p) (Opening m) Payload m where
  wires x i := paid x[i.val]
  values x i := paid x[i.val]
  eval_wires env x i := by
    rw [← getElem_eval_vector (α := Entry)]
    simp only [paid, circuit_norm]

/-- Request one matching finalizer for every occupied change slot. -/
def publications {R : Type} (x : Boundary n m R) :
    ProvablePair (Opening m) (ProvableVector (ProvablePair Payload field) n) R :=
  (x.2,Vector.ofFn fun i => paid x.1[i.val])

/-- Both directions share exactly the same opening and finalizer fields. -/
def boundaryCircuit (s : MemorySnapshot) (n m : Nat) : FormalAssertion (ZMod p) (Boundary n m) :=
  ((readReceipt s n).forEachWith m).conjunction
    (((finalRows m).publications n).contramap publications publications (fun env x => by
      simp only [publications, circuit_norm]
      apply Prod.ext
      · rfl
      · apply Vector.ext
        intro i hi
        simp only [Vector.getElem_ofFn, paid]
        rw [← getElem_eval_vector (α := Entry)]
        simp only [circuit_norm]))

/-- Exact finite statement over arbitrary field-valued openings and finalizers. -/
def Agrees (s : MemorySnapshot) (es rs : List (Entry (ZMod p))) : Prop :=
  (∀ r ∈ rs, r.1.1 ≠ 0 → read s es r.1.2 = r.2) ∧
    ∀ e ∈ es, e.1.1 ≠ 0 → ((1,e.1.2),e.2) ∈ rs

/-- Evaluate the same agreement and coverage obligations on a concrete field assignment. -/
def checkAgreement (s : MemorySnapshot) (es rs : List (Entry (ZMod p))) : Bool :=
  rs.all (fun r => r.1.1 == 0 || read s es r.1.2 == r.2) &&
    es.all (fun e => e.1.1 == 0 || rs.contains ((1,e.1.2),e.2))

theorem checkAgreement_iff (s : MemorySnapshot) (es rs : List (Entry (ZMod p))) :
    checkAgreement s es rs = true ↔ Agrees s es rs := by
  simp only [checkAgreement, Agrees, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq]
  simp only [or_iff_not_imp_left]

private theorem paid_eq {R : Type} [One R] (a b : Entry R) :
    paid a = ((b.1.2,b.2),1) ↔ a = ((1,b.1.2),b.2) := by
  rcases a with ⟨⟨on,k⟩,w⟩
  simp only [paid, Prod.mk.injEq]
  tauto

theorem boundaryCircuit_spec (s : MemorySnapshot) (x : Boundary n m (ZMod p)) :
    (boundaryCircuit s n m).Spec x ↔ Agrees s x.1.toList x.2.toList := by
  simp only [boundaryCircuit, FormalAssertion.conjunction, FormalAssertion.forEachWith_spec,
    readReceipt, FormalAssertion.contramap, readCircuit_spec, FiniteLookup.TaggedRows.publications_spec,
    FiniteLookup.TaggedRows.Contains, finalRows, publications, paid, asQuery, Vector.toList_ofFn,
    List.mem_ofFn, Agrees]
  constructor
  · rintro ⟨reads, covers⟩
    constructor
    · intro r member
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp member
      exact reads ⟨i,by simpa using hi⟩
    · intro e member on
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp member
      obtain ⟨j, eq⟩ := covers _ ⟨⟨i,by simpa using hi⟩,rfl⟩ on
      apply List.mem_iff_getElem.mpr
      refine ⟨j.val,by simp,?_⟩
      exact (paid_eq _ _).mp eq
  · rintro ⟨reads, covers⟩
    constructor
    · intro i
      exact reads _ (List.mem_iff_getElem.mpr ⟨i.val,by simp,rfl⟩)
    · rintro _ ⟨i,rfl⟩ on
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp
        (covers _ (List.mem_iff_getElem.mpr ⟨i.val,by simp,rfl⟩) on)
      refine ⟨⟨j,by simpa using hj⟩,?_⟩
      exact (paid_eq _ _).mpr eq

theorem boundaryCircuit_assumptions (s : MemorySnapshot) (x : Boundary n m (ZMod p)) :
    (boundaryCircuit s n m).Assumptions x :=
  ⟨(FormalAssertion.forEachWith_assumptions ..).mpr (fun _ => trivial),
    (finalRows m).publications_assumptions _⟩

variable [Fact (2 ^ 17 < p)]

/-- The native records represented by unit-weight receipts in the supported address window. -/
def nativeRecords (rs : List (Entry (ZMod p))) : List (MemLoc × BitVec 64) :=
  (rs.filterMap decodeSlot).filter (fun e => decide (e.1.busAddress < 2 ^ 48))

omit [Fact (2 ^ 17 < p)] in
private theorem fields_of_decoded {r : Entry (ZMod p)} {e : MemLoc × BitVec 64}
    (h : decodeSlot r = some e) : r.1.1 = 1 ∧ encode e.1 = r.1.2 ∧ Word.toBitVec64 r.2 = e.2 := by
  unfold decodeSlot at h
  split at h
  next valid => cases Option.some.inj h; exact ⟨valid.1,valid.2,rfl⟩
  next => contradiction

private theorem changes_covered (s : MemorySnapshot) (edits : List (MemLoc × BitVec 64)) :
    s.changes (s.applyPatch edits) ⊆ edits.map Prod.fst := by
  intro q changed
  have ne := ((MemorySnapshot.mem_changes_iff ..).mp changed).2
  by_contra absent
  apply ne
  clear changed ne
  induction edits with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    change s.read q = ((s.applyPatch rest).setWord e.1 e.2).read q
    rw [MemorySnapshot.read_setWord, ite_eq_right (Ne.symm absent.1)]
    exact ih absent.2

/-- Kernel soundness for the complete memory boundary: all represented final records
hold, and every other native location retains the source word. The target is decoded
from the private fields. The caller supplies neither an endpoint nor a minimality proof. -/
theorem checkFinal_of_agrees (s : MemorySnapshot) (es rs : List (Entry (ZMod p)))
    (checked : Agrees s es rs) : s.checkFinal (s.applyPatch (es.filterMap decodeSlot)) (nativeRecords rs) = true := by
  apply (MemorySnapshot.checkFinal_iff_changes ..).mpr
  constructor
  · intro e h
    obtain ⟨member, bound⟩ := List.mem_filter.mp h
    obtain ⟨r, used, decoded⟩ := List.mem_filterMap.mp member
    obtain ⟨active,key,value⟩ := fields_of_decoded decoded
    rw [← read_decodes s es e.1 (of_decide_eq_true bound), key, checked.1 r used (active ▸ one_ne_zero), value]
  · intro q changed
    have bound := ((MemorySnapshot.mem_changes_iff ..).mp changed).1
    obtain ⟨e, listed, rfl⟩ := List.mem_map.mp (changes_covered s _ changed)
    obtain ⟨r, hr, decoded⟩ := List.mem_filterMap.mp listed
    have on := (fields_of_decoded decoded).1
    have occurs := checked.2 r hr (on ▸ one_ne_zero)
    have same : ((1,r.1.2),r.2) = r := by rw [← on]
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨r,same ▸ occurs,decoded⟩,
      decide_eq_true bound⟩,rfl⟩

/-- Every complete, bounded native final inventory has a field opening at any
capacity that fits its changes. Receipts can include untouched or repeated words. -/
theorem agrees_of_checkFinal (s t : MemorySnapshot) {slots} (opened : s.openPatch? t n = some slots)
    (receipts : Vector (Option (MemLoc × BitVec 64)) m)
    (checked : s.checkFinal t (receipts.toList.filterMap id) = true)
    (bounded : ∀ r ∈ receipts.toList.filterMap id, r.1.busAddress < 2 ^ 48) :
    Agrees s (slots.map (encodeSlot (p := p))).toList (receipts.map encodeSlot).toList := by
  obtain ⟨values, cover⟩ := (MemorySnapshot.checkFinal_iff_changes ..).mp checked
  constructor
  · intro r member on
    obtain ⟨opt, mem, rfl⟩ := List.mem_map.mp (Vector.toList_map .. ▸ member)
    cases opt with
    | none => exact (on rfl).elim
    | some v =>
      have hv : v ∈ receipts.toList.filterMap id := List.mem_filterMap.mpr ⟨some v,mem,rfl⟩
      exact (read_encoded s t opened v.1 (bounded v hv)).trans (congrArg Soundness.Target.bitVecToWord (values v hv))
  · intro e member on
    obtain ⟨opt, mem, rfl⟩ := List.mem_map.mp (Vector.toList_map .. ▸ member)
    cases opt with
    | none => exact (on rfl).elim
    | some v =>
      have hv : v ∈ s.patch t := MemorySnapshot.openPatch?_entries opened ▸
        List.mem_filterMap.mpr ⟨some v,mem,rfl⟩
      obtain ⟨q, changed, rfl⟩ := List.mem_map.mp hv
      obtain ⟨r, receipt, same⟩ := List.mem_map.mp (cover changed)
      obtain ⟨opt, present, optEq⟩ := List.mem_filterMap.mp receipt
      change opt = some r at optEq
      subst opt
      rw [Vector.toList_map]
      refine List.mem_map.mpr ⟨some r,present,?_⟩
      obtain ⟨k,w⟩ := r
      dsimp only at same
      subst k
      have word := values _ receipt
      simpa only [encodeSlot, live] using congrArg (fun v => ((1,encode (p := p) q),Soundness.Target.bitVecToWord v)) word.symm

end SP1Clean.FinalMemoryChange
