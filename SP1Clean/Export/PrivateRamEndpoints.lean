module

public import SP1Clean.Export.PrivateRamCut
public import SP1Clean.Native.Operations.MemoryRank
public import SP1Clean.Native.Operations.AddressOrder
public import SP1Clean.Native.Operations.WordRangeCheck
import SP1Clean.Math.WordEquality
public import SP1Clean.Semantics.Memory.MemoryTable

/-! # Authenticate a native RAM interval's physical endpoints

The nine provider fields contain two four-limb addresses and a byte value. The
inclusive last byte has an ordinary 48-bit address even when the exclusive endpoint
is one past RAM. Its successor and the order check enforce a nonempty interval.
-/

public section

open Clean

namespace SP1Clean.Export.PrivateRamByte
open Circuit Semantics FinalMemoryChange

variable {p : Nat} [Fact p.Prime] [Fact (2^17 < p)]

/-- Witness fields accompanying one native interval request. -/
structure Endpoints (F : Type) where
  /-- Exact native row, including its exclusive upper endpoint. -/
  row : MemoryIntervalRow F
  /-- Auxiliary word bytes for reading the interval value at its first address. -/
  octets : Vector F 8
  /-- Adjacent bytes used to authenticate the left boundary. -/
  left : Edge F
  /-- Adjacent bytes used to authenticate the right boundary. -/
  right : Edge F
  /-- Three ordinary address limbs of the last included byte. -/
  last : fields 3 F
deriving ProvableStruct
provable_struct_eval_lemmas Endpoints

/-- Public-capacity memory changes and a private interval request. -/
abbrev EndsInput (n : Nat) := ProvablePair (Opening n) Endpoints

private def first {R : Type} (e : Endpoints R) : Probe R := ⟨e.row.lower,e.row.value,e.octets⟩

private def expected (point sentinel : Word (ZMod p)) : ZMod p := if point = sentinel then 0 else 1

omit [Fact (2^17 < p)] in
private theorem complement (a b : Word (ZMod p)) :
    (1 - (if a = b then 1 else 0) : ZMod p) = expected a b := by
  by_cases same : a = b <;> simp [same,expected]

/-- Boundary witnesses share the physical row with the value read, order and rank checks. -/
def EndsValid (s : MemorySnapshot) {n : Nat} (x : EndsInput n (ZMod p)) : Prop :=
  let e := x.2
  Valid s (x.1,first e) ∧
    (cutCircuit s n).Spec (x.1,⟨e.row.lower,expected e.row.lower (pointWord 0),e.left⟩) ∧
    (cutCircuit s n).Spec (x.1,⟨e.row.upper,expected e.row.upper (pointWord (2^48)),e.right⟩) ∧
    Address.Bounded e.last ∧ Word.toNat e.row.lower ≤ Address.toNat e.last ∧
    Word.toNat e.row.upper = Address.toNat e.last + 1

omit [Fact (2^17 < p)] in
private theorem eval_asWord (env : Environment (ZMod p)) (a : Var (fields 3) (ZMod p)) :
    eval env (Address.asWord a) = Address.asWord (eval env a) := by simp [Address.asWord,circuit_norm]

private abbrev BoundaryInput (n : Nat) := ProvablePair (Opening n) (ProvablePair Word Edge)

private def requireCut (s : MemorySnapshot) (n : Nat) (sentinel : Word (ZMod p)) :
    FormalAssertion (ZMod p) (BoundaryInput n) where
  main x := do
    let eq ← Gadgets.IsEqual.circuit (α := Word) (x.2.1,const (M := Word) sentinel)
    assertion (cutCircuit s n) (x.1,⟨x.2.1,1-eq,x.2.2⟩)
  Spec x := (cutCircuit s n).Spec (x.1,⟨x.2.1,expected x.2.1 sentinel,x.2.2⟩)
  soundness := by
    circuit_proof_start [Gadgets.IsEqual.circuit,Gadgets.IsEqual.Assumptions,Gadgets.IsEqual.Spec]
    subst input
    obtain ⟨eq,cut⟩ := h_holds
    refine ⟨?_,Or.inr trivial⟩
    simpa [eq,complement] using cut trivial
  completeness := by
    circuit_proof_start [Gadgets.IsEqual.circuit,Gadgets.IsEqual.Assumptions,Gadgets.IsEqual.Spec]
    subst input
    refine ⟨trivial,?_⟩
    simpa [h_env,complement] using h_spec

private abbrev Span := ProvablePair (ProvablePair Word Word) (fields 3)

private def spanCircuit : FormalAssertion (ZMod p) Span where
  main x := do
    assertion WordRangeCheck.circuit (Address.asWord x.2)
    assertion AddressOrder.circuit ⟨addressDigits x.1.1,x.2⟩
    let stop ← MemoryRank.circuit x.2
    assertion (Gadgets.Equality.circuit Word) (stop,x.1.2)
  computableWitnesses := by computable_witnesses [addressDigits,Address.asWord]
  Assumptions x := Word.isU64 x.1.1 ∧ Word.toNat x.1.1 < 2^48 ∧ Word.isU64 x.1.2
  Spec x := Address.Bounded x.2 ∧ Word.toNat x.1.1 ≤ Address.toNat x.2 ∧ Word.toNat x.1.2 = Address.toNat x.2 + 1
  soundness := by
    circuit_proof_start [WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,
      AddressOrder.circuit,AddressOrder.Assumptions,AddressOrder.Spec,MemoryRank.circuit,eval_addressDigits,eval_asWord]
    subst input
    obtain ⟨word,within,_⟩ := h_assumptions
    obtain ⟨bounded,order,rank,same⟩ := h_holds
    have last := Address.bounded_of_isU64_asWord bounded
    have le := order ⟨addressDigits_bounded word,last⟩
    have stop := (rank last).2
    rw [same] at stop
    exact ⟨last,(addressDigits_toNat within) ▸ le,stop⟩
  completeness := by
    circuit_proof_start [WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,
      AddressOrder.circuit,AddressOrder.Assumptions,AddressOrder.Spec,MemoryRank.circuit,eval_addressDigits,eval_asWord]
    subst input
    obtain ⟨word,within,upper⟩ := h_assumptions
    obtain ⟨last,order,stop⟩ := h_spec
    have rank := h_env last
    refine ⟨Address.isU64_asWord last,⟨⟨addressDigits_bounded word,last⟩,?_⟩,last,?_⟩
    · exact (addressDigits_toNat within).le.trans order
    · exact Word.eq_of_toNat_eq rank.1 upper (rank.2.trans stop.symm)

private def observations (s : MemorySnapshot) (n : Nat) : FormalAssertion (ZMod p) (EndsInput n) :=
  ((circuit s n).contramap (fun x => (x.1,first x.2)) (fun x => (x.1,first x.2))
    (fun _ _ => by simp [first,circuit_norm])).conjunction
    (((requireCut s n (pointWord 0)).contramap (fun x => (x.1,x.2.row.lower,x.2.left))
      (fun x => (x.1,x.2.row.lower,x.2.left)) (fun _ _ => by simp only [circuit_norm])).conjunction
     ((requireCut s n (pointWord (2^48))).contramap (fun x => (x.1,x.2.row.upper,x.2.right))
      (fun x => (x.1,x.2.row.upper,x.2.right)) (fun _ _ => by simp only [circuit_norm])))

private def span {R : Type} {n : Nat} (x : EndsInput n R) : Span R := ((x.2.row.lower,x.2.row.upper),x.2.last)

/-- Check the claimed row's value and both maximality boundaries on one fixed-capacity opening. -/
def endsCircuit (s : MemorySnapshot) (n : Nat) : FormalAssertion (ZMod p) (EndsInput n) :=
  (observations s n).andThen (spanCircuit.contramap span span (fun _ _ => by simp only [span,circuit_norm]))
    (fun x checks => ⟨checks.1.1,checks.1.2.1,(cut_sound s checks.2.2).1⟩)

theorem endsCircuit_spec (s : MemorySnapshot) {n : Nat} (x : EndsInput n (ZMod p)) :
    (endsCircuit s n).Spec x ↔ EndsValid s x := by
  constructor
  · rintro ⟨⟨v,l,r⟩,last,order,stop⟩
    exact ⟨v,l,r,last,order,stop⟩
  · rintro ⟨v,l,r,last,order,stop⟩
    exact ⟨⟨v,l,r⟩,last,order,stop⟩

/-- Bound the lower endpoint and recover the inclusive last byte for interior comparisons. -/
theorem ends_bounds (s : MemorySnapshot) {n : Nat} {x : EndsInput n (ZMod p)}
    (ok : (endsCircuit s n).Spec x) :
    (Word.isU64 x.2.row.lower ∧ Word.toNat x.2.row.lower < 2^48 ∧ Address.Bounded x.2.last) ∧
    Word.toNat x.2.row.upper = Address.toNat x.2.last + 1 := by
  obtain ⟨lower, _, _, last, _, stop⟩ := (endsCircuit_spec s x).mp ok
  exact ⟨⟨lower.1, lower.2.1, last⟩, stop⟩

/-- The parent derives the order and successor preconditions from the authenticated queries. -/
theorem endsCircuit_assumptions (s : MemorySnapshot) {n : Nat} (x : EndsInput n (ZMod p)) :
    (endsCircuit s n).Assumptions x := ⟨trivial,trivial,trivial⟩

omit [Fact (2^17 < p)] in
private theorem required_boundary {pt sentinel : Word (ZMod p)} {C : Prop} [Decidable C]
    (ok : expected pt sentinel = if C then 1 else 0) : pt = sentinel ∨ C := by
  by_cases h : pt = sentinel
  · exact Or.inl h
  · exact Or.inr (by by_contra absent; simp [expected,h,absent] at ok)

private theorem encode_point {a : Word (ZMod p)} (bounded : Word.isU64 a) :
    pointWord (Word.toNat a) = a :=
  Word.eq_of_toBitVec64_eq (Word.isU64_ofBitVec64 _) bounded (Word.toBitVec64_ofBitVec64 _)

/-- Once the arithmetic endpoint assertion passes, the sole remaining requirement for
membership in the native provider is the absence of an interior change. -/
theorem native_iff_noInterior (s : MemorySnapshot) {n : Nat} {x : EndsInput n (ZMod p)}
    (ok : (endsCircuit s n).Spec x) :
    let m := (s.applyPatch (x.1.toList.filterMap decodeSlot)).memory
    (m.fixedTable (p := p) (2^48)).Spec x.2.row ↔ ∀ a ∈ m.changePoints (2^48),
      ¬ (Word.toNat x.2.row.lower < a ∧ a < Word.toNat x.2.row.upper) := by
  intro m
  obtain ⟨v,l,r,_,order,stop⟩ := (endsCircuit_spec ..).mp ok
  obtain ⟨lc,_,value⟩ := sound s v
  obtain ⟨_,_,startBit⟩ := cut_sound s l
  obtain ⟨uc,limit,endBit⟩ := cut_sound s r
  let lo := Word.toNat x.2.row.lower
  let hi := Word.toNat x.2.row.upper
  have start : lo = 0 ∨ lo ∈ m.changePoints (2^48) := (required_boundary startBit).imp_left
    (fun eq => (congrArg Word.toNat eq).trans (endpoint_toNat _ (by decide)))
  have finish : hi = 2^48 ∨ hi ∈ m.changePoints (2^48) := (required_boundary endBit).imp_left
    (fun eq => (congrArg Word.toNat eq).trans (endpoint_toNat _ (by decide)))
  rw [m.fixedTable_spec]
  constructor
  · rintro ⟨row,member,eq⟩
    obtain ⟨_,width⟩ := m.intervals_bounds _ row member
    obtain ⟨lower,upper⟩ := row.encode_endpoints (p := p)
      (by have := (m.intervals_bounds _ row member).1; omega) (by omega)
    rw [eq] at lower upper
    simpa only [lower,upper] using ((ByteMemory.mem_intervals_iff ..).mp member).2.2.2.2.2
  · intro interior
    let row : MemoryInterval := ⟨lo,hi,m.read lo⟩
    have member : row ∈ m.intervals (2^48) := (ByteMemory.mem_intervals_iff ..).mpr
      ⟨by change Word.toNat x.2.row.lower < Word.toNat x.2.row.upper; omega,limit,rfl,start,finish,interior⟩
    refine ⟨row,member,?_⟩
    change MemoryIntervalRow.mk (pointWord lo) (pointWord hi) ((m.read lo).toNat : ZMod p) = _
    exact (MemoryIntervalRow.mk.injEq ..).mpr ⟨encode_point lc,encode_point uc,value.symm⟩

/-- Honest endpoint auxiliaries for the complete native interval row. -/
@[expose] def populateEnds (t : MemorySnapshot) (r : MemoryInterval) : Endpoints (ZMod p) :=
  ⟨r.encode,(populate t r.encode.lower).octets,(populateCut t r.lower).edge,(populateCut t r.upper).edge,
    Address.ofNat (r.upper-1)⟩

private theorem boundary_complete (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    {a b : Nat} (inside : a ≤ 2^48) (bound : b ≤ 2^48) (absent : b ∉ t.memory.changePoints (2^48))
    (maximal : a = b ∨ a ∈ t.memory.changePoints (2^48)) :
    (cutCircuit (p := p) s n).Spec (slots.map encodeSlot,
      ⟨pointWord a,expected (pointWord a) (pointWord b),(populateCut t a).edge⟩) := by
  have eq : pointWord (p := p) a = pointWord b ↔ a = b := by
    constructor
    · intro h
      simpa only [pointWord,endpoint_toNat _ (by omega : a < 2^64),endpoint_toNat _ (by omega : b < 2^64)]
        using congrArg Word.toNat h
    · rintro rfl
      rfl
  have label : expected (pointWord (p := p) a) (pointWord b) = (populateCut (p := p) t a).bit := by
    rw [populateCut_bit]
    simp only [expected,eq]
    rcases maximal with rfl | cut
    · simp only [ite_true,ite_eq_right absent]
    · have ne : a ≠ b := fun same => absent (same ▸ cut)
      simp only [ite_eq_right ne,ite_eq_left cut]
  rw [label, ← populateCut_point (p := p) t a]
  exact cut_complete s t opened inside

/-- Every eligible native RAM provider row supplies passing endpoint auxiliaries under the same
capacity as the original memory opening. -/
theorem ends_complete (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (r : MemoryInterval) (member : r ∈ t.memory.intervals (2^48)) :
    (endsCircuit (p := p) s n).Spec (slots.map encodeSlot,populateEnds t r) := by
  obtain ⟨lt,inside,value,start,finish,_⟩ := (ByteMemory.mem_intervals_iff ..).mp member
  obtain ⟨lo,hi⟩ := r.encode_endpoints (p := p) (by omega) (by omega)
  have last := Address.toNat_ofNat (p := p) (r.upper-1) (by omega)
  apply (endsCircuit_spec ..).mpr
  refine ⟨?_,boundary_complete s t opened (by omega) (by decide) (by simp) start,
    boundary_complete s t opened inside le_rfl (by simp) finish,Address.bounded_ofNat _,?_,?_⟩
  · have byte := complete s t opened r.encode.lower (Word.isU64_ofBitVec64 _) (by omega)
    change Valid s (slots.map encodeSlot,⟨r.encode.lower,(r.value.toNat : ZMod p),_⟩)
    rw [value,← lo]
    exact byte
  · change Word.toNat r.encode.lower ≤ Address.toNat (Address.ofNat (p := p) (r.upper-1))
    rw [lo,last]; omega
  · change Word.toNat r.encode.upper = Address.toNat (Address.ofNat (p := p) (r.upper-1)) + 1
    rw [hi,last]; omega

end SP1Clean.Export.PrivateRamByte
