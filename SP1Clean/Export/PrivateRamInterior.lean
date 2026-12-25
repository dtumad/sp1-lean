module

public import SP1Clean.Export.PrivateRamEndpoints

/-! # Excluding a genuine change from the interior of a physical interval

At a zero change bit the order check receives zero on both sides. At a genuine change the
certificate chooses either side of the interval. On the right the authenticated predecessor
allows a single inclusive 48-bit comparator to handle the exclusive upper endpoint.
-/

public section

open Clean

namespace SP1Clean.Export.PrivateRamByte
open Circuit Semantics FinalMemoryChange

variable {p : Nat} [Fact p.Prime] [Fact (2^17 < p)]

/-- One scheduled candidate, with a side bit to route a genuine change to the left or right. -/
structure Exclusion (F : Type) where
  /-- Complete change-point query on the common opening. -/
  cut : Cut F
  /-- One selects the lower boundary. Zero selects the upper boundary. -/
  left : F
deriving ProvableStruct
provable_struct_eval_lemmas Exclusion

/-- The already bound interval row and memory opening are shared by every candidate. -/
abbrev InteriorInput (n : Nat) := ProvablePair (EndsInput n) Exclusion

private def choose {R : Type} [One R] [Mul R] [Sub R] [Add R]
    (on side : R) (l r : fields 3 R) : fields 3 R :=
  Vector.ofFn fun i => on * (side*l[i] + (1-side)*r[i])

omit [Fact (2^17 < p)] in
private theorem choose_eq (on side : ZMod p) (active : IsBool on) (dir : IsBool side) (l r : fields 3 (ZMod p)) :
    choose on side l r = if on = 0 then 0 else if side = 1 then l else r := by
  rcases active with rfl | rfl <;> rcases dir with rfl | rfl <;> ext i hi <;> simp [choose]

omit [Fact (2^17 < p)] in
private theorem eval_choose (env : Environment (ZMod p)) (on side : Expression (ZMod p))
    (l r : Var (fields 3) (ZMod p)) :
    eval env (choose on side l r) = choose (env on) (env side) (eval env l) (eval env r) := by
  ext i hi
  simp [choose,circuit_norm]

private def RoutedOrder (e : Endpoints (ZMod p)) (v : Exclusion (ZMod p)) : Prop :=
  v.cut.bit ≠ 0 → if v.left = 1 then Word.toNat v.cut.point ≤ Word.toNat e.row.lower
    else Address.toNat e.last < Word.toNat v.cut.point

private theorem cut_facts (s : MemorySnapshot) {n : Nat} {slots : Opening n (ZMod p)} {c : Cut (ZMod p)}
    (ok : (cutCircuit s n).Spec (slots,c)) :
    IsBool c.bit ∧ (c.bit ≠ 0 → c.point = c.edge.after.address) := by
  have val := (cut_sound s ok).2.2
  change c.bit = if _ then _ else _ at val
  constructor
  · rw [val]; split <;> simp [IsBool]
  · intro live
    have h := ok.2
    change (if c.point = pointWord 0 ∨ c.point = pointWord (2^48) then c.bit = 0
      else c.point = c.edge.after.address ∧ c.bit = c.edge.changed) at h
    split at h
    · contradiction
    · exact h.1

private def Checks (e : Endpoints (ZMod p)) := Word.isU64 e.row.lower ∧ Word.toNat e.row.lower < 2^48 ∧ Address.Bounded e.last

private def arguments {R : Type} [One R] [Mul R] [Sub R] [Add R]
    (e : Endpoints R) (v : Exclusion R) : AddressOrder.Inputs R :=
  ⟨choose v.cut.bit v.left (addressDigits v.cut.edge.after.address) e.last,
   choose v.cut.bit v.left (addressDigits e.row.lower) (addressDigits v.cut.edge.before.address)⟩

private theorem order_facts (s : MemorySnapshot) {n : Nat} {slots : Opening n (ZMod p)} (e : Endpoints (ZMod p))
    (v : Exclusion (ZMod p)) (ends : Checks e) (cut : (cutCircuit s n).Spec (slots,v.cut)) (side : IsBool v.left) :
    AddressOrder.Assumptions (arguments e v) ∧ (AddressOrder.Spec (arguments e v) ↔ RoutedOrder e v) := by
  obtain ⟨bit,point⟩ := cut_facts s cut
  obtain ⟨before,after,next,_⟩ := cut.1
  have zero : Address.Bounded (0 : fields 3 (ZMod p)) := by intro i; simp
  simp only [arguments,choose_eq _ _ bit side,AddressOrder.Assumptions,AddressOrder.Spec,RoutedOrder]
  by_cases off : v.cut.bit = 0
  · simpa [off] using zero
  · rw [ite_eq_right off,ite_eq_right off]
    have same := point off
    have b : Word.toNat v.cut.edge.before.address < 2^48 := before.2.1
    have a : Word.toNat v.cut.edge.after.address < 2^48 := after.2.1
    change Word.toNat v.cut.edge.after.address = Word.toNat v.cut.edge.before.address + 1 at next
    by_cases left : v.left = 1
    · simp only [left,ite_true,same,imp_iff_right off]
      exact ⟨⟨addressDigits_bounded after.1,addressDigits_bounded ends.1⟩,by
        change (Address.toNat _ ≤ Address.toNat _) ↔ _
        rw [addressDigits_toNat a,addressDigits_toNat ends.2.1]⟩
    · simp only [left,ite_false,same,imp_iff_right off]
      exact ⟨⟨ends.2.2,addressDigits_bounded before.1⟩,by
        change (Address.toNat _ ≤ Address.toNat _) ↔ _
        rw [addressDigits_toNat b,next]
        omega⟩

private def orderFor (n : Nat) : FormalAssertion (ZMod p) (InteriorInput n) :=
  AddressOrder.circuit.contramap (fun x => arguments x.1.2 x.2) (fun x => arguments x.1.2 x.2)
    (fun env x => by simp only [arguments,circuit_norm,eval_choose,eval_addressDigits])

/-- Compare a classified cut with the endpoints of one row. The cut classification
can be shared by all rows in a publication batch. -/
def routeCircuit (s : MemorySnapshot) (n : Nat) : FormalAssertion (ZMod p) (InteriorInput n) where
  main x := do
    assertion assertBool x.2.left
    assertion (orderFor n) x
  Assumptions x := Checks x.1.2 ∧ (cutCircuit s n).Spec (x.1.1,x.2.cut)
  Spec x := IsBool x.2.left ∧ RoutedOrder x.1.2 x.2
  soundness := by
    circuit_proof_start
    subst input
    obtain ⟨side,order⟩ := h_holds
    have ready := order_facts s _ _ h_assumptions.1 h_assumptions.2 side
    exact ⟨⟨side,ready.2.mp (order ready.1)⟩,Or.inr ready.1⟩
  completeness := by
    circuit_proof_start
    subst input
    obtain ⟨side,routed⟩ := h_spec
    have ready := order_facts s _ _ h_assumptions.1 h_assumptions.2 side
    exact ⟨side,ready.1,ready.2.mpr routed⟩

theorem route_assumptions (s : MemorySnapshot) {n : Nat} {x : InteriorInput n (ZMod p)}
    (ends : (endsCircuit s n).Spec x.1) (cut : (cutCircuit s n).Spec (x.1.1,x.2.cut)) :
    (routeCircuit s n).Assumptions x :=
  ⟨(ends_bounds s ends).1, cut⟩

/-- Classify one candidate and check its position relative to this row. -/
def interiorCircuit (s : MemorySnapshot) (n : Nat) : FormalAssertion (ZMod p) (InteriorInput n) where
  main x := do
    assertion (cutCircuit s n) (x.1.1,x.2.cut)
    assertion (routeCircuit s n) x
  Assumptions x := Checks x.1.2
  Spec x := (cutCircuit s n).Spec (x.1.1,x.2.cut) ∧ (routeCircuit s n).Spec x
  soundness := by
    circuit_proof_start
    subst input
    have cut := h_holds.1 trivial
    exact ⟨⟨cut,h_holds.2 ⟨h_assumptions,cut⟩⟩,Or.inr trivial,Or.inr ⟨h_assumptions,cut⟩⟩
  completeness := by
    circuit_proof_start
    subst input
    exact ⟨⟨trivial,h_spec.1⟩,⟨h_assumptions,h_spec.1⟩,h_spec.2⟩

/-- A row may reuse the cut classification exactly when it also supplies its own route. -/
theorem interior_spec (s : MemorySnapshot) {n : Nat} (x : InteriorInput n (ZMod p)) :
    (interiorCircuit s n).Spec x ↔ (cutCircuit s n).Spec (x.1.1,x.2.cut) ∧ (routeCircuit s n).Spec x :=
  Iff.rfl

/-- Witness for ruling an arbitrary scheduled point out of the open interval. -/
@[expose] def populateExclusion (t : MemorySnapshot) (r : MemoryInterval) (a : Nat) : Exclusion (ZMod p) :=
  ⟨populateCut t a, if a ≤ r.lower then 1 else 0⟩

/-- Run the two physical endpoints and every interior test against one opening and one row. -/
@[expose] def batchCircuit (s : MemorySnapshot) (n m : Nat) :
    FormalAssertion (ZMod p) (ProvablePair (EndsInput n) (ProvableVector Exclusion m)) :=
  ((endsCircuit s n).contramap (J := ProvablePair (EndsInput n) (ProvableVector Exclusion m)) Prod.fst Prod.fst (fun _ _ => by simp only [circuit_norm])).andThen
    ((interiorCircuit s n).forEachWith m) (fun x ok => (FormalAssertion.forEachWith_assumptions ..).mpr fun _ =>
      by exact (ends_bounds s (x := x.1) ok).1)

theorem batch_assumptions (s : MemorySnapshot) {n m : Nat}
    (x : ProvablePair (EndsInput n) (ProvableVector Exclusion m) (ZMod p)) : (batchCircuit s n m).Assumptions x :=
  endsCircuit_assumptions s _

/-- A passing batch rules out every queried genuine cut strictly between its physical
endpoints. The claim holds for arbitrary field openings and signed field inputs. -/
theorem batch_excludes (s : MemorySnapshot) {n m : Nat}
    {x : ProvablePair (EndsInput n) (ProvableVector Exclusion m) (ZMod p)} (ok : (batchCircuit s n m).Spec x)
    (i : Fin m) :
    let a := Word.toNat x.2[i].cut.point
    let ram := (s.applyPatch (x.1.1.toList.filterMap decodeSlot)).memory
    a ∈ ram.changePoints (2^48) → ¬ (Word.toNat x.1.2.row.lower < a ∧ a < Word.toNat x.1.2.row.upper) := by
  intro a ram cut inside
  have last := (ends_bounds s ok.1).2
  obtain ⟨checked,_,routed⟩ := (FormalAssertion.forEachWith_spec ..).mp ok.2 i
  have bit := (cut_sound s checked).2.2
  change x.2[i].cut.bit = if a ∈ ram.changePoints (2^48) then 1 else 0 at bit
  have live : x.2[i].cut.bit ≠ 0 := by rw [bit,ite_eq_left cut]; exact one_ne_zero
  specialize routed live
  change (if x.2[i].left = 1 then a ≤ Word.toNat x.1.2.row.lower else Address.toNat x.1.2.last < a) at routed
  split at routed <;> omega

private theorem exclusion_complete (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (r : MemoryInterval) (member : r ∈ t.memory.intervals (2^48)) (a : Nat) (inside : a ≤ 2^48) :
    (interiorCircuit (p := p) s n).Spec ((slots.map encodeSlot,populateEnds t r),populateExclusion t r a) := by
  obtain ⟨span,width,_,_,_,interior⟩ := (ByteMemory.mem_intervals_iff ..).mp member
  obtain ⟨lo,_⟩ := r.encode_endpoints (p := p) (by omega) (by omega)
  have atPoint := endpoint_toNat (p := p) a (by omega)
  have last := Address.toNat_ofNat (p := p) (r.upper-1) (by omega)
  refine ⟨cut_complete s t opened inside,by change IsBool (if a ≤ r.lower then (1 : ZMod p) else 0); split <;> simp [IsBool],?_⟩
  intro active
  change (populateCut (p := p) t a).bit ≠ 0 at active
  rw [populateCut_bit] at active
  have changed : a ∈ t.memory.changePoints (2^48) := by by_contra h; simp only [ite_eq_right h,ne_eq,not_true_eq_false] at active
  have outside := interior a changed
  change (if (if a ≤ r.lower then (1 : ZMod p) else 0) = 1 then Word.toNat (populateCut (p := p) t a).point ≤ Word.toNat r.encode.lower
    else Address.toNat (Address.ofNat (p := p) (r.upper-1)) < Word.toNat (populateCut (p := p) t a).point)
  rw [populateCut_point]
  rw [lo,last]
  change Word.toNat (pointWord (p := p) a) = a at atPoint
  rw [atPoint]
  by_cases left : a ≤ r.lower <;> simp [left]
  omega

/-- Every genuine row passes for every bounded schedule, including repeated or unrelated
candidates and the two sentinel queries. -/
theorem batch_complete (s t : MemorySnapshot) {n m : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (r : MemoryInterval) (member : r ∈ t.memory.intervals (2^48)) (schedule : Vector Nat m)
    (inside : ∀ i : Fin m, schedule[i] ≤ 2^48) :
    (batchCircuit (p := p) s n m).Spec ((slots.map encodeSlot,populateEnds t r),schedule.map (populateExclusion t r)) := by
  refine ⟨ends_complete s t opened r member,(FormalAssertion.forEachWith_spec ..).mpr ?_⟩
  intro i
  simpa only [Fin.getElem_fin,Vector.getElem_map] using exclusion_complete (p := p) s t opened r member _ (inside i)

end SP1Clean.Export.PrivateRamByte
