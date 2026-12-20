module

public import SP1Clean.Export.PrivateRamEdge
public import SP1Clean.Semantics.Memory.MemoryTable

/-! # Change points over the closed RAM endpoint window

The native interval payload can name zero and the exclusive upper endpoint. Neither
is an interior change. Interior queries bind their exact field address to an authenticated
pair of adjacent bytes. The same circuit accepts all three cases.
-/

public section

open Clean

namespace SP1Clean.Export.PrivateRamByte
open Circuit Semantics FinalMemoryChange

variable {p : Nat} [Fact p.Prime] [Fact (2^17 < p)]

/-- A queried endpoint, its claimed change bit, and the adjacent-byte witness. -/
structure Cut (F : Type) where
  /-- Complete address from the physical payload or candidate schedule. -/
  point : Word F
  /-- One exactly when the queried point splits the native interval table. -/
  bit : F
  /-- An interior pair from the same memory opening. -/
  edge : Edge F
deriving ProvableStruct
provable_struct_eval_lemmas Cut

/-- A cut uses the same private word slots as the read and finalizer assertions. -/
abbrev CutInput (n : Nat) := ProvablePair (Opening n) Cut

/-- Canonical representation of a RAM endpoint in the physical four-limb layout. -/
@[expose] def pointWord (a : Nat) : Word (ZMod p) := Word.ofBitVec64 (BitVec.ofNat 64 a)

/-- Sentinels carry a zero bit. Other points use the edge ending at their own address. -/
@[expose] def Routed (c : Cut (ZMod p)) : Prop :=
  if c.point = pointWord 0 ∨ c.point = pointWord (2^48) then c.bit = 0
  else c.point = c.edge.after.address ∧ c.bit = c.edge.changed

omit [Fact (2^17 < p)] in
private theorem route {pt after lo hi : Word (ZMod p)} {z m eq bit changed : ZMod p}
    (zero : z = if pt = lo then 1 else 0) (maximum : m = if pt = hi then 1 else 0)
    (equal : eq = if pt = after then 1 else 0) :
    ((1-z)*(1-m)*(1-eq) = 0 ∧ bit = (1-z)*(1-m)*changed) ↔
      if pt = lo ∨ pt = hi then bit = 0 else pt = after ∧ bit = changed := by
  subst z m eq
  split_ifs <;> simp_all

/-- A total change-point assertion for the two boundary sentinels and every interior byte. -/
@[expose] def cutCircuit (s : MemorySnapshot) (n : Nat) : FormalAssertion (ZMod p) (CutInput n) where
  main x := do
    assertion (edgeCircuit s n) (x.1,x.2.edge)
    let z ← Gadgets.IsEqual.circuit (α := Word) (x.2.point,const (M := Word) (pointWord 0))
    let m ← Gadgets.IsEqual.circuit (α := Word) (x.2.point,const (M := Word) (pointWord (2^48)))
    let eq ← Gadgets.IsEqual.circuit (α := Word) (x.2.point,x.2.edge.after.address)
    let inner := (1-z)*(1-m)
    assertZero (inner*(1-eq))
    x.2.bit === inner*x.2.edge.changed
  Spec x := EdgeValid s (x.1,x.2.edge) ∧ Routed x.2
  soundness := by
    circuit_proof_start [Gadgets.IsEqual.circuit,Gadgets.IsEqual.Assumptions,Gadgets.IsEqual.Spec]
    subst input
    obtain ⟨edge,z,m,eq,h₁,h₂⟩ := h_holds
    refine ⟨⟨edge trivial,?_⟩,Or.inr trivial⟩
    simpa [Routed] using (route z m eq).mp ⟨h₁,h₂⟩
  completeness := by
    circuit_proof_start [Gadgets.IsEqual.circuit,Gadgets.IsEqual.Assumptions,Gadgets.IsEqual.Spec]
    subst input
    obtain ⟨z,m,eq⟩ := h_env
    refine ⟨⟨trivial,h_spec.1⟩,(route z m eq).mpr ?_⟩
    simpa [Routed] using h_spec.2

private theorem point_val {a : Nat} (h : a < 2^64) : Word.toNat (pointWord (p := p) a) = a :=
  endpoint_toNat _ h

/-- Every accepted query has a canonical endpoint at most one past the last byte, and
the claimed bit is exactly native change-point membership in the reconstructed RAM. -/
theorem cut_sound (s : MemorySnapshot) {n : Nat} {x : CutInput n (ZMod p)} (h : (cutCircuit s n).Spec x) :
    let m := (s.applyPatch (x.1.toList.filterMap decodeSlot)).memory
    Word.isU64 x.2.point ∧ Word.toNat x.2.point ≤ 2^48 ∧
      x.2.bit = if Word.toNat x.2.point ∈ m.changePoints (2^48) then 1 else 0 := by
  intro m
  obtain ⟨edge,routed⟩ := h
  obtain ⟨_,cut⟩ := edge_sound s edge
  have actual := sound s edge.2.1
  unfold Routed at routed
  split at routed
  next sentinel =>
    rcases sentinel with left | right
    · rw [left,point_val (by decide),routed]
      exact ⟨Word.isU64_ofBitVec64 _,by decide,by simp⟩
    · rw [right,point_val (by decide),routed]
      exact ⟨Word.isU64_ofBitVec64 _,le_rfl,by simp⟩
  next interior =>
    rw [routed.1,routed.2]
    exact ⟨actual.1,actual.2.1.le,cut⟩

private def representative (a : Nat) := if a = 0 ∨ a = 2^48 then 1 else a

private theorem representative_bounds {a : Nat} (inside : a ≤ 2^48) :
    0 < representative a ∧ representative a < 2^48 := by
  unfold representative
  split <;> omega

/-- Produce the two byte witnesses from the honest memory. At a sentinel, the fixed
first pair supplies the auxiliary edge. -/
def populateCut (t : MemorySnapshot) (a : Nat) : Cut (ZMod p) :=
  let b := representative a
  let label := fun k => if k ∈ t.memory.changePoints (2^48) then (1 : ZMod p) else 0
  ⟨pointWord a,label a,⟨populate t (pointWord (b-1)),populate t (pointWord b),label b⟩⟩

omit [Fact (2^17 < p)] in
/-- The auxiliary edge chosen for a sentinel leaves the requested point intact. -/
theorem populateCut_point (t : MemorySnapshot) (a : Nat) :
    (populateCut (p := p) t a).point = pointWord a := by rfl

omit [Fact (2^17 < p)] in
/-- The generated bit records membership at the requested address, including both sentinels. -/
theorem populateCut_bit (t : MemorySnapshot) (a : Nat) :
    (populateCut (p := p) t a).bit = if a ∈ t.memory.changePoints (2^48) then 1 else 0 := by rfl

/-- Every native endpoint, including the upper sentinel, has a passing certificate
with its original change bit and the same public source and capacities. -/
theorem cut_complete (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    {a : Nat} (inside : a ≤ 2^48) : (cutCircuit (p := p) s n).Spec (slots.map encodeSlot,populateCut t a) := by
  have bounds := representative_bounds inside
  have prev : Word.toNat (pointWord (p := p) (representative a - 1)) = representative a - 1 := point_val (by omega)
  have next : Word.toNat (pointWord (p := p) (representative a)) = representative a := point_val (by omega)
  constructor
  · have checked := edge_complete s t opened (pointWord (p := p) (representative a - 1)) (pointWord (representative a))
      (Word.isU64_ofBitVec64 _) (Word.isU64_ofBitVec64 _) (by rw [next]; exact bounds.2) (by rw [next,prev]; omega)
    rw [next] at checked
    exact checked
  · change Routed (populateCut t a)
    unfold Routed
    have eq (k : Nat) (hk : k ≤ 2^48) : pointWord (p := p) a = pointWord k ↔ a = k := by
      constructor
      · intro h
        simpa only [point_val (by omega : a < 2^64),point_val (by omega : k < 2^64)] using congrArg Word.toNat h
      · rintro rfl
        rfl
    simp only [populateCut,eq 0 (by decide),eq (2^48) le_rfl]
    split
    next h => rcases h with rfl | rfl <;> simp
    next h => simp only [representative,ite_eq_right h,populate,and_self]

end SP1Clean.Export.PrivateRamByte
