module

public import SP1Clean.Export.PrivateRamByte
public import SP1Clean.Native.Operations.AddressSuccessor
public import SP1Clean.Semantics.Memory.PatchIntervals

/-! # Adjacent-byte changes in privately opened RAM

The native interval partition splits precisely where successive bytes differ. The two
queries below share the private word opening. Both address and value come from the
authenticated byte requests, including the carry into the next word or address limb.
-/

public section

open Clean

namespace SP1Clean.Export.PrivateRamByte
open Circuit Semantics FinalMemoryChange

variable {p : Nat} [Fact p.Prime] [Fact (2^17 < p)]

/-- Two private byte reads and their claimed change bit. -/
structure Edge (F : Type) where
  /-- The byte immediately before the candidate address. -/
  before : Probe F
  /-- The byte at the candidate address. -/
  after : Probe F
  /-- One at a true change, zero at an equal neighbor. -/
  changed : F
deriving ProvableStruct
provable_struct_eval_lemmas Edge

/-- The same sparse opening authenticates both sides of the candidate. -/
abbrev EdgeInput (n : Nat) := ProvablePair (Opening n) Edge

/-- The low three limbs used by the native address gadgets. -/
@[expose] def addressDigits {R : Type} (a : Word R) : fields 3 R := #v[a[0],a[1],a[2]]

omit [Fact (2^17 < p)] in
/-- Evaluating the selected limbs commutes with the projection. -/
theorem eval_addressDigits (env : Environment (ZMod p)) (a : Var Word (ZMod p)) :
    eval env (addressDigits a) = addressDigits (eval env a) := by simp [addressDigits,circuit_norm]

omit [Fact (2^17 < p)] in
/-- A canonical physical word supplies canonical address limbs. -/
theorem addressDigits_bounded {a : Word (ZMod p)} (ok : Word.isU64 a) : Address.Bounded (addressDigits a) := by
  intro i
  fin_cases i
  · exact ok 0
  · exact ok 1
  · exact ok 2

omit [Fact (2^17 < p)] in
/-- The three limbs retain the entire value in the RAM byte window. -/
theorem addressDigits_toNat {a : Word (ZMod p)} (h : Word.toNat a < 2^48) :
    Address.toNat (addressDigits a) = Word.toNat a := by
  simp only [addressDigits,Address.toNat,Word.toNat_def,circuit_norm] at *
  omega

/-- A change label for two adjacent authentic byte queries. -/
@[expose] def EdgeValid (s : MemorySnapshot) {n : Nat} (x : EdgeInput n (ZMod p)) : Prop :=
  Valid s (x.1,x.2.before) ∧ Valid s (x.1,x.2.after) ∧
    Word.toNat x.2.after.address = Word.toNat x.2.before.address + 1 ∧
    x.2.changed = if x.2.before.value = x.2.after.value then 0 else 1

/-- Classify an interior edge using the exact address successor and two bounded RAM reads. -/
@[expose] def edgeCircuit (s : MemorySnapshot) (n : Nat) : FormalAssertion (ZMod p) (EdgeInput n) where
  main x := do
    assertion (circuit s n) (x.1,x.2.before)
    assertion (circuit s n) (x.1,x.2.after)
    let next ← AddressSuccessor.circuit (addressDigits x.2.before.address)
    assertion (Gadgets.Equality.circuit (fields 3)) (next,addressDigits x.2.after.address)
    let eq ← Gadgets.IsZeroField.circuit (x.2.before.value - x.2.after.value)
    x.2.changed === 1 - eq
  computableWitnesses := by computable_witnesses [addressDigits, AddressSuccessor.circuit, AddressSuccessor.advance]
  Spec := EdgeValid s
  soundness := by
    circuit_proof_start [AddressSuccessor.circuit,Gadgets.IsZeroField.circuit,eval_addressDigits]
    subst input
    obtain ⟨left,right,step,atNext,eq,flag⟩ := h_holds
    have l := left trivial
    have r := right trivial
    have inc := (step (addressDigits_bounded l.1)).value
    rw [atNext,addressDigits_toNat l.2.1,addressDigits_toNat r.2.1] at inc
    refine ⟨⟨l,r,inc,?_⟩,Or.inr trivial,Or.inr trivial⟩
    rw [flag,eq]
    simp only [sub_eq_zero]
    split <;> simp
  completeness := by
    circuit_proof_start [AddressSuccessor.circuit,Gadgets.IsZeroField.circuit,eval_addressDigits]
    subst input
    obtain ⟨l,r,inc,flag⟩ := h_spec
    obtain ⟨step,eq⟩ := h_env
    have ready := addressDigits_bounded l.1
    have succ := step ready
    have nextVal := succ.value.trans (congrArg (· + 1) (addressDigits_toNat l.2.1))
    have bounded := succ.bounded.mpr (by rw [addressDigits_toNat l.2.1,← inc]; exact r.2.1)
    refine ⟨⟨trivial,l⟩,⟨trivial,r⟩,ready,?_,?_⟩
    · rw [← Address.ofNat_toNat bounded,← Address.ofNat_toNat (addressDigits_bounded r.1),
        nextVal,addressDigits_toNat r.2.1,inc]
    · rw [eq,flag]
      simp only [sub_eq_zero]
      split <;> simp

private theorem byte_cast_eq (a b : BitVec 8) : ((a.toNat : ZMod p) = (b.toNat : ZMod p)) ↔ a = b := by
  have hp := Fact.out (p := 2^17 < p)
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa only [ZMod.val_natCast_of_lt (a.isLt.trans (by omega : 2^8 < p)),
      ZMod.val_natCast_of_lt (b.isLt.trans (by omega : 2^8 < p))] using congrArg ZMod.val h
  · rintro rfl
    rfl

/-- The bit classifies membership in the native interval partition's change points,
including when the field opening has padding, duplicate writes, or register entries. -/
theorem edge_sound (s : MemorySnapshot) {n : Nat} {x : EdgeInput n (ZMod p)} (h : (edgeCircuit s n).Spec x) :
    let m := (s.applyPatch (x.1.toList.filterMap decodeSlot)).memory
    Word.toNat x.2.after.address = Word.toNat x.2.before.address + 1 ∧
      x.2.changed = if Word.toNat x.2.after.address ∈ m.changePoints (2^48) then 1 else 0 := by
  intro m
  obtain ⟨before,after,adj,flag⟩ := h
  obtain ⟨_,_,l⟩ := sound s before
  obtain ⟨_,bound,r⟩ := sound s after
  have positive : 0 < Word.toNat x.2.after.address := by omega
  have prev : Word.toNat x.2.after.address - 1 = Word.toNat x.2.before.address := by omega
  refine ⟨adj,?_⟩
  change x.2.before.value = ((m.read (Word.toNat x.2.before.address)).toNat : ZMod p) at l
  change x.2.after.value = ((m.read (Word.toNat x.2.after.address)).toNat : ZMod p) at r
  rw [flag,l,r]
  simp only [byte_cast_eq]
  simp only [ByteMemory.mem_changePoints,positive,bound,true_and,prev,ite_not]

/-- Both true and false change bits have an honest certificate at every in-window
pair of consecutive addresses. The same circuit and public capacity serve all pairs. -/
theorem edge_complete (s t : MemorySnapshot) {n : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (a b : Word (ZMod p)) (wa : Word.isU64 a) (wb : Word.isU64 b) (inside : Word.toNat b < 2^48)
    (adj : Word.toNat b = Word.toNat a + 1) :
    (edgeCircuit s n).Spec (slots.map encodeSlot,⟨populate t a,populate t b,
      if Word.toNat b ∈ t.memory.changePoints (2^48) then 1 else 0⟩) := by
  refine ⟨complete s t opened a wa (by omega),complete s t opened b wb inside,adj,?_⟩
  change (if Word.toNat b ∈ t.memory.changePoints (2^48) then (1 : ZMod p) else 0) =
    if ((t.memory.read (Word.toNat a)).toNat : ZMod p) = ((t.memory.read (Word.toNat b)).toNat : ZMod p) then 0 else 1
  simp only [ByteMemory.mem_changePoints,show 0 < Word.toNat b by omega,inside,true_and,
    show Word.toNat b - 1 = Word.toNat a by omega,byte_cast_eq,ite_not]

end SP1Clean.Export.PrivateRamByte
