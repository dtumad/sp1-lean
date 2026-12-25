module

public import SP1Clean.Export.PrivateRamEndpoints
import SP1Clean.Math.WordEquality
import SP1Clean.Native.Operations.MemoryRank
import SP1Clean.Native.Operations.WordRangeCheck

/-! # Candidate addresses contributed by one private word slot

Every RAM word exposes its eight byte addresses and its exclusive end. Register and
empty slots use the same nine-wire layout. Repeated or redundant candidates are valid.
The last link can carry into the one-past-RAM endpoint.
-/

public section

open Clean

namespace SP1Clean.Export.PrivateRamByte
open Circuit Semantics

variable {p : Nat} [Fact p.Prime] [Fact (2^17 < p)]

private abbrev Link := ProvablePair Word Word

private def Step (u v : Word (ZMod p)) : Prop :=
  Word.isU64 u ∧ Word.toNat u < 2^48 ∧ Word.isU64 v ∧ Word.toNat v = Word.toNat u + 1

private def stepCircuit : FormalAssertion (ZMod p) Link where
  main x := do
    assertion WordRangeCheck.circuit x.1
    assertZero x.1[3]
    let next ← MemoryRank.circuit (addressDigits x.1)
    assertion (Gadgets.Equality.circuit Word) (next,x.2)
  computableWitnesses := by computable_witnesses [addressDigits]
  Spec x := Step x.1 x.2
  soundness := by
    circuit_proof_start [WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,MemoryRank.circuit,eval_addressDigits]
    subst input
    obtain ⟨word,top,rank,same⟩ := h_holds
    have width : Word.toNat (eval env input_var.1) < 2^48 := by
      have bounds := Word.lt_cases_of_isU64 word
      rw [Word.toNat_def,top,ZMod.val_zero]
      omega
    have result := rank (addressDigits_bounded word)
    rw [same,addressDigits_toNat width] at result
    exact ⟨word,width,result⟩
  completeness := by
    circuit_proof_start [WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,MemoryRank.circuit,eval_addressDigits]
    subst input
    obtain ⟨word,width,canonical,value⟩ := h_spec
    have ready := addressDigits_bounded word
    have rank := h_env ready
    rw [addressDigits_toNat width] at rank
    refine ⟨word,?_,ready,Word.eq_of_toNat_eq rank.1 canonical (rank.2.trans value.symm)⟩
    apply ZMod.val_injective
    simp only [ZMod.val_zero]
    change Word.toNat (eval env.toEnvironment input_var.1) < 2^48 at width
    rw [Word.toNat_def] at width
    omega

/-- A physical key address and the nine candidate points reserved for it. -/
abbrev Window := ProvablePair Word (ProvableVector Word 9)

private def startCircuit : FormalAssertion (ZMod p) Window :=
  (Gadgets.Equality.circuit Word).contramap (J := Window) (fun x => (x.1,x.2[0])) (fun x => (x.1,x.2[0]))
    (fun env x => by simp only [circuit_norm,getElem_eval_vector (α := Word)])

private def linkCircuit (i : Fin 8) : FormalAssertion (ZMod p) Window :=
  stepCircuit.contramap (J := Window) (fun x => (x.2[i.val],x.2[i.val+1])) (fun x => (x.2[i.val],x.2[i.val+1]))
    (fun env x => by simp only [circuit_norm,getElem_eval_vector (α := Word)])

/-- Tie every candidate to this exact physical key, including carries between address limbs. -/
def windowCircuit : FormalAssertion (ZMod p) Window :=
  startCircuit.conjunction (FormalAssertion.all (List.ofFn (linkCircuit (p := p))))

private theorem window_spec (x : Window (ZMod p)) : windowCircuit.Spec x ↔
    x.1 = x.2[0] ∧ ∀ i : Fin 8, Step x.2[i.val] x.2[i.val+1] := by
  change (_ ∧ (FormalAssertion.all _).Spec x) ↔ _
  simp only [FormalAssertion.all_spec,List.forall_mem_ofFn_iff]
  rfl

theorem window_assumptions (x : Window (ZMod p)) : windowCircuit.Assumptions x :=
  ⟨trivial,(FormalAssertion.all_assumptions ..).mpr (by simp only [List.forall_mem_ofFn_iff]; intro i; trivial)⟩

private theorem walk (f : Fin 9 → Nat) (a : Nat) (first : f 0 = a)
    (step : ∀ i : Fin 8, f i.succ = f i.castSucc + 1) (i : Fin 9) : f i = a + i.val := by
  induction i using Fin.induction with
  | zero => simpa only [Fin.val_zero,Nat.add_zero] using first
  | succ j ih => rw [step,ih]; rfl

/-- Every required address has the native value key + index, without field wrap. -/
theorem window_point {x : Window (ZMod p)} (ok : windowCircuit.Spec x) (i : Fin 9) :
    Word.toNat x.2[i] = Word.toNat x.1 + i.val :=
  walk (fun j => Word.toNat x.2[j.val]) _ (congrArg Word.toNat ((window_spec x).mp ok).1.symm)
    (fun j => (((window_spec x).mp ok).2 j).2.2.2) i

/-- Both ends of a lane have canonical limbs, including the one-past-RAM sentinel. -/
theorem window_canonical {x : Window (ZMod p)} (ok : windowCircuit.Spec x) (i : Fin 8) :
    Word.isU64 x.2[i.val] ∧ Word.isU64 x.2[i.val+1] :=
  let step := ((window_spec x).mp ok).2 i
  ⟨step.1, step.2.2.1⟩

/-- Populate every point, including candidates for keys shared by several slots. -/
@[expose] def populateWindow (a : Nat) : ProvableVector Word 9 (ZMod p) := Vector.ofFn (fun i : Fin 9 => pointWord (a + i.val))

/-- The genuine nine addresses satisfy the assertion whenever all eight bytes fit in RAM. -/
theorem window_complete (a : Nat) (room : a+8 ≤ 2^48) :
    windowCircuit.Spec (pointWord (p := p) a,populateWindow a) := by
  apply (window_spec _).mpr
  refine ⟨by simp [populateWindow],?_⟩
  intro i
  have hi := i.isLt
  change Step ((Vector.ofFn _)[i.val]) ((Vector.ofFn _)[i.val+1])
  simp only [Vector.getElem_ofFn]
  refine ⟨Word.isU64_ofBitVec64 _,?_,Word.isU64_ofBitVec64 _,?_⟩
  · change Word.toNat (Word.ofBitVec64 (p := p) (BitVec.ofNat 64 (a + i.val))) < 2^48
    rw [endpoint_toNat _ (by omega)]
    omega
  · change Word.toNat (Word.ofBitVec64 (p := p) (BitVec.ofNat 64 (a + (i.val+1)))) = Word.toNat (Word.ofBitVec64 (BitVec.ofNat 64 (a + i.val)))+1
    rw [endpoint_toNat _ (by omega),endpoint_toNat _ (by omega)]
    omega

end SP1Clean.Export.PrivateRamByte
