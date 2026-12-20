module

public import SP1Clean.Native.Operations.AddressOrder
import ToClean.Circuit.EmptyChannelInterface
import ToClean.Circuit.SubcircuitProjection

/-! # Native unsigned word order

The highest unequal limb determines unsigned order. One top-limb equality test reduces
the two four-limb words to a pair of three-limb addresses, preserving strict and inclusive order. The native address comparator checks the remaining difference.
-/

public section

open Clean

namespace SP1Clean.WordOrder
open Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- Collapse the high pair to limb two if the top limbs agree, and to limb three otherwise. -/
@[expose] def compress {F : Type} [One F] [Sub F] [Mul F] [Add F] (equalTop : F) (word : Word F) : fields 3 F :=
  #v[word[0],word[1],((1 : F) - equalTop) * word[3] + equalTop * word[2]]

private def flag (lo hi : Word (ZMod p)) : ZMod p := if lo[3] = hi[3] then 1 else 0

omit [Fact (2^17 < p)] in
private theorem bounded (lo hi w : Word (ZMod p)) (bound : Word.isU64 w) :
    Address.Bounded (compress (flag lo hi) w) := by
  intro i
  fin_cases i <;> by_cases equal : lo[3] = hi[3] <;>
    simp [compress,flag,equal] <;> first | exact bound 0 | exact bound 1 | exact bound 2 | exact bound 3

omit [Fact (2^17 < p)] in
private theorem compress_order (strict : Bool) (lo hi : Word (ZMod p))
    (l : Word.isU64 lo) (u : Word.isU64 hi) :
    let left := Address.toNat (compress (flag lo hi) lo)
    let right := Address.toNat (compress (flag lo hi) hi)
    (if strict then left < right else left ≤ right) ↔
      if strict then Word.toNat lo < Word.toNat hi else Word.toNat lo ≤ Word.toNat hi := by
  obtain ⟨l0,l1,l2,_⟩ := Word.lt_cases_of_isU64 l
  obtain ⟨u0,u1,u2,_⟩ := Word.lt_cases_of_isU64 u
  by_cases equal : lo[3] = hi[3]
  · cases strict <;> simp [compress,flag,equal,Address.toNat,Word.toNat]
  · have ne : lo[3].val ≠ hi[3].val := fun eq => equal (ZMod.val_injective p eq)
    cases strict <;> simp [compress,flag,equal,Address.toNat,Word.toNat] <;> omega

omit [Fact (2^17 < p)] in
private theorem eval_compress (env : Environment (ZMod p)) (same : Expression (ZMod p)) (w : Var Word (ZMod p)) :
    eval env (compress same w) = compress (env same) (eval env w) := by
  simp [compress,circuit_norm]

/-- A top-limb zero test followed by the native three-limb comparison. -/
@[expose] def main (strict : Bool) (pair : Var (ProvablePair Word Word) (ZMod p)) : Circuit (ZMod p) Unit := do
  let same ← Gadgets.IsZeroField.circuit (pair.1[3] - pair.2[3])
  assertion (AddressOrder.orderCircuit strict) ⟨compress same pair.1,compress same pair.2⟩

instance elaborated (strict : Bool) :
    ElaboratedCircuit (ZMod p) (ProvablePair Word Word) unit (main strict) := by
  unfold main
  elaborate_circuit

/-- Assert true unsigned order of the two input words from their canonical limb bounds. -/
@[expose] def circuit (strict : Bool) : FormalAssertion (ZMod p) (ProvablePair Word Word) where
  main := main strict
  elaborated := elaborated strict
  Assumptions pair := Word.isU64 pair.1 ∧ Word.isU64 pair.2
  Spec pair := if strict then Word.toNat pair.1 < Word.toNat pair.2 else Word.toNat pair.1 ≤ Word.toNat pair.2
  computableWitnesses := by computable_witnesses [main,compress]
  soundness := by
    circuit_proof_start [main,AddressOrder.orderCircuit,Gadgets.IsZeroField.circuit,eval_compress]
    subst input
    obtain ⟨eq,next⟩ := h_holds
    simp only [sub_eq_zero] at eq
    rw [eq] at next
    exact (compress_order strict _ _ h_assumptions.1 h_assumptions.2).mp
      (next ⟨bounded _ _ _ h_assumptions.1,bounded _ _ _ h_assumptions.2⟩)
  completeness := by
    circuit_proof_start [main,AddressOrder.orderCircuit,Gadgets.IsZeroField.circuit,eval_compress]
    subst input
    simp only [sub_eq_zero] at h_env
    rw [h_env]
    exact ⟨⟨bounded _ _ _ h_assumptions.1,bounded _ _ _ h_assumptions.2⟩,
      (compress_order strict _ _ h_assumptions.1 h_assumptions.2).mpr h_spec⟩

/-- Three two-cell zero tests and sixteen local bits implement either ordering. -/
@[circuit_norm] theorem localLength (strict : Bool) (pair : Var (ProvablePair Word Word) (ZMod p)) :
    (circuit strict).localLength pair = 22 := rfl

/-- The full physical interaction list is empty for either ordering. -/
@[circuit_norm] theorem interactions (strict : Bool) (pair : Var (ProvablePair Word Word) (ZMod p)) (offset : ℕ) :
    ((main strict pair).operations offset).interactions = [] :=
  (circuit strict).base.interactions_eq_nil_of_channels_eq_nil rfl pair offset

/-- All comparisons use local assertions and witness cells. -/
@[circuit_norm] theorem lookups (strict : Bool) (pair : Var (ProvablePair Word Word) (ZMod p)) (offset : ℕ) :
    ((main strict pair).operations offset).lookups = [] := by
  simp [main,AddressOrder.orderCircuit,Gadgets.IsZeroField.circuit,Gadgets.ToBits.rangeCheck,
    Gadgets.toBits,Gadgets.ToBits.main,Gadgets.Equality.circuit,Gadgets.Equality.main,circuit_norm,Operations.lookups]

end SP1Clean.WordOrder
