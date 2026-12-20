module

public import SP1Clean.Native.Operations.AddressSuccessor
import ToClean.Circuit.SubcircuitProjection

/-! # The ordered Memory rank of a physical address

Rank zero is the initial sentinel. A three-limb successor followed by a high-limb carry
encodes every address plus one as a canonical word, including rank `2^48`.
-/

public section

open Clean

namespace SP1Clean.MemoryRank
open Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- Lift a successor and its high carry into a four-limb rank. -/
@[expose] def extend {R : Type} [Sub R] [Mul R] [OfNat R 65536] (next : fields 3 R) (carry : R) : Word R :=
  #v[next[0],next[1],next[2]-65536*carry,carry]

private theorem canonical {key next : fields 3 (ZMod p)} (bounded : Address.Bounded key)
    (step : AddressSuccessor.Spec key next) {carry : ZMod p} (test : carry = if next[2]-65536 = 0 then 1 else 0) :
    Word.isU64 (extend next carry) ∧ Word.toNat (extend next carry) = Address.toNat key + 1 := by
  have h := Address.toNat_lt bounded
  by_cases last : Address.toNat key = 2^48-1
  · obtain rfl := step.maximal last
    have high : carry = 1 := by simpa [AddressSuccessor.onePast] using test
    rw [high]
    refine ⟨Word.isU64_of_cases ?_ ?_ ?_ ?_,?_⟩ <;> simp [extend,AddressSuccessor.onePast,Word.toNat_def,last,ZMod.val_one]
  · have small := step.bounded.mpr (by omega)
    have hp : 2^17 < p := Fact.out
    have ordinary : next[2] ≠ 65536 := by
      intro eq
      have digit : next[2].val < 65536 := small 2
      have maxVal : (65536 : ZMod p).val = 65536 := ZMod.val_natCast_of_lt (show (65536 : ℕ) < p by omega)
      have value := (congrArg ZMod.val eq).trans maxVal
      omega
    have zero : carry = 0 := by simpa [sub_eq_zero,ordinary] using test
    rw [zero]
    have same : extend next (0 : ZMod p) = Address.asWord next := by simp [extend,Address.asWord]
    rw [same,Address.toNat_asWord]
    exact ⟨Address.isU64_asWord small,step.value⟩

/-- Propagate the high carry out of the computed successor into the fourth word limb. -/
@[expose] def main (a : Var (fields 3) (ZMod p)) : Circuit (ZMod p) (Var Word (ZMod p)) := do
  let next ← AddressSuccessor.circuit a
  let high ← Gadgets.IsZeroField.circuit (next[2]-65536)
  return extend next high

instance elaborated : ElaboratedCircuit (ZMod p) (fields 3) Word main := by elaborate_circuit

omit [Fact (2^17 < p)] in
private theorem eval_extend (env : Environment (ZMod p)) (next : Var (fields 3) (ZMod p)) (carry : Expression (ZMod p)) :
    eval env (extend next carry) = extend (eval env next) (env carry) := by simp [extend,circuit_norm]

/-- A canonical key has a canonical rank with exact natural addition. -/
@[expose] def circuit : FormalCircuit (ZMod p) (fields 3) Word where
  main
  elaborated
  Assumptions := Address.Bounded
  Spec key rank := Word.isU64 rank ∧ Word.toNat rank = Address.toNat key + 1
  computableWitnesses := by computable_witnesses [extend]
  soundness := by
    circuit_proof_start [AddressSuccessor.circuit,Gadgets.IsZeroField.circuit,eval_extend]
    apply canonical h_assumptions (h_holds.1 h_assumptions)
    simpa only [ProvableType.Clean.getElem_eval_fields] using h_holds.2
  completeness := by
    circuit_proof_start [AddressSuccessor.circuit,Gadgets.IsZeroField.circuit]
    exact h_assumptions

/-- Two lower carry tests and one high carry test use six auxiliary cells. -/
theorem localLength (a : Var (fields 3) (ZMod p)) : circuit.localLength a = 6 := rfl

/-- Every offset of the rank row uses only witness cells and local assertions. -/
theorem lookups (a : Var (fields 3) (ZMod p)) (n : ℕ) : ((main a).operations n).lookups = [] := by
  simp [main,AddressSuccessor.circuit,AddressSuccessor.lookups,Gadgets.IsZeroField.circuit,Gadgets.Equality.main,circuit_norm,Operations.lookups]

end SP1Clean.MemoryRank
