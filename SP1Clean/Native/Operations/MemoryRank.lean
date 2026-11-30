import ToClean.Circuit.WitnessCombinator
import SP1Clean.Math.Address
import SP1Clean.Math.EvalVec
import SP1Clean.Proofs.Operations.AddOperation.Formal
import SP1Clean.Semantics.Memory.MemoryTable

/-! # The original ordered Memory rank of a packed physical address

The zero sentinel precedes every bus address. The last 48-bit address therefore has
rank `2^48`, represented by the fourth limb of the result.
-/

namespace SP1Clean.MemoryRank

open Circuit Soundness.Target

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

private def one : Word (ZMod p) := bitVecToWord 1

/-- The released four-limb addition computes the rank, including carries into its high limb. -/
def main (key : Var (fields 3) (ZMod p)) : Circuit (ZMod p) (Var Word (ZMod p)) := do
  let address := Address.asWord key
  let rank ← witnessVectorIR 4 (AddOperation.populateIR address (const one))
  assertion AddOperation.circuit ⟨address, const one, ⟨rank⟩, 1⟩
  return rank

instance elaborated : ElaboratedCircuit (ZMod p) (fields 3) Word main := by elaborate_circuit

omit [Fact (2^17 < p)] in
private theorem eval_word (env : Environment (ZMod p)) (key : Var (fields 3) (ZMod p)) :
    eval env (Address.asWord key) = Address.asWord (eval env key) := by
  simp only [Address.asWord, circuit_norm]

/-- A canonical key has a unique, canonical rank with ordinary natural addition. -/
def circuit : FormalCircuit (ZMod p) (fields 3) Word where
  main
  elaborated
  Assumptions := Address.Bounded
  Spec key rank := Word.isU64 rank ∧ Word.toNat rank = Address.toNat key + 1
  computableWitnesses := by computable_witnesses [Address.asWord]
  soundness := by
    circuit_proof_start [eval_word, Vector.map_id']
    have address := Address.isU64_asWord h_assumptions
    have addition := (h_holds ⟨fun _ => ⟨address,isU64_bitVecToWord _⟩, Or.inr rfl⟩) rfl
    refine ⟨addition.1,?_⟩
    have bound := Address.toNat_lt h_assumptions
    rw [← Word.toBitVec64_toNat addition.1, addition.2, one, toBitVec64_bitVecToWord,
      BitVec.toNat_add, Word.toBitVec64_toNat address, Address.toNat_asWord,
      show (1 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
  completeness := by
    circuit_proof_start [eval_word, Vector.map_id']
    have address := Address.isU64_asWord h_assumptions
    have generated := AddOperation.populateIR_eval env (Address.asWord input_var) (Vector.map Expression.const one)
      (Address.asWord input) one
      ((vec4_eval env.toEnvironment _).trans ((eval_word ..).trans (congrArg Address.asWord h_input)))
      ((vec4_eval env.toEnvironment _).trans (by simp only [circuit_norm, Vector.map_id']))
      address (isU64_bitVecToWord _)
    have cells : (Vector.mapRange 4 fun i => env.get (i₀ + i)) = AddOperation.populate (Address.asWord input) one := by
      ext i hi
      simpa only [circuit_norm, generated] using h_env ⟨i, hi⟩
    rw [cells]
    exact ⟨⟨fun _ => ⟨address,isU64_bitVecToWord _⟩, Or.inr rfl⟩,
      AddOperation.spec_populate address (isU64_bitVecToWord _) 1⟩

end SP1Clean.MemoryRank
