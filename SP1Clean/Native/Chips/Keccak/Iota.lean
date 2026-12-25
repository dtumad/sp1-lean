module

public import SP1Clean.Native.Chips.Keccak.Lanes
public import ToClean.Circuit.ComputableWitnesses

/-! # The ι constraints of a Keccak-f round

The one-hot flags select the round constant. The four output limbs encode its XOR into lane zero.
-/

@[expose] public section

open Clean

namespace SP1Clean.Native.Keccak.Iota
open Specs.Keccak256 Gadgets Utils.Bits

variable {p : ℕ} [Fact p.Prime]

/-- The bits of ι's output `A'''[0, 0]`. -/
def iotaBits {α : Type} [Add α] [Sub α] [Mul α] [OfNat α 2] (row : Row α) : Vector α 64 :=
  .ofFn fun z => iotaBit row.stepFlags row.aPrimePrime00Bits[z] z

/-- Repack the first lane before and after applying the selected round constant. -/
def main (current : Var Row (F p)) : Circuit (F p) Unit := do
  Circuit.forEach current.aPrimePrime00Bits assertBool
  PackLimbs.circuit 4 16 (packLane current.aPrimePrime00Bits (current.aPrimePrimeLane 0 0))
  PackLimbs.circuit 4 16 (packLane (iotaBits current) current.aPrimePrimePrime00Limbs)

/-- Exactly one round supplies the constant for ι. -/
def Assumptions (row : Row (F p)) : Prop := ∃ r : Fin 24, row.stepFlags = oneHot r

/-- The final lane is χ's first lane XOR the selected round constant. -/
def Spec (row : Row (F p)) : Prop :=
  ∀ r : Fin 24, row.stepFlags = oneHot r → ∃ lane : BitVec 64,
    row.aPrimePrime00Bits = bitsOfLane lane ∧ row.aPrimePrimeLane 0 0 = limbsOfLane lane ∧
    row.aPrimePrimePrime00Limbs = limbsOfLane (lane ^^^ roundConstants[r].toBitVec)

/-- Bit and limb packing equations for the first lane of χ and ι. -/
structure Holds (row : Row (F p)) : Prop where
  bits : ∀ z : Fin 64, IsBool row.aPrimePrime00Bits[z]
  limbs : ∀ l : Fin 4, (packLane row.aPrimePrime00Bits (row.aPrimePrimeLane 0 0))[l].value =
    fieldFromBits (packLane row.aPrimePrime00Bits (row.aPrimePrimeLane 0 0))[l].bits
  iota : ∀ l : Fin 4, (packLane (iotaBits row) row.aPrimePrimePrime00Limbs)[l].value =
    fieldFromBits (packLane (iotaBits row) row.aPrimePrimePrime00Limbs)[l].bits

section Values

lemma eval_iotaBit (env : Environment (F p)) (flags : Vector (Expression (F p)) 24)
    (bit : Expression (F p)) (z : Fin 64) :
    Expression.eval env (iotaBit flags bit z) =
      iotaBit (flags.map (Expression.eval env)) (Expression.eval env bit) z := by
  have hfold (rounds : List (Fin 24)) (sum : Expression (F p)) :
      Expression.eval env (rounds.foldl (fun sum (r : Fin 24) => sum + flags[r.val]) sum) =
        rounds.foldl (fun sum (r : Fin 24) => sum + Expression.eval env flags[r.val])
          (Expression.eval env sum) := by
    induction rounds generalizing sum with
    | nil => rfl
    | cons r rounds ih =>
      rw [List.foldl_cons, ih, List.foldl_cons]
      rfl
  unfold iotaBit
  split
  · rfl
  · simp only [Expression.eval_bitXor, Fin.getElem_fin, Vector.getElem_map]
    rw [hfold]

lemma iotaBits_map_eval (env : Environment (F p)) (row : Row (Expression (F p))) :
    iotaBits (row.map (Expression.eval env)) = (iotaBits row).map (Expression.eval env) := by
  ext z hz
  simp [iotaBits, eval_iotaBit, provableStructEval_row]

/-- With the step flags of round `r`, ι's bits are those of the lane xor the round constant. -/
lemma iotaBits_eq {row : Row (F p)} {r : Fin 24} (hflags : row.stepFlags = oneHot r)
    {lane : BitVec 64} (hbits : row.aPrimePrime00Bits = bitsOfLane lane) :
    iotaBits row = bitsOfLane (lane ^^^ roundConstants[r].toBitVec) := by
  ext z hz
  simp only [iotaBits, Vector.getElem_ofFn, hflags, hbits, Fin.getElem_fin,
    getElem_bitsOfLane _ _ hz, iotaBit_oneHot, BitVec.getLsbD_xor]
  rw [Bool.xor_comm]
  rfl

/-- ι's constraints make its cells hold the lane of `A''[0, 0]` and the lane xor the round
constant. -/
theorem spec_of_holds {row : Row (F p)} (h : Holds row) : Spec row := by
  intro r hr
  have hbits : row.aPrimePrime00Bits =
      bitsOfLane (laneOfBits row.aPrimePrime00Bits) :=
    (bitsOfLane_laneOfBits h.bits).symm
  refine ⟨_, hbits, ?_, ?_⟩
  · rw [← packed_iff, ← hbits]
    exact h.limbs
  · rw [← packed_iff, ← iotaBits_eq hr hbits]
    exact h.iota

/-- In a round, cells that hold the lane of `A''[0, 0]` and the lane xor the round constant satisfy
ι's constraints. -/
theorem holds_of_spec {row : Row (F p)} (h_assumptions : Assumptions row)
    (h : Spec row) : Holds row := by
  obtain ⟨r, hr⟩ := h_assumptions
  obtain ⟨lane, hbits, h00, hout⟩ := h r hr
  refine ⟨fun z => ?_, ?_, ?_⟩
  · rw [hbits, Fin.getElem_fin, getElem_bitsOfLane _ _ z.isLt]
    exact isBool_ofBool _
  · rw [hbits]
    exact (packed_iff _ _).mpr h00
  · rw [iotaBits_eq hr hbits]
    exact (packed_iff _ _).mpr hout

end Values

@[reducible]
instance elaborated : ElaboratedCircuit (F p) Row unit main := by elaborate_circuit

/-- Verified application of the round constant to the first lane. -/
def circuit : FormalAssertion (F p) Row where
  main
  elaborated
  Assumptions
  Spec
  computableWitnesses := FormalCircuitBase.computableWitnesses_unit_of_localLength_zero elaborated (fun _ => by rfl)
  soundness := by
    intro offset env row_var row h_input _ h_holds
    rw [← h_input, eval_row]
    refine ⟨spec_of_holds ?_, by simp [main, circuit_norm, PackLimbs.circuit]⟩
    simp only [main, circuit_norm, PackLimbs.circuit] at h_holds
    obtain ⟨bits, limbs, last⟩ := h_holds
    exact ⟨fun z => by simpa [provableStructEval_row] using bits z, fun l => by simpa [eval_packLane] using limbs l,
      fun l => by simpa [eval_packLane, iotaBits_map_eval] using last l⟩
  completeness := by
    intro offset env row_var _ row h_input h_assumptions h_spec
    rw [← h_input, CircuitType.eval_var_prover_to_verifier, eval_row] at h_assumptions h_spec
    have h := holds_of_spec h_assumptions h_spec
    simp only [main, circuit_norm, PackLimbs.circuit]
    exact ⟨fun z => by simpa [provableStructEval_row] using h.bits z, fun l => by simpa [eval_packLane] using h.limbs l,
      fun l => by simpa [eval_packLane, iotaBits_map_eval] using h.iota l⟩

end SP1Clean.Native.Keccak.Iota
