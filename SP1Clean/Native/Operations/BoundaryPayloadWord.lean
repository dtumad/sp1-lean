module

public import SP1Clean.Native.Operations.WriteWordOctets
public import Clean.Gadgets.IsZeroField

/-! # Live RAM bytes in an authenticated word

The unsigned word is decomposed into its eight little-endian octets. A zero test on
each lane counts the nonzero bytes for the old or new side of a real RAM transfer.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload.WordCount
open Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- Number of nonzero octets in the architectural 64-bit value. -/
@[expose] def count (w : BitVec 64) : ℕ :=
  (Finset.univ.filter fun i : Fin 8 => w.extractLsb' (8*i.val) 8 ≠ 0).card

/-- A single RAM word contributes at most eight live bytes. -/
theorem count_le (w : BitVec 64) : count w ≤ 8 := by
  exact (Finset.card_filter_le _ _).trans_eq (by decide)

/-- Sum the eight lane indicators for a single payload word. -/
@[expose] def sum8 {A : Type} [Add A] (a : Fin 8 → A) :=
  a 0 + (a 1 + (a 2 + (a 3 + (a 4 + (a 5 + (a 6 + a 7))))))

omit [Fact (2^17 < p)] in
private theorem sum8_eq (a : Fin 8 → ZMod p) : sum8 a = ∑ i, a i := by
  simp [sum8,Fin.sum_univ_succ]

private theorem count_eq (w : Word (ZMod p)) (ok : w.isU64) :
    sum8 (fun i => 1 - (if (WriteEffects.WordOctets.decode w)[i] = 0 then 1 else 0)) =
      (count w.toBitVec64 : ZMod p) := by
  rw [sum8_eq, count, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨bound,decode⟩ := WriteEffects.WordOctets.valid (⟨0,0,w⟩ : WriteProbe.Read _) ok i
  change (WriteEffects.WordOctets.decode w)[i].val < 2^8 at bound
  change BitVec.ofNat 8 (WriteEffects.WordOctets.decode w)[i].val = _ at decode
  rw [← decode]
  let x := (WriteEffects.WordOctets.decode w)[i]
  change 1 - (if x = 0 then 1 else 0) = (if BitVec.ofNat 8 x.val ≠ 0 then 1 else 0)
  have eq : BitVec.ofNat 8 x.val = 0 ↔ x = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    exact ZMod.val_eq_zero x
  by_cases z : x = 0
  · rw [ite_eq_left z,ite_eq_right (not_not_intro (eq.mpr z)),sub_self]
  · rw [ite_eq_right z,ite_eq_left (mt eq.mp z),sub_zero]

/-- Eight independent zero tests follow the native word decoder. -/
@[expose] def main (w : Var Word (ZMod p)) : Circuit (ZMod p) (Expression (ZMod p)) := do
  let bytes ← WriteEffects.WordOctets.circuit w
  let flags ← Circuit.mapFinRange 8 fun i => Gadgets.IsZeroField.circuit bytes[i]
  return sum8 fun i => 1 - flags[i]

instance elaborated : ElaboratedCircuit (ZMod p) Word field main := by elaborate_circuit

/-- The count is computed from the checked word without any additional lookup channel. -/
@[expose] def circuit : GeneralFormalCircuit (ZMod p) Word field where
  main
  elaborated
  computableWitnesses := by computable_witnesses [sum8]
  Spec w out _ := w.isU64 ∧ out = (count w.toBitVec64 : ZMod p)
  ProverAssumptions w _ _ := w.isU64
  soundness := by
    circuit_proof_start [main, WriteEffects.WordOctets.circuit, Gadgets.IsZeroField.circuit, sum8]
    obtain ⟨⟨bound, decoded⟩,flags⟩ := h_holds
    refine ⟨bound,?_⟩
    rw [← count_eq input bound]
    change sum8 (fun i => 1 - env.get (i₀ + 64 + i.val * 2 + 1)) = _
    apply congrArg sum8
    funext i
    rw [← decoded]
    apply congrArg (fun x : ZMod p => 1-x)
    simpa only [Fin.getElem_fin,ProvableType.Clean.getElem_eval_fields] using flags i
  completeness := by
    circuit_proof_start [main, WriteEffects.WordOctets.circuit, Gadgets.IsZeroField.circuit]
    exact h_assumptions

/-- The local popcount creates no additional bus interactions on either side of a transfer. -/
@[circuit_norm] theorem interactions (w : Var Word (ZMod p)) (offset : ℕ) :
    ((main w).operations offset).interactions = [] :=
  circuit.base.interactions_eq_nil_of_channels_eq_nil rfl w offset

end SP1Clean.BoundaryPayload.WordCount
