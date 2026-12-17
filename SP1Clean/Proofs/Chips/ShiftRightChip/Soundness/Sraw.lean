module

public import SP1Clean.Proofs.Chips.ShiftRightChip.Defs
import SP1Clean.Proofs.Chips.ShiftRightChip.Soundness.Row
public import SP1Clean.Proofs.Chips.ShiftRightChip.Math
import SP1Clean.Proofs.Chips.ShiftRightChip.Flags
meta import SP1Clean.Proofs.CircuitProofStart
import SP1Clean.Native.Readers.RegisterWrite
import SP1Clean.Proofs.Chips.ShiftRightChip.Dispatch

/-! # `ShiftRightChip` — sraw conjunct soundness (split for parallel compilation)

Arithmetic word right-shift (SRAW) conjunct, proved as a standalone `GeneralFormalCircuit.Soundness`
over a single-conjunct local `Spec`. -/

public section

open Clean

namespace SP1Clean.ShiftRightChip.SoundSraw

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]
attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- The `sraw` conjunct of `ShiftRightChip.Spec`, as a standalone single-conjunct spec. -/
@[expose] def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  input.is_real = 1 →
    (cols.is_sraw = 1 →
      Word.toBitVec64 cols.a = RV64.sraw (Word.toBitVec64 input.adapter.op_c_memory.prev_value)
        (Word.toBitVec64 input.adapter.op_b_memory.prev_value))

/-- Soundness of the `sraw` conjunct. -/
theorem soundness : GeneralFormalCircuit.Soundness (ZMod p) main Assumptions Spec := by
  circuit_proof_start_early_struct
  simp only [Inputs.is_real] at h_assumptions ⊢
  obtain ⟨h_cpu, h_msb1, h_msb2, h_msb3, -, -, h_sum_b,
    h_srl_b, h_sra_b, h_srlw_b, h_sraw_b, h_core,
    h_byte0, h_byte1, h_byte2, h_byte3, h_byte4, h_byte5, h_byte6, h_byte7, h_byte8⟩ := h_holds
  have h_core' := h_core trivial
  simp only [ShiftRightCore.circuit, circuit_norm] at h_core'
  have rangeProof := CoreSpec.result_isU64 h_core'
  have wordProof := CoreSpec.wordSemantics h_core'
  simp only [ShiftBounds.withinLimb, Vector.getElem_mapRange, circuit_norm] at rangeProof wordProof
  have hregW := fun active =>
    rangeProof h_assumptions.1 h_msb1 h_msb3 h_srl_b h_sra_b h_srlw_b h_sraw_b active
      (h_byte2 active) (h_byte3 active) (h_byte4 active) (h_byte5 active)
      (h_byte6 active) (h_byte7 active) (h_byte8 active)
  have gate := bool_of_mul_pred h_sum_b
  have clock := Readers.ClkDiscipline.of_cpuState_spec (h_cpu gate)
  refine ⟨?_, Or.inr ⟨gate, gate, clock⟩, Or.inr ⟨gate, hregW, clock.at_four⟩, gate⟩
  intro active selected
  obtain ⟨srl, sra, -⟩ := single_flag selected (bool_of_mul_pred h_srl_b) (bool_of_mul_pred h_sra_b)
    (bool_of_mul_pred h_srlw_b) (Or.inr (by linear_combination active))
  exact (wordProof h_assumptions.1 h_assumptions.2 (hregW active) h_msb2 h_msb3 srl sra active
    (h_byte0 active) (h_byte1 active) (h_byte2 active) (h_byte3 active) (h_byte4 active)
    (h_byte5 active) (h_byte6 active)).2 selected

end SP1Clean.ShiftRightChip.SoundSraw
