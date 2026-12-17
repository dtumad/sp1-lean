module

public import SP1Clean.Proofs.Chips.ShiftLeftChip.Defs
import SP1Clean.Proofs.Chips.ShiftLeftChip.Soundness.Row
public import SP1Clean.Proofs.Chips.ShiftLeftChip.Core
meta import SP1Clean.Proofs.CircuitProofStart
import SP1Clean.Native.Readers.RegisterWrite
public import SP1Clean.Semantics.ISA.RV64

/-! # SLLW soundness

The shared core supplies the register bound and the lookup widths. The opcode
proof assembles the selected limbs into the RV64 result. -/

public section

open Clean

namespace SP1Clean.ShiftLeftChip.SoundSllw

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]
attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- `RV64.sllw` bridged to the `HWord` 32-bit shift + sign-extension form that `ShiftLeftCore.sllw_assembly`
concludes. Lifted to a top-level lemma (the `2 ^ N`/`signExtend` reductions kernel-checked once here, off
the inline `soundness` path). -/
lemma sllw_rv64_eq {b c : Word (ZMod p)} (hb : Word.isU64 b) (hc : Word.isU64 c) :
    RV64.sllw (Word.toBitVec64 c) (Word.toBitVec64 b)
      = BitVec.signExtend 64 (HWord.toBitVec32 #v[b[0], b[1]] <<<
          BitVec.setWidth 5 (HWord.toBitVec32 #v[c[0], c[1]])) := by
  simp only [RV64.sllw, ShiftLeftCore.extractLsb32_toBitVec64 hb, ShiftLeftCore.extractLsb5_toBitVec64 hc]

/-- The `sllw` conjunct of `ShiftLeftChip.Spec`, as a standalone single-conjunct spec. -/
@[expose] def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  input.is_real = 1 →
    (cols.is_sllw = 1 →
      Word.toBitVec64 cols.a = RV64.sllw (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 input.op_b_val))

/-- Soundness of the `sllw` conjunct. -/
theorem soundness : GeneralFormalCircuit.Soundness (ZMod p) main Assumptions Spec := by
  circuit_proof_start_early_struct
  -- `op_b_val`/`op_c_val` are reducible projections of the physical ALU read-backs.
  simp only [Inputs.op_b_val, Inputs.op_c_val, Inputs.is_real] at h_assumptions ⊢
  obtain ⟨hb_u64, hc_u64⟩ := h_assumptions
  obtain ⟨h_cpu, hmsb, _halu, _hregwrite, _hE2, _hE4, _hE6, h_core,
    hbyte1, hbyte2, hbyte3, hbyte4, hbyte5, hbyte6, hbyte7, hbyte8, -⟩ := h_holds
  have h_core' := h_core trivial
  simp only [ShiftLeftCore.circuit, circuit_norm] at h_core'
  have rangeProof := CoreSpec.result_isU64 h_core'
  have shiftPower := CoreSpec.shiftPower h_core'
  simp only [ShiftBounds.withinLimb, Vector.getElem_mapRange, circuit_norm] at rangeProof shiftPower
  have a_isU64 := fun active =>
    rangeProof hmsb _hE4 active (hbyte2 active) (hbyte3 active) (hbyte4 active) (hbyte5 active)
      (hbyte6 active) (hbyte7 active) (hbyte8 active)
  clear rangeProof
  simp only [ShiftLeftChip.CoreSpec, Vector.getElem_mapRange, circuit_norm] at h_core'
  obtain ⟨
    hcb0b, hcb1b, hcb2b, hcb3b, hcb4b, hcb5b,
    hsu0sel, -, hsu1sel, -, hsu2sel, -, hsu3sel, -, hsusum, -, -, -,
    hsplit0, hsplit1, -, -, hreass0, hreass1, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hw00, hw01, hw10, hw11, hwmsb2, hwmsb3, -⟩ := h_core'
  obtain ⟨S, hSle, hv0123val, h_inner, hwidth_hl, hwidth_ll⟩ := shiftPower
  -- CPU clock bounds discharge the read-back and write guarantees. All children use the
  -- same activity expression, the sum of the explicit opcode selectors.
  have h_clk : Readers.ClkDiscipline (input_state_clk_0_16 + input_state_clk_16_24 * 65536)
      (input_isSll + input_isSllw) :=
    Readers.ClkDiscipline.of_cpuState_spec (h_cpu (bool_of_mul_pred _hE2))
  refine ⟨fun hreal => ?_, ?_⟩
  · intro hsllw
    have hsll0 : input_isSll = 0 := by
      have h : input_isSll + input_isSllw = 0 + input_isSllw := by rw [zero_add, hreal, hsllw]
      exact add_right_cancel h
    -- Read both parts of the source limbs at the widths fixed by the shift power.
    have hll0 := byteRowSpec_range_val (hbyte2 hreal)
    have hhl0 := byteRowSpec_range_val (hbyte3 hreal)
    have hll1 := byteRowSpec_range_val (hbyte4 hreal)
    have hhl1 := byteRowSpec_range_val (hbyte5 hreal)
    rw [hwidth_ll] at hll0 hll1
    rw [hwidth_hl] at hhl0 hhl1
    have h_diff : ((input_adapter_op_c_memory_prev_value[0] - (env.get (i₀+4) + env.get (i₀+4+1)*2 + env.get (i₀+4+2)*4
        + env.get (i₀+4+3)*8 + env.get (i₀+4+4)*16 + env.get (i₀+4+5)*32)) * (64:ZMod p)⁻¹).val < 1024 := by
      have hb := hbyte1 hreal
      have hbd := (byteRowSpec_range (n := 10) _ (by decide)).mp hb
      rw [show (2:ℕ)^10 = 1024 from by norm_num] at hbd
      convert hbd using 3
      ring
    -- Bit-split (limbs 0,1) + limb_result reassembly + selector reads.
    have hb0dec : input_adapter_op_b_memory_prev_value[0] * env.get (i₀+4+6+2)
        = env.get (i₀+4+6+3+4+4) * ((65536:ℕ):ZMod p) + env.get (i₀+4+6+3+4) * env.get (i₀+4+6+2) := by
      push_cast; linear_combination hsplit0
    have hb1dec : input_adapter_op_b_memory_prev_value[1] * env.get (i₀+4+6+2)
        = env.get (i₀+4+6+3+4+4+1) * ((65536:ℕ):ZMod p) + env.get (i₀+4+6+3+4+1) * env.get (i₀+4+6+2) := by
      push_cast; linear_combination hsplit1
    have hlr0 : env.get (i₀+4+6+3+4+4+4) = env.get (i₀+4+6+3+4) * env.get (i₀+4+6+2) := by
      linear_combination hreass0
    have hlr1 : env.get (i₀+4+6+3+4+4+4+1) = env.get (i₀+4+6+3+4+1) * env.get (i₀+4+6+2) + env.get (i₀+4+6+3+4+4) := by
      linear_combination hreass1
    -- Selectors (byte-shift = `cb4`, since `is_sll = 0`).
    have hs0sel : env.get (i₀+4+6+3) * (env.get (i₀+4+4) - 0) = 0 := by
      rw [hsll0] at hsu0sel; linear_combination hsu0sel
    have hs1sel : env.get (i₀+4+6+3+1) * (env.get (i₀+4+4) - 1) = 0 := by
      rw [hsll0] at hsu1sel; linear_combination hsu1sel
    have hs2sel : env.get (i₀+4+6+3+2) * (env.get (i₀+4+4) - 2) = 0 := by
      rw [hsll0] at hsu2sel; linear_combination hsu2sel
    have hs3sel : env.get (i₀+4+6+3+3) * (env.get (i₀+4+4) - 3) = 0 := by
      rw [hsll0] at hsu3sel; linear_combination hsu3sel
    have hssum : env.get (i₀+4+6+3) + env.get (i₀+4+6+3+1) + env.get (i₀+4+6+3+2) + env.get (i₀+4+6+3+3) = 1 := by
      rw [hreal, one_mul] at hsusum
      exact sub_eq_zero.mp hsusum
    -- SLLW placement asserts (gate `is_sllw = 1`).
    rw [hsllw, one_mul] at hw00 hw01 hw10 hw11 hwmsb2 hwmsb3
    -- Bounds for the operand limbs.
    have h_c0_lt : input_adapter_op_c_memory_prev_value[0].val < 65536 := by
      have h := hc_u64 0
      norm_num at h ⊢
      exact h
    have h_c1_lt : input_adapter_op_c_memory_prev_value[1].val < 65536 := by
      have h := hc_u64 1
      norm_num at h ⊢
      exact h
    have h_b0_lt : input_adapter_op_b_memory_prev_value[0].val < 65536 := by have h := hb_u64 0; norm_num at h ⊢; exact h
    have h_b1_lt : input_adapter_op_b_memory_prev_value[1].val < 65536 := by have h := hb_u64 1; norm_num at h ⊢; exact h
    -- The register bound already supplies the MSB gadget's operand bound.
    have a1_bound : (env.get (i₀+1)).val < 2 ^ 16 := by
      simpa only [Vector.getElem_mapRange, circuit_norm] using a_isU64 hreal 1
    have h_msb_a1 := (hmsb ⟨fun _ => a1_bound, Or.inr hsllw⟩).2 hsllw
    -- Reduce the goal and apply the SLLW assembly.
    have hLHS : (Vector.mapRange 4 fun i => env.get (i₀ + i))
        = (#v[env.get i₀, env.get (i₀+1), env.get (i₀+2), env.get (i₀+3)] : Word (ZMod p)) := by
      apply Vector.ext; intro i hi
      simp only [Vector.getElem_mapRange, circuit_norm]
      interval_cases i <;> rfl
    rw [hLHS, sllw_rv64_eq hb_u64 hc_u64]
    exact ShiftLeftCore.sllw_assembly S hSle (2^S) (2^(16-S))
      (by rw [← pow_add, Nat.add_sub_cancel' (show S ≤ 16 by omega)]; norm_num) (by positivity) rfl rfl
      hv0123val h_inner (bool_of_mul_pred hcb4b) (bool_of_mul_pred hcb5b)
      h_c0_lt h_c1_lt h_b0_lt h_b1_lt
      (ShiftLeftCore.cb_sum6_val_lt_64 (bool_of_mul_pred hcb0b) (bool_of_mul_pred hcb1b)
        (bool_of_mul_pred hcb2b) (bool_of_mul_pred hcb3b) (bool_of_mul_pred hcb4b) (bool_of_mul_pred hcb5b))
      h_diff hs0sel hs1sel hs2sel hs3sel hssum hb0dec hb1dec hlr0 hlr1
      hll0 hhl0 hll1 hhl1 hw00 hw01 hw10 hw11 h_msb_a1
      (by linear_combination -hwmsb2) (by linear_combination -hwmsb3)
  · exact ⟨Or.inr ⟨bool_of_mul_pred _hE2, bool_of_mul_pred _hE2, h_clk⟩,
      Or.inr ⟨bool_of_mul_pred _hE2, a_isU64, h_clk.at_four⟩,
      (bool_of_mul_pred _hE2)⟩

end SP1Clean.ShiftLeftChip.SoundSllw
