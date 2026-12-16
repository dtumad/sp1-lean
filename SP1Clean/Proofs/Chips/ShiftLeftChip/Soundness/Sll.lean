import SP1Clean.Proofs.Chips.ShiftLeftChip.Defs
import SP1Clean.Proofs.Chips.ShiftLeftChip.Soundness.Row
import SP1Clean.Proofs.Chips.ShiftLeftChip.Core
import SP1Clean.Proofs.CircuitProofStart

/-! # SLL soundness

The shared core supplies the register bound and the lookup widths. The opcode
proof assembles the selected limbs into the RV64 result. -/

namespace SP1Clean.ShiftLeftChip.SoundSll

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]
attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- `RV64.sll` as a shift by the low six bits of the shift source. Lifted to a top-level lemma so the
`BitVec`/`2 ^ 64` reduction is kernel-checked once here rather than inline in `soundness` — avoids the
`2 ^ N` deep-recursion landmine (see `docs/agents/proof-patterns.md`). -/
lemma sll_rv64_eq (c b : BitVec 64) : RV64.sll c b = b <<< (c.toNat % 64) := by
  simp only [RV64.sll]; rw [BitVec.shiftLeft_eq']; congr 1

/-- The `sll` conjunct of `ShiftLeftChip.Spec`, as a standalone single-conjunct spec. -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  input.is_real = 1 →
    (cols.is_sll = 1 →
      Word.toBitVec64 cols.a = RV64.sll (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 input.op_b_val))

/-- Soundness of the `sll` conjunct. -/
theorem soundness : GeneralFormalCircuit.Soundness (ZMod p) main Assumptions Spec := by
  circuit_proof_start_early_struct
  -- `op_b_val`/`op_c_val` are reducible projections of the physical ALU read-backs.
  simp only [Inputs.op_b_val, Inputs.op_c_val, Inputs.is_real] at h_assumptions ⊢
  -- Project the needed constraints to keep the elaborator from re-abstracting
  -- the full goal for each conjunction. See Clean's performance guide, pattern 7.
  have hc_u64 := h_assumptions.2
  have h_cpu := h_holds.1
  have hk1 := h_holds.2
  have hmsb := hk1.1
  have hk2 := hk1.2
  have hk3 := hk2.2
  have hk4 := hk3.2
  have _hE2 := hk4.1
  have hk7 := hk4.2
  have _hE4 := hk7.1
  have hk8 := hk7.2
  have hk9 := hk8.2
  have h_core := hk9.1
  have hk10 := hk9.2
  have hbyte1 := hk10.1
  have hk11 := hk10.2
  have hbyte2 := hk11.1
  have hk12 := hk11.2
  have hbyte3 := hk12.1
  have hk13 := hk12.2
  have hbyte4 := hk13.1
  have hk14 := hk13.2
  have hbyte5 := hk14.1
  have hk15 := hk14.2
  have hbyte6 := hk15.1
  have hk16 := hk15.2
  have hbyte7 := hk16.1
  have hk17 := hk16.2
  have hbyte8 := hk17.1
  have hbyte9 := hk17.2
  clear h_holds hk1 hk2 hk3 hk4 hk7 hk8
  clear hk9 hk10 hk11 hk12 hk13 hk14 hk15 hk16 hk17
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
  have hcb0b := h_core'.1
  have hc1 := h_core'.2
  have hcb1b := hc1.1
  have hc2 := hc1.2
  have hcb2b := hc2.1
  have hc3 := hc2.2
  have hcb3b := hc3.1
  have hc4 := hc3.2
  have hcb4b := hc4.1
  have hc5 := hc4.2
  have hcb5b := hc5.1
  have hc6 := hc5.2
  have hsu0sel := hc6.1
  have hc7 := hc6.2
  have hc8 := hc7.2
  have hsu1sel := hc8.1
  have hc9 := hc8.2
  have hc10 := hc9.2
  have hsu2sel := hc10.1
  have hc11 := hc10.2
  have hc12 := hc11.2
  have hsu3sel := hc12.1
  have hc13 := hc12.2
  have hc14 := hc13.2
  have hsusum := hc14.1
  have hc15 := hc14.2
  have hc16 := hc15.2
  have hc17 := hc16.2
  have hc18 := hc17.2
  have hsplit0 := hc18.1
  have hc19 := hc18.2
  have hsplit1 := hc19.1
  have hc20 := hc19.2
  have hsplit2 := hc20.1
  have hc21 := hc20.2
  have hsplit3 := hc21.1
  have hc22 := hc21.2
  have hreass0 := hc22.1
  have hc23 := hc22.2
  have hreass1 := hc23.1
  have hc24 := hc23.2
  have hreass2 := hc24.1
  have hc25 := hc24.2
  have hreass3 := hc25.1
  have hc26 := hc25.2
  have hp00 := hc26.1
  have hc27 := hc26.2
  have hp01 := hc27.1
  have hc28 := hc27.2
  have hp02 := hc28.1
  have hc29 := hc28.2
  have hp03 := hc29.1
  have hc30 := hc29.2
  have hp10 := hc30.1
  have hc31 := hc30.2
  have hp11 := hc31.1
  have hc32 := hc31.2
  have hp12 := hc32.1
  have hc33 := hc32.2
  have hp13 := hc33.1
  have hc34 := hc33.2
  have hp20 := hc34.1
  have hc35 := hc34.2
  have hp21 := hc35.1
  have hc36 := hc35.2
  have hp22 := hc36.1
  have hc37 := hc36.2
  have hp23 := hc37.1
  have hc38 := hc37.2
  have hp30 := hc38.1
  have hc39 := hc38.2
  have hp31 := hc39.1
  have hc40 := hc39.2
  have hp32 := hc40.1
  have hc41 := hc40.2
  have hp33 := hc41.1
  clear h_core' hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8
  clear hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17
  clear hc18 hc19 hc20 hc21 hc22 hc23 hc24 hc25 hc26
  clear hc27 hc28 hc29 hc30 hc31 hc32 hc33 hc34 hc35
  clear hc36 hc37 hc38 hc39 hc40 hc41
  obtain ⟨S, hSle, hv0123val, h_inner, hwidth_hl, hwidth_ll⟩ := shiftPower
  -- CPU clock bounds discharge the read-back and write guarantees. All children use the
  -- same activity expression, the sum of the explicit opcode selectors.
  have h_clk : Readers.ClkDiscipline (input_state_clk_0_16 + input_state_clk_16_24 * 65536)
      (input_isSll + input_isSllw) :=
    Readers.ClkDiscipline.of_cpuState_spec (h_cpu (bool_of_mul_pred _hE2))
  refine ⟨fun hreal => ?_, ?_⟩
  · intro hsll
    -- Read both parts of the source limbs at the widths fixed by the shift power.
    have hll0 := byteRowSpec_range_val (hbyte2 hreal)
    have hhl0 := byteRowSpec_range_val (hbyte3 hreal)
    have hll1 := byteRowSpec_range_val (hbyte4 hreal)
    have hhl1 := byteRowSpec_range_val (hbyte5 hreal)
    have hll2 := byteRowSpec_range_val (hbyte6 hreal)
    have hhl2 := byteRowSpec_range_val (hbyte7 hreal)
    have hll3 := byteRowSpec_range_val (hbyte8 hreal)
    have hhl3 := byteRowSpec_range_val (hbyte9 hreal)
    rw [hwidth_ll] at hll0 hll1 hll2 hll3
    rw [hwidth_hl] at hhl0 hhl1 hhl2 hhl3
    have h_diff : ((input_adapter_op_c_memory_prev_value[0] - (env.get (i₀+4) + env.get (i₀+4+1)*2 + env.get (i₀+4+2)*4
        + env.get (i₀+4+3)*8 + env.get (i₀+4+4)*16 + env.get (i₀+4+5)*32)) * (64:ZMod p)⁻¹).val < 1024 := by
      have hb := hbyte1 hreal
      have hbd := (byteRowSpec_range (n := 10) _ (by decide)).mp hb
      rw [show (2:ℕ)^10 = 1024 from by norm_num] at hbd
      convert hbd using 3
      ring
    -- Bit-split decompositions, `limb_result` reassembly, and the `is_sll`-collapsed placements.
    have hb0dec : input_adapter_op_b_memory_prev_value[0] * env.get (i₀+4+6+2)
        = env.get (i₀+4+6+3+4+4) * ((65536:ℕ):ZMod p) + env.get (i₀+4+6+3+4) * env.get (i₀+4+6+2) := by
      push_cast; linear_combination hsplit0
    have hb1dec : input_adapter_op_b_memory_prev_value[1] * env.get (i₀+4+6+2)
        = env.get (i₀+4+6+3+4+4+1) * ((65536:ℕ):ZMod p) + env.get (i₀+4+6+3+4+1) * env.get (i₀+4+6+2) := by
      push_cast; linear_combination hsplit1
    have hb2dec : input_adapter_op_b_memory_prev_value[2] * env.get (i₀+4+6+2)
        = env.get (i₀+4+6+3+4+4+2) * ((65536:ℕ):ZMod p) + env.get (i₀+4+6+3+4+2) * env.get (i₀+4+6+2) := by
      push_cast; linear_combination hsplit2
    have hb3dec : input_adapter_op_b_memory_prev_value[3] * env.get (i₀+4+6+2)
        = env.get (i₀+4+6+3+4+4+3) * ((65536:ℕ):ZMod p) + env.get (i₀+4+6+3+4+3) * env.get (i₀+4+6+2) := by
      push_cast; linear_combination hsplit3
    have hlr0 : env.get (i₀+4+6+3+4+4+4) = env.get (i₀+4+6+3+4) * env.get (i₀+4+6+2) := by
      linear_combination hreass0
    have hlr1 : env.get (i₀+4+6+3+4+4+4+1) = env.get (i₀+4+6+3+4+1) * env.get (i₀+4+6+2) + env.get (i₀+4+6+3+4+4) := by
      linear_combination hreass1
    have hlr2 : env.get (i₀+4+6+3+4+4+4+2) = env.get (i₀+4+6+3+4+2) * env.get (i₀+4+6+2) + env.get (i₀+4+6+3+4+4+1) := by
      linear_combination hreass2
    have hlr3 : env.get (i₀+4+6+3+4+4+4+3) = env.get (i₀+4+6+3+4+3) * env.get (i₀+4+6+2) + env.get (i₀+4+6+3+4+4+2) := by
      linear_combination hreass3
    rw [hsll, one_mul] at hp00 hp01 hp02 hp03 hp10 hp11 hp12 hp13 hp20 hp21 hp22 hp23 hp30 hp31 hp32 hp33
    -- Selector facts (one-hot, `is_sll`-substituted byte-shift = `cb4 + 2·cb5`).
    have hs0sel : env.get (i₀+4+6+3) * (env.get (i₀+4+4) + env.get (i₀+4+5)*2 - 0) = 0 := by
      rw [hsll] at hsu0sel; linear_combination hsu0sel
    have hs1sel : env.get (i₀+4+6+3+1) * (env.get (i₀+4+4) + env.get (i₀+4+5)*2 - 1) = 0 := by
      rw [hsll] at hsu1sel; linear_combination hsu1sel
    have hs2sel : env.get (i₀+4+6+3+2) * (env.get (i₀+4+4) + env.get (i₀+4+5)*2 - 2) = 0 := by
      rw [hsll] at hsu2sel; linear_combination hsu2sel
    have hs3sel : env.get (i₀+4+6+3+3) * (env.get (i₀+4+4) + env.get (i₀+4+5)*2 - 3) = 0 := by
      rw [hsll] at hsu3sel; linear_combination hsu3sel
    have hssum : env.get (i₀+4+6+3) + env.get (i₀+4+6+3+1) + env.get (i₀+4+6+3+2) + env.get (i₀+4+6+3+3) = 1 := by
      rw [hreal, one_mul] at hsusum
      exact sub_eq_zero.mp hsusum
    have h_c0_lt : input_adapter_op_c_memory_prev_value[0].val < 65536 := by
      have h := hc_u64 0; norm_num at h ⊢; exact h
    -- Reduce the goal and apply the native assembly.
    have hLHS : (Vector.mapRange 4 fun i => env.get (i₀ + i))
        = (#v[env.get i₀, env.get (i₀+1), env.get (i₀+2), env.get (i₀+3)] : Word (ZMod p)) := by
      apply Vector.ext; intro i hi
      simp only [Vector.getElem_mapRange, circuit_norm]
      interval_cases i <;> rfl
    have hbword : Word.toBitVec64 input_adapter_op_b_memory_prev_value
        = Word.toBitVec64 (#v[input_adapter_op_b_memory_prev_value[0], input_adapter_op_b_memory_prev_value[1], input_adapter_op_b_memory_prev_value[2], input_adapter_op_b_memory_prev_value[3]] : Word (ZMod p)) := by
      congr 1; apply Vector.ext; intro i hi; interval_cases i <;> rfl
    rw [hLHS, sll_rv64_eq, ShiftLeftCore.toBitVec64_toNat_mod64 hc_u64, hbword]
    exact ShiftLeftCore.sll_assembly S hSle (2^S) (2^(16-S))
      (by rw [← pow_add, Nat.add_sub_cancel' (show S ≤ 16 by omega)]; norm_num) (by positivity) rfl rfl
      hv0123val h_inner (bool_of_mul_pred hcb4b) (bool_of_mul_pred hcb5b) h_c0_lt
      (ShiftLeftCore.cb_sum6_val_lt_64 (bool_of_mul_pred hcb0b) (bool_of_mul_pred hcb1b)
        (bool_of_mul_pred hcb2b) (bool_of_mul_pred hcb3b) (bool_of_mul_pred hcb4b) (bool_of_mul_pred hcb5b))
      h_diff hs0sel hs1sel hs2sel hs3sel hssum hb0dec hb1dec hb2dec hb3dec hlr0 hlr1 hlr2 hlr3
      hll0 hhl0 hll1 hhl1 hll2 hhl2 hll3 hhl3
      hp00 hp01 hp02 hp03 hp10 hp11 hp12 hp13 hp20 hp21 hp22 hp23 hp30 hp31 hp32 hp33
  · exact ⟨Or.inr ⟨bool_of_mul_pred _hE2, bool_of_mul_pred _hE2, h_clk⟩,
      Or.inr ⟨bool_of_mul_pred _hE2, a_isU64, h_clk.at_four⟩,
      (bool_of_mul_pred _hE2)⟩

end SP1Clean.ShiftLeftChip.SoundSll
