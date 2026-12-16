import SP1Clean.Proofs.Chips.ShiftRightChip.Defs
import SP1Clean.Proofs.Chips.ShiftRightChip.Math
import SP1Clean.Proofs.Chips.ShiftRightChip.Flags
import SP1Clean.Proofs.CircuitProofStart

/-! # `ShiftRightChip` — sraw conjunct soundness (split for parallel compilation)

Arithmetic word right-shift (SRAW) conjunct, proved as a standalone `GeneralFormalCircuit.Soundness`
over a single-conjunct local `Spec`. -/

namespace SP1Clean.ShiftRightChip.SoundSraw

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]
attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- The `sraw` conjunct of `ShiftRightChip.Spec`, as a standalone single-conjunct spec. -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  input.is_real = 1 →
    (cols.is_sraw = 1 →
      Word.toBitVec64 cols.a = RV64.sraw (Word.toBitVec64 input.adapter.op_c_memory.prev_value)
        (Word.toBitVec64 input.adapter.op_b_memory.prev_value))

set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Soundness of the `sraw` conjunct. -/
theorem soundness : GeneralFormalCircuit.Soundness (ZMod p) main Assumptions Spec := by
  circuit_proof_start_early_struct
  simp only [Inputs.is_real] at h_assumptions ⊢
  obtain ⟨h_cpu, h_msb1, h_msb2, h_msb3, h_alu, h_regwrite, h_sum_b,
    h_srl_b, h_sra_b, h_srlw_b, h_sraw_b, h_core,
    h_byte0, h_byte1, h_byte2, h_byte3, h_byte4, h_byte5, h_byte6, h_byte7, h_byte8⟩ := h_holds
  have h_core' := h_core trivial
  simp only [ShiftRightCore.circuit, circuit_norm] at h_core'
  have rangeProof := CoreSpec.result_isU64 h_core'
  simp only [ShiftBounds.withinLimb, Vector.getElem_mapRange, circuit_norm] at rangeProof
  have hregW := fun active =>
    rangeProof h_assumptions.1 h_msb1 h_msb3 h_srl_b h_sra_b h_srlw_b h_sraw_b active
      (h_byte2 active) (h_byte3 active) (h_byte4 active) (h_byte5 active)
      (h_byte6 active) (h_byte7 active) (h_byte8 active)
  clear rangeProof
  simp only [ShiftRightChip.CoreSpec, Vector.getElem_mapRange, circuit_norm] at h_core'
  obtain ⟨h_wimm, h_b0, h_b1, h_b2, h_b3, h_b4, h_b5,
    h_s0w, h_s0b, h_s1w, h_s1b, h_s2w, h_s2b, h_s3w, h_s3b, h_onehot,
    h_v01, h_v012, h_v0123,
    h_split0, h_split1, h_split2, h_split3,
    h_lr0, h_lr1, h_lr2, h_lr3,
    h_msbz, h_smv, h_srwz,
    h_o0, h_o1, h_o2, h_o3, h_o4, h_o5, h_o6, h_o7,
    h_o8, h_o9, h_o10, h_o11, h_o12, h_o13, h_o14, h_o15,
    h_w0, h_w1, h_w2, h_w3, h_w4, h_w5,
    h_opa0⟩ := h_core'
  clear h_core
  -- CPU, reader and write interactions share the explicit selector sum.
  -- CPUState's clock bounds therefore supply the reader and write guarantees.
  have h_clk := Readers.ClkDiscipline.of_cpuState_spec (h_cpu (bool_of_mul_pred h_sum_b))
  refine ⟨?spec, ?aluA,
    Or.inr ⟨bool_of_mul_pred h_sum_b, hregW,
      h_clk.at_four⟩,
    (bool_of_mul_pred h_sum_b)⟩
  case spec =>
      intro hreal hsraw
      -- Same discipline inside the conjunct: everything the `refine` above already consumed, the
      -- sixteen `o`-column constraints (SRA/SRL-only; SRAW reads the `w` columns), and the input
      -- binders reachable only through `h_input` -- hence its cleanup is hoisted up to here.
      clear h_cpu h_msb1 h_alu h_regwrite hregW h_clk
      clear h_wimm h_s0b h_s1b h_s2b h_s3b h_msbz h_srwz h_opa0
      clear h_o0 h_o1 h_o2 h_o3 h_o4 h_o5 h_o6 h_o7
      clear h_o8 h_o9 h_o10 h_o11 h_o12 h_o13 h_o14 h_o15
      clear h_split3 h_lr2 h_lr3
      change U16MSBOperation.circuit.Assumptions { a := input_adapter_op_b_memory_prev_value[1], cols := { msb := env.get (i₀ + 4) }, is_real := input_isSraw } →
        U16MSBOperation.circuit.Spec { a := input_adapter_op_b_memory_prev_value[1], cols := { msb := env.get (i₀ + 4) }, is_real := input_isSraw } at h_msb2
      -- Rebuild the bound proofs after normalization so these hypotheses no longer
      -- retain the input equality through hidden `GetElem` proof arguments.
      change input_isSrl + input_isSra + input_isSrlw + input_isSraw = 1 →
        byteChannel.Guarantees
          { opcode := 6,
            a := (input_adapter_op_c_memory_prev_value[0] -
              (env.get (i₀ + 4 + 1 + 1) * 1 + env.get (i₀ + 4 + 1 + 1 + 1) * 2 +
               env.get (i₀ + 4 + 1 + 1 + 2) * 4 + env.get (i₀ + 4 + 1 + 1 + 3) * 8 +
               env.get (i₀ + 4 + 1 + 1 + 4) * 16 + env.get (i₀ + 4 + 1 + 1 + 5) * 32)) * 64⁻¹,
            b := 10, c := 0 } env.data at h_byte0
      clear h_input
      clear input_adapter_op_a
      clear input_adapter_op_a_0
      clear input_adapter_op_b
      clear input_adapter_op_c
      clear input_adapter_imm_c
      clear input_var_state_clk_high
      clear input_var_state_clk_16_24
      clear input_var_state_clk_0_16
      clear input_var_state_pc
      clear input_state_clk_high
      clear input_state_clk_16_24
      clear input_state_clk_0_16
      clear input_state_pc
      clear input_var_adapter_op_a
      clear input_var_adapter_op_a_0
      clear input_var_adapter_op_b
      clear input_var_adapter_op_c
      clear input_var_adapter_imm_c
      clear input_var_adapter_op_a_memory_prev_value
      clear input_adapter_op_a_memory_prev_value
      clear input_var_adapter_op_a_memory_access_timestamp_prev_low
      clear input_var_adapter_op_a_memory_access_timestamp_diff_low_limb
      clear input_adapter_op_a_memory_access_timestamp_prev_low
      clear input_adapter_op_a_memory_access_timestamp_diff_low_limb
      clear input_var_adapter_op_b_memory_access_timestamp_prev_low
      clear input_var_adapter_op_b_memory_access_timestamp_diff_low_limb
      clear input_adapter_op_b_memory_access_timestamp_prev_low
      clear input_adapter_op_b_memory_access_timestamp_diff_low_limb
      clear input_var_adapter_op_c_memory_access_timestamp_prev_low
      clear input_var_adapter_op_c_memory_access_timestamp_diff_low_limb
      clear input_adapter_op_c_memory_access_timestamp_prev_low
      clear input_adapter_op_c_memory_access_timestamp_diff_low_limb
      -- `is_sraw = 1` forces the other three variant flags to 0 (single-op selection).
      obtain ⟨h_srl0, h_sra0, h_srlw0⟩ :=
        single_flag hsraw (bool_of_mul_pred h_srl_b) (bool_of_mul_pred h_sra_b)
          (bool_of_mul_pred h_srlw_b)
          (by rcases bool_of_mul_pred h_sum_b with h | h
              · exact Or.inl (by linear_combination h)
              · exact Or.inr (by linear_combination h))
      clear h_srl_b h_sra_b h_srlw_b h_sum_b
      have hcolsa : (Vector.mapRange 4 fun i => env.get (i₀ + i) : Word (ZMod p))
          = #v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2), env.get (i₀ + 3)] := by
        apply Vector.ext; intro i hi
        simp only [Vector.getElem_mapRange, circuit_norm]
        interval_cases i <;> rfl
      obtain ⟨h_rs1U, h_rs2U⟩ := h_assumptions
      set cb0 := env.get (i₀ + 4 + 1 + 1)
      set cb1 := env.get (i₀ + 4 + 1 + 1 + 1)
      set cb2 := env.get (i₀ + 4 + 1 + 1 + 2)
      set cb3 := env.get (i₀ + 4 + 1 + 1 + 3)
      set cb4 := env.get (i₀ + 4 + 1 + 1 + 4)
      set cb5 := env.get (i₀ + 4 + 1 + 1 + 5)
      set ll0 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3)
      set ll1 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 1)
      set ll2 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 2)
      set ll3 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 3)
      set hl0 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4)
      set hl1 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 1)
      set hl2 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 2)
      set hl3 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 3)
      have lt_ll0 := byteRowSpec_range_val (h_byte1 hreal)
      have lt_lh0 := byteRowSpec_range_val (h_byte2 hreal)
      have lt_ll1 := byteRowSpec_range_val (h_byte3 hreal)
      have lt_lh1 := byteRowSpec_range_val (h_byte4 hreal)
      have lt_ll2 := byteRowSpec_range_val (h_byte5 hreal)
      have lt_lh2 := byteRowSpec_range_val (h_byte6 hreal)
      have lt_ll3 := byteRowSpec_range_val (h_byte7 hreal)
      have lt_lh3 := byteRowSpec_range_val (h_byte8 hreal)
      have b_cb0 := bool_of_mul_pred h_b0
      have b_cb1 := bool_of_mul_pred h_b1
      have b_cb2 := bool_of_mul_pred h_b2
      have b_cb3 := bool_of_mul_pred h_b3
      have b_cb4 := bool_of_mul_pred h_b4
      have b_cb5 := bool_of_mul_pred h_b5
      clear h_b0 h_b1 h_b2 h_b3 h_b4 h_b5
      clear h_byte1 h_byte2 h_byte3 h_byte4 h_byte5 h_byte6 h_byte7 h_byte8
      set v0123 := env.get (i₀ + 4 + 1 + 1 + 6 + 1)
      set v012 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 1)
      set v01 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 2)
      -- Forget the `let`-bodies: `set`'s `let`-bindings otherwise wrap the carrier as `id (ZMod p)`,
      -- which blocks `linear_combination`/`ring`'s instance synthesis. The `with h…_def` equations
      -- these `set`s used to name were never cited anywhere, and every entry they added to the context
      -- was re-walked by each later `set`/`clear_value`, so they are gone.
      clear_value cb0 cb1 cb2 cb3 cb4 cb5 ll0 ll1 ll2 ll3 hl0 hl1 hl2 hl3 v0123 v012 v01
      have eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1) := by
        linear_combination h_v01
      have eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1) := by
        linear_combination h_v012
      have eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1) := by
        linear_combination h_v0123
      clear h_v01 h_v012 h_v0123
      have h_b0_dec : input_adapter_op_b_memory_prev_value[0] * v0123
          = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123 := by
        have h := h_split0; push_cast; linear_combination h
      have h_b1_dec : input_adapter_op_b_memory_prev_value[1] * v0123
          = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123 := by
        have h := h_split1; push_cast; linear_combination h
      -- limb-2 split is de-gated (e14 = 0) on SRAW, forcing `ll2 = 0`.
      have h_split2_dec : hl2 * 65536 + ll2 * v0123 = 0 := by
        have h := h_split2; rw [h_srl0, h_sra0] at h; linear_combination -h
      clear h_split0 h_split1 h_split2
      rw [ShiftBounds.cb4sum_natCast] at lt_ll0 lt_ll1 lt_ll2 lt_ll3 lt_lh0 lt_lh1 lt_lh2 lt_lh3
      have hp17 : 2 ^ 17 < p := Fact.out
      have hne2 : (2 : ZMod p) ≠ 0 := by
        intro h; have := val_2_zmod_p (p := p); rw [h, ZMod.val_zero] at this; exact absurd this (by norm_num)
      have hne3 : (3 : ZMod p) ≠ 0 := by
        intro h; have h3 : (3 : ZMod p).val = 3 := val_3_zmod_p
        rw [h, ZMod.val_zero] at h3; exact absurd h3 (by norm_num)
      obtain ⟨-, h_ll2_0⟩ := ShiftRightMath.higher_lower_zero b_cb0 b_cb1 b_cb2 b_cb3
        eq_v01 eq_v012 eq_v0123 lt_lh2 lt_ll2 h_split2_dec
      have h_c0mod32 : input_adapter_op_c_memory_prev_value[0].val % 32
          = (cb0 + cb1 * 2 + cb2 * 4 + cb3 * 8 + cb4 * 16 : ZMod p).val := by
        refine ShiftRightMath.is_mod_32 b_cb0 b_cb1 b_cb2 b_cb3 b_cb4 b_cb5 (by simpa using h_rs2U 0) ?_
        have he := byteRowSpec_range_val (h_byte0 hreal)
        have h10v : ((10 : ZMod p)).val = 10 := by
          rw [show (10 : ZMod p) = ((10 : ℕ) : ZMod p) by push_cast; rfl]
          exact ZMod.val_natCast_of_lt (by omega)
        rw [h10v, show (2 : ℕ) ^ 10 = 1024 by norm_num] at he
        simpa using he
      clear h_byte0
      set su0 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 4)
      set su1 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 4 + 1)
      set su2 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 4 + 2)
      set su3 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 4 + 3)
      set lr0 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4)
      set lr1 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 1)
      set smv := env.get (i₀ + 4 + 1 + 1 + 6)
      set srwmsb := env.get (i₀ + 5)
      clear_value su0 su1 su2 su3 lr0 lr1 smv srwmsb
      have honehot1 : su0 + su1 + su2 + su3 = 1 := by
        rw [hreal, one_mul] at h_onehot
        exact sub_eq_zero.mp h_onehot
      have eq_lr0 : lr0 = hl0 + ll1 * v0123 := by
        linear_combination h_lr0
      have eq_lr1 : lr1 = hl1 + ll2 * v0123 := by
        linear_combination h_lr1
      clear h_lr0 h_lr1 h_onehot
      have eq_smv : smv = env.get (i₀ + 4) * v0123 := by
        have hh := h_smv; linear_combination hh
      clear h_smv
      -- `b_msb = op_b[1] sign` (gated `is_sraw`), via `U16MSBOperation` gadget `h_msb2`.
      have h_msb_eq2 : env.get (i₀ + 4)
          = if input_adapter_op_b_memory_prev_value[1].val ≥ 32768 then 1 else 0 := by
        have hsp := (h_msb2 ⟨fun _ => h_rs1U 1, bool_of_mul_pred h_sraw_b⟩).2 hsraw
        exact hsp
      clear h_msb2 h_sraw_b
      have h_lowmsb : (BitVec.extractLsb' 0 32 (Word.toBitVec64 input_adapter_op_b_memory_prev_value)).msb
          = decide (input_adapter_op_b_memory_prev_value[1].val ≥ 32768) := low32_msb_eq_b1 h_rs1U
      have a2eq : env.get (i₀ + 2) = srwmsb * 65535 := by
        have hh := h_w4; rw [hsraw, h_srlw0] at hh; linear_combination hh
      have a3eq : env.get (i₀ + 3) = srwmsb * 65535 := by
        have hh := h_w5; rw [hsraw, h_srlw0] at hh; linear_combination hh
      rw [hcolsa]
      by_cases hb1 : input_adapter_op_b_memory_prev_value[1].val ≥ 32768
      · -- b_msb = 1 (negative low-32): sign-extended arithmetic word shift.
        have hbmsb1 : env.get (i₀ + 4) = 1 := by rw [h_msb_eq2, ite_eq_left hb1]
        have hlowtrue : (BitVec.extractLsb' 0 32
            (Word.toBitVec64 input_adapter_op_b_memory_prev_value)).msb = true := by
          rw [h_lowmsb]; simp [hb1]
        have eq_smv1 : smv = v0123 := by rw [eq_smv, hbmsb1, one_mul]
        rcases b_cb4 with hcb4 | hcb4
        · -- byteShift = 0: a[0] = limb_result[0], a[1] = limb_result[1] + sraFill.
          have su1z : su1 = 0 := by
            have hh := h_s1w; rw [hcb4, h_srl0, h_sra0] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su2z : su2 = 0 := by
            have hh := h_s2w; rw [hcb4, h_srl0, h_sra0] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su3z : su3 = 0 := by
            have hh := h_s3w; rw [hcb4, h_srl0, h_sra0] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su0o : su0 = 1 := by
            have hh := honehot1; rw [su1z, su2z, su3z] at hh; simpa using hh
          have ha0 : env.get i₀ = lr0 := by
            have hh := h_w0; rw [hsraw, h_srlw0, su0o] at hh; linear_combination hh
          have ha1 : env.get (i₀ + 1) = lr1 + (((65536 : ℕ) : ZMod p) - v0123) := by
            have hh := h_w1; rw [hsraw, h_srlw0, su0o, hbmsb1, eq_smv1] at hh
            push_cast; linear_combination hh
          have hr0 : (#v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2),
                env.get (i₀ + 3)] : Word (ZMod p))[0].val < 2 ^ 16 := by
            show (env.get i₀).val < 2 ^ 16
            rw [ha0, eq_lr0]
            exact ShiftRightMath.limb_result_lt b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123 lt_lh0 lt_ll1
          have hr1 : (#v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2),
                env.get (i₀ + 3)] : Word (ZMod p))[1].val < 2 ^ 16 := by
            show (env.get (i₀ + 1)).val < 2 ^ 16
            rw [ha1, eq_lr1, h_ll2_0, zero_mul, add_zero]
            exact ShiftRightMath.sign_fill_lt b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123 lt_lh1
          have hm : srwmsb = if (#v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2),
                env.get (i₀ + 3)] : Word (ZMod p))[1].val ≥ 32768 then 1 else 0 := by
            show srwmsb = if (env.get (i₀ + 1)).val ≥ 32768 then 1 else 0
            have hsp := (h_msb3 ⟨fun _ => by
                show (env.get (i₀ + 1)).val < 2 ^ 16
                rw [ha1, eq_lr1, h_ll2_0, zero_mul, add_zero]
                exact ShiftRightMath.sign_fill_lt b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123 lt_lh1,
              Or.inr (by rw [h_srlw0, hsraw]; ring)⟩).2 (by rw [h_srlw0, hsraw]; ring)
            simpa using hsp
          refine sraw_div_to_bitvec_true _ _ _ h_rs1U h_rs2U srwmsb hr0 hr1 hm ?_ ?_ hlowtrue ?_
          · show env.get (i₀ + 2) = srwmsb * 65535
            exact a2eq
          · show env.get (i₀ + 3) = srwmsb * 65535
            exact a3eq
          · show (HWord.toBitVec32 #v[env.get i₀, env.get (i₀ + 1)]).toNat
                = 2 ^ 32 - 1 - (2 ^ 32 - 1
                    - (HWord.toBitVec32 #v[input_adapter_op_b_memory_prev_value[0],
                        input_adapter_op_b_memory_prev_value[1]]).toNat)
                    / 2 ^ (input_adapter_op_c_memory_prev_value[0].val % 32)
            rw [ha0, ha1, eq_lr0, eq_lr1, h_ll2_0, zero_mul, add_zero, h_c0mod32]
            exact ShiftRightMath.sraw_dispatch_0_msb1 b_cb0 b_cb1 b_cb2 b_cb3 hcb4 eq_v01 eq_v012 eq_v0123
              lt_ll0 lt_lh0 lt_ll1 lt_lh1 h_b0_dec h_b1_dec
        · -- byteShift = 1: a[0] = limb_result[1] + sraFill, a[1] = bmsb·65535 = 65535.
          have su0z : su0 = 0 := by
            have hh := h_s0w; rw [hcb4, h_srl0, h_sra0] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su2z : su2 = 0 := by
            have hh := h_s2w; rw [hcb4, h_srl0, h_sra0] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su3z : su3 = 0 := by
            have hh := h_s3w; rw [hcb4, h_srl0, h_sra0] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su1o : su1 = 1 := by
            have hh := honehot1; rw [su0z, su2z, su3z] at hh; simpa using hh
          have ha0 : env.get i₀ = lr1 + (((65536 : ℕ) : ZMod p) - v0123) := by
            have hh := h_w2; rw [hsraw, h_srlw0, su1o, hbmsb1, eq_smv1] at hh
            push_cast; linear_combination hh
          have ha1 : env.get (i₀ + 1) = ((65535 : ℕ) : ZMod p) := by
            have hh := h_w3; rw [hsraw, h_srlw0, su1o, hbmsb1] at hh
            push_cast; linear_combination hh
          have hr0 : (#v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2),
                env.get (i₀ + 3)] : Word (ZMod p))[0].val < 2 ^ 16 := by
            show (env.get i₀).val < 2 ^ 16
            rw [ha0, eq_lr1, h_ll2_0, zero_mul, add_zero]
            exact ShiftRightMath.sign_fill_lt b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123 lt_lh1
          have hr1 : (#v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2),
                env.get (i₀ + 3)] : Word (ZMod p))[1].val < 2 ^ 16 := by
            show (env.get (i₀ + 1)).val < 2 ^ 16
            rw [ha1, ZMod.val_natCast_of_lt (by omega : (65535 : ℕ) < p)]; omega
          have hm : srwmsb = if (#v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2),
                env.get (i₀ + 3)] : Word (ZMod p))[1].val ≥ 32768 then 1 else 0 := by
            show srwmsb = if (env.get (i₀ + 1)).val ≥ 32768 then 1 else 0
            have hsp := (h_msb3 ⟨fun _ => by
                show (env.get (i₀ + 1)).val < 2 ^ 16
                rw [ha1, ZMod.val_natCast_of_lt (by omega : (65535 : ℕ) < p)]; omega,
              Or.inr (by rw [h_srlw0, hsraw]; ring)⟩).2 (by rw [h_srlw0, hsraw]; ring)
            simpa using hsp
          refine sraw_div_to_bitvec_true _ _ _ h_rs1U h_rs2U srwmsb hr0 hr1 hm ?_ ?_ hlowtrue ?_
          · show env.get (i₀ + 2) = srwmsb * 65535
            exact a2eq
          · show env.get (i₀ + 3) = srwmsb * 65535
            exact a3eq
          · show (HWord.toBitVec32 #v[env.get i₀, env.get (i₀ + 1)]).toNat
                = 2 ^ 32 - 1 - (2 ^ 32 - 1
                    - (HWord.toBitVec32 #v[input_adapter_op_b_memory_prev_value[0],
                        input_adapter_op_b_memory_prev_value[1]]).toNat)
                    / 2 ^ (input_adapter_op_c_memory_prev_value[0].val % 32)
            rw [ha0, ha1, eq_lr1, h_ll2_0, zero_mul, add_zero, h_c0mod32]
            exact ShiftRightMath.sraw_dispatch_1_msb1 b_cb0 b_cb1 b_cb2 b_cb3 hcb4 eq_v01 eq_v012 eq_v0123
              lt_ll0 lt_lh0 lt_ll1 lt_lh1 h_b0_dec h_b1_dec
      · -- b_msb = 0 (non-negative low-32): identical to SRLW (logical word shift, then sign-extend).
        have hbmsb0 : env.get (i₀ + 4) = 0 := by rw [h_msb_eq2, ite_eq_right hb1]
        have hlowfalse : (BitVec.extractLsb' 0 32
            (Word.toBitVec64 input_adapter_op_b_memory_prev_value)).msb = false := by
          rw [h_lowmsb]; simp [hb1]
        have hsmv0 : smv = 0 := by rw [eq_smv, hbmsb0, zero_mul]
        rcases b_cb4 with hcb4 | hcb4
        · -- byteShift = 0.
          have su1z : su1 = 0 := by
            have hh := h_s1w; rw [hcb4, h_srl0, h_sra0] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su2z : su2 = 0 := by
            have hh := h_s2w; rw [hcb4, h_srl0, h_sra0] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su3z : su3 = 0 := by
            have hh := h_s3w; rw [hcb4, h_srl0, h_sra0] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su0o : su0 = 1 := by
            have hh := honehot1; rw [su1z, su2z, su3z] at hh; simpa using hh
          have ha0 : env.get i₀ = lr0 := by
            have hh := h_w0; rw [hsraw, h_srlw0, su0o] at hh; linear_combination hh
          have ha1 : env.get (i₀ + 1) = lr1 := by
            have hh := h_w1; rw [hsraw, h_srlw0, su0o, hbmsb0, hsmv0] at hh
            linear_combination hh
          have hr0 : (#v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2),
                env.get (i₀ + 3)] : Word (ZMod p))[0].val < 2 ^ 16 := by
            show (env.get i₀).val < 2 ^ 16
            rw [ha0, eq_lr0]
            exact ShiftRightMath.limb_result_lt b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123 lt_lh0 lt_ll1
          have hr1 : (#v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2),
                env.get (i₀ + 3)] : Word (ZMod p))[1].val < 2 ^ 16 := by
            show (env.get (i₀ + 1)).val < 2 ^ 16
            rw [ha1, eq_lr1]
            exact ShiftRightMath.limb_result_lt b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123 lt_lh1 lt_ll2
          have hm : srwmsb = if (#v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2),
                env.get (i₀ + 3)] : Word (ZMod p))[1].val ≥ 32768 then 1 else 0 := by
            show srwmsb = if (env.get (i₀ + 1)).val ≥ 32768 then 1 else 0
            have hsp := (h_msb3 ⟨fun _ => by
                show (env.get (i₀ + 1)).val < 2 ^ 16
                rw [ha1, eq_lr1]
                exact ShiftRightMath.limb_result_lt b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123
                  lt_lh1 lt_ll2,
              Or.inr (by rw [h_srlw0, hsraw]; ring)⟩).2 (by rw [h_srlw0, hsraw]; ring)
            simpa using hsp
          refine sraw_div_to_bitvec_false _ _ _ h_rs1U h_rs2U srwmsb hr0 hr1 hm ?_ ?_ hlowfalse ?_
          · show env.get (i₀ + 2) = srwmsb * 65535
            exact a2eq
          · show env.get (i₀ + 3) = srwmsb * 65535
            exact a3eq
          · show (HWord.toBitVec32 #v[env.get i₀, env.get (i₀ + 1)]).toNat
                = (HWord.toBitVec32 #v[input_adapter_op_b_memory_prev_value[0],
                    input_adapter_op_b_memory_prev_value[1]]).toNat
                  / 2 ^ (input_adapter_op_c_memory_prev_value[0].val % 32)
            rw [ha0, ha1, eq_lr0, eq_lr1, h_ll2_0, zero_mul, add_zero, h_c0mod32]
            exact ShiftRightMath.srlw_dispatch_0 b_cb0 b_cb1 b_cb2 b_cb3 hcb4 eq_v01 eq_v012 eq_v0123
              lt_ll0 lt_lh0 lt_ll1 lt_lh1 h_b0_dec h_b1_dec
        · -- byteShift = 1.
          have su0z : su0 = 0 := by
            have hh := h_s0w; rw [hcb4, h_srl0, h_sra0] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su2z : su2 = 0 := by
            have hh := h_s2w; rw [hcb4, h_srl0, h_sra0] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su3z : su3 = 0 := by
            have hh := h_s3w; rw [hcb4, h_srl0, h_sra0] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su1o : su1 = 1 := by
            have hh := honehot1; rw [su0z, su2z, su3z] at hh; simpa using hh
          have ha0 : env.get i₀ = lr1 := by
            have hh := h_w2; rw [hsraw, h_srlw0, su1o, hbmsb0, hsmv0] at hh
            linear_combination hh
          have ha1 : env.get (i₀ + 1) = 0 := by
            have hh := h_w3; rw [hsraw, h_srlw0, su1o, hbmsb0] at hh
            linear_combination hh
          have hr0 : (#v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2),
                env.get (i₀ + 3)] : Word (ZMod p))[0].val < 2 ^ 16 := by
            show (env.get i₀).val < 2 ^ 16
            rw [ha0, eq_lr1]
            exact ShiftRightMath.limb_result_lt b_cb0 b_cb1 b_cb2 b_cb3 eq_v01 eq_v012 eq_v0123 lt_lh1 lt_ll2
          have hr1 : (#v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2),
                env.get (i₀ + 3)] : Word (ZMod p))[1].val < 2 ^ 16 := by
            show (env.get (i₀ + 1)).val < 2 ^ 16
            rw [ha1, ZMod.val_zero]; omega
          have hm : srwmsb = if (#v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2),
                env.get (i₀ + 3)] : Word (ZMod p))[1].val ≥ 32768 then 1 else 0 := by
            show srwmsb = if (env.get (i₀ + 1)).val ≥ 32768 then 1 else 0
            have hsp := (h_msb3 ⟨fun _ => by
                show (env.get (i₀ + 1)).val < 2 ^ 16
                rw [ha1, ZMod.val_zero]; omega,
              Or.inr (by rw [h_srlw0, hsraw]; ring)⟩).2 (by rw [h_srlw0, hsraw]; ring)
            simpa using hsp
          refine sraw_div_to_bitvec_false _ _ _ h_rs1U h_rs2U srwmsb hr0 hr1 hm ?_ ?_ hlowfalse ?_
          · show env.get (i₀ + 2) = srwmsb * 65535
            exact a2eq
          · show env.get (i₀ + 3) = srwmsb * 65535
            exact a3eq
          · show (HWord.toBitVec32 #v[env.get i₀, env.get (i₀ + 1)]).toNat
                = (HWord.toBitVec32 #v[input_adapter_op_b_memory_prev_value[0],
                    input_adapter_op_b_memory_prev_value[1]]).toNat
                  / 2 ^ (input_adapter_op_c_memory_prev_value[0].val % 32)
            rw [ha0, ha1, eq_lr1, h_ll2_0, zero_mul, add_zero, h_c0mod32]
            exact ShiftRightMath.srlw_dispatch_1 b_cb0 b_cb1 b_cb2 b_cb3 hcb4 eq_v01 eq_v012 eq_v0123
              lt_ll0 lt_lh0 lt_ll1 lt_lh1 h_b0_dec h_b1_dec
  -- CPUState has no required channel; ALUTypeReader assumes `is_real` binary from the in-circuit gate.
  case aluA => exact Or.inr ⟨bool_of_mul_pred h_sum_b, bool_of_mul_pred h_sum_b,
    h_clk⟩
  -- The MSB gadgets expose empty requirement lists canonically; their local semantic
  -- assumptions no longer leak into the parent chip's channel-requirement tail.
end SP1Clean.ShiftRightChip.SoundSraw
