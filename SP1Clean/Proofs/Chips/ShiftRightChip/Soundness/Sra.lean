import SP1Clean.Proofs.Chips.ShiftRightChip.Defs
import SP1Clean.Proofs.Chips.ShiftRightChip.Soundness.Row
import SP1Clean.Proofs.Chips.ShiftRightChip.Math
import SP1Clean.Proofs.Chips.ShiftRightChip.Flags
import SP1Clean.Proofs.CircuitProofStart

/-! # `ShiftRightChip` — sra conjunct soundness (split for parallel compilation)

Arithmetic right-shift (SRA) conjunct, proved as a standalone `GeneralFormalCircuit.Soundness`
over a single-conjunct local `Spec`. -/

namespace SP1Clean.ShiftRightChip.SoundSra

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]
attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- The `sra` conjunct of `ShiftRightChip.Spec`, as a standalone single-conjunct spec. -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  input.is_real = 1 →
    (cols.is_sra = 1 →
      Word.toBitVec64 cols.a = RV64.sra (Word.toBitVec64 input.adapter.op_c_memory.prev_value)
        (Word.toBitVec64 input.adapter.op_b_memory.prev_value))

set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Soundness of the `sra` conjunct. -/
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
      intro hreal hsra
      -- Same discipline inside the conjunct: everything the `refine` above already consumed, the
      -- `w`-column constraints (SRAW-only), and the input binders reachable only through `h_input`
      -- -- hence the `h_input` cleanup is hoisted here from further down.
      clear h_cpu h_msb2 h_msb3 h_alu h_regwrite hregW h_clk
      clear h_wimm h_s0b h_s1b h_s2b h_s3b h_msbz h_srwz h_opa0
      clear h_w0 h_w1 h_w2 h_w3 h_w4 h_w5
      change U16MSBOperation.circuit.Assumptions { a := input_adapter_op_b_memory_prev_value[3], cols := { msb := env.get (i₀ + 4) }, is_real := input_isSra } →
        U16MSBOperation.circuit.Spec { a := input_adapter_op_b_memory_prev_value[3], cols := { msb := env.get (i₀ + 4) }, is_real := input_isSra } at h_msb1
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
      clear input_adapter_op_a input_adapter_op_a_0
      clear input_adapter_op_b input_adapter_op_c input_adapter_imm_c
      clear input_var_state_clk_high
      clear input_var_state_clk_16_24
      clear input_var_state_clk_0_16
      clear input_var_state_pc
      clear input_state_clk_high input_state_clk_16_24 input_state_clk_0_16 input_state_pc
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
      -- `is_sra = 1` forces the other three variant flags to 0 (single-op selection).
      obtain ⟨h_srl0, h_srlw0, h_sraw0⟩ :=
        single_flag hsra (bool_of_mul_pred h_srl_b) (bool_of_mul_pred h_srlw_b)
          (bool_of_mul_pred h_sraw_b)
          (by rcases bool_of_mul_pred h_sum_b with h | h
              · exact Or.inl (by linear_combination h)
              · exact Or.inr (by linear_combination h))
      clear h_srl_b h_srlw_b h_sraw_b h_sum_b
      -- Reduce the committed result column `cols.a` to its four `env.get`s.
      have hcolsa : (Vector.mapRange 4 fun i => env.get (i₀ + i) : Word (ZMod p))
          = #v[env.get i₀, env.get (i₀ + 1), env.get (i₀ + 2), env.get (i₀ + 3)] := by
        apply Vector.ext; intro i hi
        simp only [Vector.getElem_mapRange, circuit_norm]
        interval_cases i <;> rfl
      obtain ⟨h_rs1U, h_rs2U⟩ := h_assumptions
      -- Alias the committed columns (exact `env.get` index forms — Lean does not reduce the `i₀+4+1+…`).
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
      -- The variant flag-sum is 1 on the real SRL row, so the byte-pull guarantees fire.
      have lt_ll0 := byteRowSpec_range_val (h_byte1 hreal)
      have lt_lh0 := byteRowSpec_range_val (h_byte2 hreal)
      have lt_ll1 := byteRowSpec_range_val (h_byte3 hreal)
      have lt_lh1 := byteRowSpec_range_val (h_byte4 hreal)
      have lt_ll2 := byteRowSpec_range_val (h_byte5 hreal)
      have lt_lh2 := byteRowSpec_range_val (h_byte6 hreal)
      have lt_ll3 := byteRowSpec_range_val (h_byte7 hreal)
      have lt_lh3 := byteRowSpec_range_val (h_byte8 hreal)
      -- The six `c_bits` booleans.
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
      -- Eval-of-input bridges for the `op_b`/`op_c` register reads (from `h_input`).
      -- The three inverted-`v` encodings, as equations (`v0123 = v012 * (…)`, etc.). `simp [id_eq]`
      -- strips Clean's `id`-wrapped field elements so `linear_combination`/`ring` can synthesize.
      have eq_v01 : v01 = (1 + -cb0 + 1) * 2 * ((1 + -cb1) * 3 + 1) := by
        linear_combination h_v01
      have eq_v012 : v012 = v01 * ((1 + -cb2) * 15 + 1) := by
        linear_combination h_v012
      have eq_v0123 : v0123 = v012 * ((1 + -cb3) * 255 + 1) := by
        linear_combination h_v0123
      clear h_v01 h_v012 h_v0123
      -- The four limb-split decompositions `b_j * v0123 = hl_j * 65536 + ll_j * v0123` (limbs 2,3 de-gated
      -- by `e14 = is_srl + is_sra = 1`), bridged to the `((65536:ℕ):ZMod p)` form the close lemmas want.
      have h_b0_dec : input_adapter_op_b_memory_prev_value[0] * v0123
          = hl0 * ((65536 : ℕ) : ZMod p) + ll0 * v0123 := by
        have h := h_split0; push_cast; linear_combination h
      have h_b1_dec : input_adapter_op_b_memory_prev_value[1] * v0123
          = hl1 * ((65536 : ℕ) : ZMod p) + ll1 * v0123 := by
        have h := h_split1; push_cast; linear_combination h
      have h_b2_dec : input_adapter_op_b_memory_prev_value[2] * v0123
          = hl2 * ((65536 : ℕ) : ZMod p) + ll2 * v0123 := by
        have h := h_split2; rw [h_srl0, hsra] at h; push_cast; linear_combination h
      have h_b3_dec : input_adapter_op_b_memory_prev_value[3] * v0123
          = hl3 * ((65536 : ℕ) : ZMod p) + ll3 * v0123 := by
        have h := h_split3; rw [h_srl0, hsra] at h; push_cast; linear_combination h
      clear h_split0 h_split1 h_split2 h_split3
      -- Normalise the goal's shift count `c0.val % 64` to the `c_bits` sum (`is_mod_64`).
      have h_cbsum_lt := cbsum_val_lt_64 b_cb0 b_cb1 b_cb2 b_cb3 b_cb4 b_cb5
      have h_c0mod : input_adapter_op_c_memory_prev_value[0].val % 64
          = (cb0 + cb1 * 2 + cb2 * 4 + cb3 * 8 + cb4 * 16 + cb5 * 32 : ZMod p).val := by
        refine ShiftRightMath.is_mod_64 h_cbsum_lt (by simpa using h_rs2U 0) ?_
        have he := byteRowSpec_range_val (h_byte0 hreal)
        have h10v : ((10 : ZMod p)).val = 10 := by
          rw [show (10 : ZMod p) = ((10 : ℕ) : ZMod p) by push_cast; rfl]
          exact ZMod.val_natCast_of_lt (by have := Fact.out (p := 2 ^ 17 < p); omega)
        rw [h10v, show (2 : ℕ) ^ 10 = 1024 by norm_num] at he
        simpa using he
      clear h_byte0
      -- Bridge the byte-pull range facts to the `srl_close_su16_*_case` exponent form.
      rw [ShiftBounds.cb4sum_natCast] at lt_ll0 lt_ll1 lt_ll2 lt_ll3 lt_lh0 lt_lh1 lt_lh2 lt_lh3
      have hne2 : (2 : ZMod p) ≠ 0 := by
        intro h; have := val_2_zmod_p (p := p); rw [h, ZMod.val_zero] at this; exact absurd this (by norm_num)
      have hne3 : (3 : ZMod p) ≠ 0 := by
        intro h; have h3 : (3 : ZMod p).val = 3 := val_3_zmod_p
        rw [h, ZMod.val_zero] at h3; exact absurd h3 (by norm_num)
      -- Alias the shift-result columns.
      set su0 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 4)
      set su1 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 4 + 1)
      set su2 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 4 + 2)
      set su3 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 4 + 3)
      set lr0 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4)
      set lr1 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 1)
      set lr2 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 2)
      set lr3 := env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 3)
      set smv := env.get (i₀ + 4 + 1 + 1 + 6)
      clear_value su0 su1 su2 su3 lr0 lr1 lr2 lr3 smv
      -- One-hot of the byte-shift selectors; the limb_result decompositions; `sra_msb_v0123 = 0`.
      have honehot1 : su0 + su1 + su2 + su3 = 1 := by
        rw [hreal, one_mul] at h_onehot
        exact sub_eq_zero.mp h_onehot
      have eq_lr0 : lr0 = hl0 + ll1 * v0123 := by
        linear_combination h_lr0
      have eq_lr1 : lr1 = hl1 + ll2 * v0123 := by
        linear_combination h_lr1
      have eq_lr2 : lr2 = hl2 + ll3 * v0123 := by
        linear_combination h_lr2
      have eq_lr3 : lr3 = hl3 := by linear_combination h_lr3
      clear h_lr0 h_lr1 h_lr2 h_lr3 h_onehot
      have eq_smv : smv = env.get (i₀ + 4) * v0123 := by
        have hh := h_smv; linear_combination hh
      clear h_smv
      -- `rs1` eta, so the goal's `rs1.toBitVec64` matches the close lemma's `#v[rs1[0],…]`.
      have hrs1eta : (input_adapter_op_b_memory_prev_value : Word (ZMod p))
          = #v[input_adapter_op_b_memory_prev_value[0], input_adapter_op_b_memory_prev_value[1],
              input_adapter_op_b_memory_prev_value[2], input_adapter_op_b_memory_prev_value[3]] := by
        apply Vector.ext; intro i hi; interval_cases i <;> rfl
      -- Derive `b_msb = if op_b[3] ≥ 2^15 then 1 else 0` from the `U16MSBOperation` gadget `Spec`.
      have h_msb_eq : env.get (i₀ + 4)
          = if input_adapter_op_b_memory_prev_value[3].val ≥ 32768 then 1 else 0 := by
        have hsp := (h_msb1 ⟨fun _ => h_rs1U 3, bool_of_mul_pred h_sra_b⟩).2 hsra
        exact hsp
      clear h_msb1 h_sra_b
      have h_bvmsb : (Word.toBitVec64 input_adapter_op_b_memory_prev_value).msb
          = decide (input_adapter_op_b_memory_prev_value[3].val ≥ 32768) :=
        ShiftRightMath.toBitVec64_msb_eq_b3_ge h_rs1U
      by_cases hb3 : input_adapter_op_b_memory_prev_value[3].val ≥ 32768
      · -- b_msb = 1 (negative): sign-extended arithmetic shift.
        have hbmsb1 : env.get (i₀ + 4) = 1 := by rw [h_msb_eq, ite_eq_left hb3]
        have hmsbtrue : (Word.toBitVec64 input_adapter_op_b_memory_prev_value).msb = true := by
          rw [h_bvmsb]; simp [hb3]
        have eq_smv1 : smv = v0123 := by rw [eq_smv, hbmsb1, one_mul]
        refine sra_div_to_bitvec_true _ _ _ h_rs2U hmsbtrue ?_
        rw [hcolsa, hrs1eta, h_c0mod]
        rcases b_cb5 with hcb5 | hcb5 <;> rcases b_cb4 with hcb4 | hcb4
        · -- byte_shift = 0: su0 = 1, sign-extended.
          have su1z : su1 = 0 := by
            have hh := h_s1w; rw [hcb4, hcb5] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su2z : su2 = 0 := by
            have hh := h_s2w; rw [hcb4, hcb5] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su3z : su3 = 0 := by
            have hh := h_s3w; rw [hcb4, hcb5] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su0o : su0 = 1 := by
            have hh := honehot1; rw [su1z, su2z, su3z] at hh; simpa using hh
          have a0e : env.get i₀ = lr0 := by
            have hh := h_o0; rw [h_srl0, hsra, su0o] at hh; linear_combination hh
          have a1e : env.get (i₀ + 1) = lr1 := by
            have hh := h_o1; rw [h_srl0, hsra, su0o] at hh; linear_combination hh
          have a2e : env.get (i₀ + 2) = lr2 := by
            have hh := h_o2; rw [h_srl0, hsra, su0o] at hh; linear_combination hh
          have a3e : env.get (i₀ + 3) = lr3 + (((65536 : ℕ) : ZMod p) - v0123) := by
            have hh := h_o3; rw [h_srl0, hsra, su0o, hbmsb1, eq_smv1] at hh
            push_cast; linear_combination hh
          rw [a0e, a1e, a2e, a3e, eq_lr0, eq_lr1, eq_lr2, eq_lr3]
          exact ShiftRightMath.sra_dispatch_0_msb1 b_cb0 b_cb1 b_cb2 b_cb3 hcb4 hcb5 eq_v01 eq_v012 eq_v0123
            lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
        · -- byte_shift = 1: su1 = 1, sign-extended.
          have su0z : su0 = 0 := by
            have hh := h_s0w; rw [hcb4, hcb5] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su2z : su2 = 0 := by
            have hh := h_s2w; rw [hcb4, hcb5] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su3z : su3 = 0 := by
            have hh := h_s3w; rw [hcb4, hcb5] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su1o : su1 = 1 := by
            have hh := honehot1; rw [su0z, su2z, su3z] at hh; simpa using hh
          have a0e : env.get i₀ = lr1 := by
            have hh := h_o4; rw [h_srl0, hsra, su1o] at hh; linear_combination hh
          have a1e : env.get (i₀ + 1) = lr2 := by
            have hh := h_o5; rw [h_srl0, hsra, su1o] at hh; linear_combination hh
          have a2e : env.get (i₀ + 2) = lr3 + (((65536 : ℕ) : ZMod p) - v0123) := by
            have hh := h_o6; rw [h_srl0, hsra, su1o, hbmsb1, eq_smv1] at hh
            push_cast; linear_combination hh
          have a3e : env.get (i₀ + 3) = ((65535 : ℕ) : ZMod p) := by
            have hh := h_o7; rw [h_srl0, hsra, su1o, hbmsb1] at hh
            push_cast; linear_combination hh
          rw [a0e, a1e, a2e, a3e, eq_lr1, eq_lr2, eq_lr3]
          exact ShiftRightMath.sra_dispatch_1_msb1 b_cb0 b_cb1 b_cb2 b_cb3 hcb4 hcb5 eq_v01 eq_v012 eq_v0123
            lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
        · -- byte_shift = 2: su2 = 1, sign-extended.
          have su0z : su0 = 0 := by
            have hh := h_s0w; rw [hcb4, hcb5, h_srl0, hsra] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su1z : su1 = 0 := by
            have hh := h_s1w; rw [hcb4, hcb5, h_srl0, hsra] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su3z : su3 = 0 := by
            have hh := h_s3w; rw [hcb4, hcb5, h_srl0, hsra] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su2o : su2 = 1 := by
            have hh := honehot1; rw [su0z, su1z, su3z] at hh; simpa using hh
          have a0e : env.get i₀ = lr2 := by
            have hh := h_o8; rw [h_srl0, hsra, su2o] at hh; linear_combination hh
          have a1e : env.get (i₀ + 1) = lr3 + (((65536 : ℕ) : ZMod p) - v0123) := by
            have hh := h_o9; rw [h_srl0, hsra, su2o, hbmsb1, eq_smv1] at hh
            push_cast; linear_combination hh
          have a2e : env.get (i₀ + 2) = ((65535 : ℕ) : ZMod p) := by
            have hh := h_o10; rw [h_srl0, hsra, su2o, hbmsb1] at hh
            push_cast; linear_combination hh
          have a3e : env.get (i₀ + 3) = ((65535 : ℕ) : ZMod p) := by
            have hh := h_o11; rw [h_srl0, hsra, su2o, hbmsb1] at hh
            push_cast; linear_combination hh
          rw [a0e, a1e, a2e, a3e, eq_lr2, eq_lr3]
          exact ShiftRightMath.sra_dispatch_2_msb1 b_cb0 b_cb1 b_cb2 b_cb3 hcb4 hcb5 eq_v01 eq_v012 eq_v0123
            lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
        · -- byte_shift = 3: su3 = 1, sign-extended.
          have su0z : su0 = 0 := by
            have hh := h_s0w; rw [hcb4, hcb5, h_srl0, hsra] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su1z : su1 = 0 := by
            have hh := h_s1w; rw [hcb4, hcb5, h_srl0, hsra] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su2z : su2 = 0 := by
            have hh := h_s2w; rw [hcb4, hcb5, h_srl0, hsra] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su3o : su3 = 1 := by
            have hh := honehot1; rw [su0z, su1z, su2z] at hh; simpa using hh
          have a0e : env.get i₀ = lr3 + (((65536 : ℕ) : ZMod p) - v0123) := by
            have hh := h_o12; rw [h_srl0, hsra, su3o, hbmsb1, eq_smv1] at hh
            push_cast; linear_combination hh
          have a1e : env.get (i₀ + 1) = ((65535 : ℕ) : ZMod p) := by
            have hh := h_o13; rw [h_srl0, hsra, su3o, hbmsb1] at hh
            push_cast; linear_combination hh
          have a2e : env.get (i₀ + 2) = ((65535 : ℕ) : ZMod p) := by
            have hh := h_o14; rw [h_srl0, hsra, su3o, hbmsb1] at hh
            push_cast; linear_combination hh
          have a3e : env.get (i₀ + 3) = ((65535 : ℕ) : ZMod p) := by
            have hh := h_o15; rw [h_srl0, hsra, su3o, hbmsb1] at hh
            push_cast; linear_combination hh
          rw [a0e, a1e, a2e, a3e, eq_lr3]
          exact ShiftRightMath.sra_dispatch_3_msb1 b_cb0 b_cb1 b_cb2 b_cb3 hcb4 hcb5 eq_v01 eq_v012 eq_v0123
            lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
      · -- b_msb = 0 (non-negative): arithmetic shift = logical shift (the SRL dispatch verbatim).
        have h_bmsb0 : env.get (i₀ + 4) = 0 := by rw [h_msb_eq, ite_eq_right hb3]
        have hsmv0 : smv = 0 := by rw [eq_smv, h_bmsb0, zero_mul]
        have hmsbfalse : (Word.toBitVec64 input_adapter_op_b_memory_prev_value).msb = false := by
          rw [h_bvmsb]; simp [hb3]
        refine sra_div_to_bitvec_false _ _ _ h_rs2U hmsbfalse ?_
        rw [hcolsa, hrs1eta, h_c0mod]
        rcases b_cb5 with hcb5 | hcb5 <;> rcases b_cb4 with hcb4 | hcb4
        · -- byte_shift = 0 (cb4 = cb5 = 0): su0 = 1, the result is the within-byte limb_result word.
          have su1z : su1 = 0 := by have hh := h_s1w; rw [hcb4, hcb5] at hh; simpa using hh
          have su2z : su2 = 0 := by
            have hh := h_s2w; rw [hcb4, hcb5] at hh; simp at hh; exact hh.resolve_right hne2
          have su3z : su3 = 0 := by
            have hh := h_s3w; rw [hcb4, hcb5] at hh; simp at hh; exact hh.resolve_right hne3
          have su0o : su0 = 1 := by
            have hh := honehot1; rw [su1z, su2z, su3z] at hh; simpa using hh
          have a0lr : env.get i₀ = lr0 := by
            have hh := h_o0; rw [h_srl0, hsra, su0o] at hh; linear_combination hh
          have a1lr : env.get (i₀ + 1) = lr1 := by
            have hh := h_o1; rw [h_srl0, hsra, su0o] at hh; linear_combination hh
          have a2lr : env.get (i₀ + 2) = lr2 := by
            have hh := h_o2; rw [h_srl0, hsra, su0o] at hh; linear_combination hh
          have a3lr : env.get (i₀ + 3) = lr3 := by
            have hh := h_o3; rw [h_srl0, hsra, su0o, h_bmsb0, hsmv0] at hh
            linear_combination hh
          rw [a0lr, a1lr, a2lr, a3lr, eq_lr0, eq_lr1, eq_lr2, eq_lr3]
          exact ShiftRightMath.srl_dispatch_0 b_cb0 b_cb1 b_cb2 b_cb3 hcb4 hcb5 eq_v01 eq_v012 eq_v0123
            lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
        · -- byte_shift = 1 (cb4 = 1, cb5 = 0): su1 = 1, result shifted down one limb.
          have su0z : su0 = 0 := by
            have hh := h_s0w; rw [hcb4, hcb5] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su2z : su2 = 0 := by
            have hh := h_s2w; rw [hcb4, hcb5] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su3z : su3 = 0 := by
            have hh := h_s3w; rw [hcb4, hcb5] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su1o : su1 = 1 := by
            have hh := honehot1; rw [su0z, su2z, su3z] at hh; simpa using hh
          have a0lr : env.get i₀ = lr1 := by
            have hh := h_o4; rw [h_srl0, hsra, su1o] at hh; linear_combination hh
          have a1lr : env.get (i₀ + 1) = lr2 := by
            have hh := h_o5; rw [h_srl0, hsra, su1o] at hh; linear_combination hh
          have a2lr : env.get (i₀ + 2) = lr3 := by
            have hh := h_o6; rw [h_srl0, hsra, su1o, h_bmsb0, hsmv0] at hh; linear_combination hh
          have a3z : env.get (i₀ + 3) = 0 := by
            have hh := h_o7; rw [h_srl0, hsra, su1o, h_bmsb0] at hh; linear_combination hh
          rw [a0lr, a1lr, a2lr, a3z, eq_lr1, eq_lr2, eq_lr3]
          exact ShiftRightMath.srl_dispatch_1 b_cb0 b_cb1 b_cb2 b_cb3 hcb4 hcb5 eq_v01 eq_v012 eq_v0123
            lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
        · -- byte_shift = 2 (cb4 = 0, cb5 = 1): su2 = 1, result shifted down two limbs.
          have su0z : su0 = 0 := by
            have hh := h_s0w; rw [hcb4, hcb5, h_srl0, hsra] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su1z : su1 = 0 := by
            have hh := h_s1w; rw [hcb4, hcb5, h_srl0, hsra] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su3z : su3 = 0 := by
            have hh := h_s3w; rw [hcb4, hcb5, h_srl0, hsra] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su2o : su2 = 1 := by
            have hh := honehot1; rw [su0z, su1z, su3z] at hh; simpa using hh
          have a0lr : env.get i₀ = lr2 := by
            have hh := h_o8; rw [h_srl0, hsra, su2o] at hh; linear_combination hh
          have a1lr : env.get (i₀ + 1) = lr3 := by
            have hh := h_o9; rw [h_srl0, hsra, su2o, h_bmsb0, hsmv0] at hh; linear_combination hh
          have a2z : env.get (i₀ + 2) = 0 := by
            have hh := h_o10; rw [h_srl0, hsra, su2o, h_bmsb0] at hh; linear_combination hh
          have a3z : env.get (i₀ + 3) = 0 := by
            have hh := h_o11; rw [h_srl0, hsra, su2o, h_bmsb0] at hh; linear_combination hh
          rw [a0lr, a1lr, a2z, a3z, eq_lr2, eq_lr3]
          exact ShiftRightMath.srl_dispatch_2 b_cb0 b_cb1 b_cb2 b_cb3 hcb4 hcb5 eq_v01 eq_v012 eq_v0123
            lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
        · -- byte_shift = 3 (cb4 = 1, cb5 = 1): su3 = 1, result shifted down three limbs.
          have su0z : su0 = 0 := by
            have hh := h_s0w; rw [hcb4, hcb5, h_srl0, hsra] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su1z : su1 = 0 := by
            have hh := h_s1w; rw [hcb4, hcb5, h_srl0, hsra] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su2z : su2 = 0 := by
            have hh := h_s2w; rw [hcb4, hcb5, h_srl0, hsra] at hh; simp at hh
            first | exact hh | exact hh.resolve_right (by norm_num [hne2, hne3])
          have su3o : su3 = 1 := by
            have hh := honehot1; rw [su0z, su1z, su2z] at hh; simpa using hh
          have a0lr : env.get i₀ = lr3 := by
            have hh := h_o12; rw [h_srl0, hsra, su3o, h_bmsb0, hsmv0] at hh; linear_combination hh
          have a1z : env.get (i₀ + 1) = 0 := by
            have hh := h_o13; rw [h_srl0, hsra, su3o, h_bmsb0] at hh; linear_combination hh
          have a2z : env.get (i₀ + 2) = 0 := by
            have hh := h_o14; rw [h_srl0, hsra, su3o, h_bmsb0] at hh; linear_combination hh
          have a3z : env.get (i₀ + 3) = 0 := by
            have hh := h_o15; rw [h_srl0, hsra, su3o, h_bmsb0] at hh; linear_combination hh
          rw [a0lr, a1z, a2z, a3z, eq_lr3]
          exact ShiftRightMath.srl_dispatch_3 b_cb0 b_cb1 b_cb2 b_cb3 hcb4 hcb5 eq_v01 eq_v012 eq_v0123
            lt_ll0 lt_lh0 lt_ll1 lt_lh1 lt_ll2 lt_lh2 lt_ll3 lt_lh3 h_b0_dec h_b1_dec h_b2_dec h_b3_dec
  -- CPUState has no required channel; ALUTypeReader assumes `is_real` binary from the in-circuit gate.
  case aluA => exact Or.inr ⟨bool_of_mul_pred h_sum_b, bool_of_mul_pred h_sum_b,
    h_clk⟩
  -- The MSB gadgets expose empty requirement lists canonically; their local semantic
  -- assumptions no longer leak into the parent chip's channel-requirement tail.
end SP1Clean.ShiftRightChip.SoundSra
