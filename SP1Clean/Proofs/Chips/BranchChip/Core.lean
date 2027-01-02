module

public import SP1Clean.Proofs.Chips.BranchChip.Contracts
import SP1Clean.Proofs.Chips.BranchChip.Populate
meta import SP1Clean.Proofs.CircuitProofStart
public import SP1Clean.Native.Operations.AddOperation.Carries
import SP1Clean.Proofs.Chips.BranchChip.Decision

/-! # Exact Branch circuit proof

Soundness and honest-witness completeness for the native Branch circuit whose local columns,
constraints, and interactions match pinned SP1 v6.10.0.
-/

public section

open Clean

namespace SP1Clean.BranchChip

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

theorem soundness :
    GeneralFormalCircuit.Soundness (ZMod p) main Assumptions Spec := by
  circuit_proof_start_early_struct
  simp only [branchDecision, circuit_norm, h_input] at h_holds ⊢
  let input_is_real := input_isBeq + input_isBne + input_isBlt + input_isBge + input_isBltu + input_isBgeu
  obtain ⟨h_imm, h_rs1U, h_rs2U, h_pcU⟩ := h_assumptions
  obtain ⟨h_lt, h_beq, h_bne, h_blt, h_bge, h_bltu, h_bgeu,
    h_sumbin, h_isbr_bin, h_isbr,
    h_taken0, h_taken1, h_taken2, h_taken3,
    h_fall0, h_fall1, h_fall2, h_fall3,
    h_cpustate, h_itype, h_byte1, h_byte2, h_byte3⟩ := h_holds
  have _h_ckh := h_input.1.1
  have _h_ck1 := h_input.1.2.1
  have _h_ck0 := h_input.1.2.2.1
  have hpc := h_input.1.2.2.2
  have _h_a := h_input.2.1.1
  have h_amem_pv := h_input.2.1.2.1.1
  have _h_a0 := h_input.2.1.2.2.1
  have _h_b := h_input.2.1.2.2.2.1
  have h_bmem_pv := h_input.2.1.2.2.2.2.1.1
  have hcimm := h_input.2.1.2.2.2.2.2
  have h_realsum : input_is_real =
      input_isBeq + input_isBne + input_isBlt + input_isBge + input_isBltu + input_isBgeu := rfl
  have h_bin : input_is_real = 0 ∨ input_is_real = 1 := by
    exact SP1Clean.bool_of_mul_pred h_sumbin
  have hbeq := SP1Clean.bool_of_mul_pred h_beq
  have hbne := SP1Clean.bool_of_mul_pred h_bne
  have hblt := SP1Clean.bool_of_mul_pred h_blt
  have hbge := SP1Clean.bool_of_mul_pred h_bge
  have hbltu := SP1Clean.bool_of_mul_pred h_bltu
  have hbgeu := SP1Clean.bool_of_mul_pred h_bgeu
  have hisbr := SP1Clean.bool_of_mul_pred h_isbr_bin
  have h_clk :=
    Readers.ClkDiscipline.of_cpuState_spec (h_cpustate h_bin)
  let rs1 : Word (ZMod p) :=
    #v[input_adapter_op_a_memory_prev_value[0],
      input_adapter_op_a_memory_prev_value[1],
      input_adapter_op_a_memory_prev_value[2],
      input_adapter_op_a_memory_prev_value[3]]
  let rs2 : Word (ZMod p) :=
    #v[input_adapter_op_b_memory_prev_value[0],
      input_adapter_op_b_memory_prev_value[1],
      input_adapter_op_b_memory_prev_value[2],
      input_adapter_op_b_memory_prev_value[3]]
  let pc : Word (ZMod p) :=
    #v[input_state_pc[0],
      input_state_pc[1],
      input_state_pc[2], 0]
  let imm : Word (ZMod p) := input_adapter_op_c_imm
  let next : Word (ZMod p) :=
    #v[env.get (i₀ + 11), env.get (i₀ + 12), env.get (i₀ + 13), 0]
  have hrs1U : Word.isU64 rs1 := h_rs1U
  have hrs2U : Word.isU64 rs2 := h_rs2U
  have hpcU : Word.isU64 pc := h_pcU
  have himmU : Word.isU64 imm := h_imm
  have h4U :
      Word.isU64 (#v[(4 : ZMod p), 0, 0, 0] : Word (ZMod p)) :=
    Word.isU64_four
  have h_sig_bin :=
    (signed_selector_valid hbeq hbne hblt hbge hbltu hbgeu h_bin).1
  have nextBounded (hr1 : input_is_real = 1) :
      Word.isU64 next := by
    have h0 := h_byte1 hr1
    have h1 := h_byte2 hr1
    have h2 := h_byte3 hr1
    simp only [byteChannel] at h0 h1 h2
    have c14 : ((14 : ℕ) : ZMod p) = (14 : ZMod p) := Nat.cast_ofNat
    have c16 : ((16 : ℕ) : ZMod p) = (16 : ZMod p) := Nat.cast_ofNat
    rw [← c14] at h0
    rw [← c16] at h1 h2
    have r0 := (byteRowSpec_range (n := 14) _ (by decide)).mp h0
    have r1 := (byteRowSpec_u16 _).mp h1
    have r2 := (byteRowSpec_u16 _).mp h2
    apply Word.isU64_of_cases (val_lt_65536_of_mul_inv_four_lt r0) r1 r2
    change (0 : ZMod p).val < 2 ^ 16
    simp
  have takenSemantics (hr1 : input_is_real = 1)
      (hbr1 : env.get (i₀ + 10) = 1) :
      Word.toBitVec64 next =
        Word.toBitVec64 pc + Word.toBitVec64 imm := by
    rw [hbr1, one_mul] at h_taken0 h_taken1 h_taken2 h_taken3
    apply AddOperation.addSemantics_of_carries hpcU himmU (nextBounded hr1)
    intro i
    fin_cases i
    · exact IsBool.iff_mul_sub_one.mpr h_taken0
    · exact IsBool.iff_mul_sub_one.mpr h_taken1
    · exact IsBool.iff_mul_sub_one.mpr h_taken2
    · simpa only [AddOperation.carries, Fin.getElem_fin, pc, imm, next, Vector.getElem_mk, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero, zero_add, add_zero, sub_zero] using IsBool.iff_mul_sub_one.mpr h_taken3
  have fallSemantics (hr1 : input_is_real = 1)
      (hbr0 : env.get (i₀ + 10) = 0) :
      Word.toBitVec64 next =
        Word.toBitVec64 pc +
          Word.toBitVec64 (#v[(4 : ZMod p), 0, 0, 0] :
            Word (ZMod p)) := by
    have hgate :
        input_isBeq + input_isBne + input_isBlt +
            input_isBge + input_isBltu +
              input_isBgeu - env.get (i₀ + 10) = 1 := by
      rw [← h_realsum, hr1, hbr0]
      simp
    rw [hgate, one_mul] at h_fall0 h_fall1 h_fall2 h_fall3
    apply AddOperation.addSemantics_of_carries hpcU h4U (nextBounded hr1)
    intro i
    fin_cases i
    · simpa only [AddOperation.carries, Fin.getElem_fin, pc, next, Vector.getElem_mk, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero, zero_add, add_zero, sub_zero] using IsBool.iff_mul_sub_one.mpr h_fall0
    · simpa only [AddOperation.carries, Fin.getElem_fin, pc, next, Vector.getElem_mk, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero, zero_add, add_zero, sub_zero] using IsBool.iff_mul_sub_one.mpr h_fall1
    · simpa only [AddOperation.carries, Fin.getElem_fin, pc, next, Vector.getElem_mk, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero, zero_add, add_zero, sub_zero] using IsBool.iff_mul_sub_one.mpr h_fall2
    · simpa only [AddOperation.carries, Fin.getElem_fin, pc, next, Vector.getElem_mk, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero, zero_add, add_zero, sub_zero] using IsBool.iff_mul_sub_one.mpr h_fall3
  refine
    ⟨⟨?_, h_bin,
      ⟨hbeq, hbne, hblt, hbge, hbltu, hbgeu, hisbr⟩,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact h_itype ⟨h_bin, h_bin, h_clk⟩
  · intro real
    apply SP1Clean.BranchChip.flagsOneHot_of_sum_one
      hbeq hbne hblt hbge hbltu hbgeu
    exact h_realsum.symm.trans real
  · intro hr1 hbr1
    have hsem := takenSemantics hr1 hbr1
    simpa only [next, pc, imm, SP1Clean.BranchChip.nextPcWord,
      SP1Clean.BranchChip.pcWord, Vector.getElem_map,
      Vector.getElem_mapRange, circuit_norm] using hsem
  · intro hr1 hbr0
    have hsem := fallSemantics hr1 hbr0
    simpa only [next, pc, SP1Clean.BranchChip.nextPcWord,
      SP1Clean.BranchChip.pcWord, Vector.getElem_map,
      Vector.getElem_mapRange, circuit_norm] using hsem
  · intro hr1
    change input_is_real = 1 at hr1
    have h_lt_spec := LtOperationSigned.result_semantic
      (h_lt ⟨hrs1U, hrs2U, h_bin, h_sig_bin⟩) hr1
    obtain ⟨h_bit, h_eqf⟩ := h_lt_spec
    simp only [circuit_norm] at h_bit h_eqf
    have hone :
        input_isBeq + input_isBne + input_isBlt +
            input_isBge + input_isBltu +
              input_isBgeu = 1 := by
      rw [← h_realsum]
      exact hr1
    rw [hone, one_mul] at h_isbr
    simp only [SP1Clean.BranchChip.rs1Word,
      SP1Clean.BranchChip.rs2Word]
    exact SP1Clean.BranchChip.branch_conditions_of_decision_eq
      h_rs1U h_rs2U hbeq hbne hblt hbge hbltu hbgeu hisbr hone
      h_bit h_eqf
      (by
        simp only [SP1Clean.BranchChip.branchDecision]
        linear_combination h_isbr)
  · intro hr1
    change input_is_real = 1 at hr1
    have c14 : ((14 : ℕ) : ZMod p) = (14 : ZMod p) := Nat.cast_ofNat
    have hguar := h_byte1 hr1
    simp only [byteChannel] at hguar
    rw [← c14] at hguar
    have halign := val_mod_four_of_mul_inv_four_lt
      ((byteRowSpec_range (n := 14) _ (by decide)).mp hguar)
    simpa only [Vector.getElem_map, Vector.getElem_mapRange,
      circuit_norm] using halign
  · and_intros <;> first | exact h_bin | exact h_clk

/-- The selected target cells computed by this row's native witness generator. -/
@[expose] def GeneratedTarget (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) : Prop :=
  ∀ k : Fin 3, cols.next_pc[k] = populateBranching input * (branchTargetWord input)[k.val] +
    (input.is_real - populateBranching input) * (fallThroughWord input)[k.val]

/-- Either PC path can use the same four-limb addition argument. Only the enabled
path must agree with the three witnessed limbs and have zero high limb. -/
private theorem gatedPcCarries {pc delta : Word (ZMod p)}
    (hpc : pc.isU64) (hdelta : delta.isU64) (x y z gate : ZMod p)
    (selected : gate ≠ 0 →
      x = (AddOperation.populate pc delta)[0] ∧
      y = (AddOperation.populate pc delta)[1] ∧
      z = (AddOperation.populate pc delta)[2] ∧
      (AddOperation.populate pc delta)[3] = 0) :
    let c := AddOperation.carries pc delta #v[x, y, z, 0]
    gate * (c[0] * (c[0] - 1)) = 0 ∧ gate * (c[1] * (c[1] - 1)) = 0 ∧
    gate * (c[2] * (c[2] - 1)) = 0 ∧ gate * (c[3] * (c[3] - 1)) = 0 := by
  by_cases disabled : gate = 0
  · simp [disabled]
  have word : #v[x, y, z, 0] = AddOperation.populate pc delta := by
    obtain ⟨hx, hy, hz, high⟩ := selected disabled
    apply Vector.ext
    intro i hi
    interval_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact high.symm
  have sum := AddOperation.spec_populate hpc hdelta (1 : ZMod p) rfl
  have binary : ∀ i : Fin 4,
      IsBool (AddOperation.carries pc delta (AddOperation.populate pc delta))[i] :=
    AddOperation.carries_of_addSemantics hpc hdelta sum.1 sum.2
  rw [← word] at binary
  have check (i : Fin 4) :=
    (congrArg (gate * ·) (IsBool.iff_mul_sub_one.mp (binary i))).trans (mul_zero _)
  exact ⟨check 0, check 1, check 2, check 3⟩

theorem completeness :
    GeneralFormalCircuit.Completeness (ZMod p) main ProverAssumptions
      (fun input cols _ => GeneratedTarget input cols) := by
  circuit_proof_start_core
  obtain ⟨h_imm, h_rs1U, h_rs2U, h_pcU, h_bin, h_cpu, h_it,
    h_bt3, h_ft3, hf, h_ranges⟩ := h_assumptions
  have h_brbin := populateBranching_binary input h_rs1U h_rs2U hf h_bin
  have h_brpad := populateBranching_inactive input hf
  have fb0 := hf 0
  have fb1 := hf 1
  have fb2 := hf 2
  have fb3 := hf 3
  have fb4 := hf 4
  have fb5 := hf 5
  clear hf
  simp +instances only [circuit_norm] at h_input
  provable_struct_simp
  let input_is_real := input_isBeq + input_isBne + input_isBlt + input_isBge + input_isBltu + input_isBgeu
  let input_var_is_real := input_var_isBeq + input_var_isBne + input_var_isBlt + input_var_isBge + input_var_isBltu + input_var_isBgeu
  change input_is_real = 0 ∨ input_is_real = 1 at h_bin
  change input_isBeq = 0 ∨ input_isBeq = 1 at fb0
  change input_isBne = 0 ∨ input_isBne = 1 at fb1
  change input_isBlt = 0 ∨ input_isBlt = 1 at fb2
  change input_isBge = 0 ∨ input_isBge = 1 at fb3
  change input_isBltu = 0 ∨ input_isBltu = 1 at fb4
  change input_isBgeu = 0 ∨ input_isBgeu = 1 at fb5
  obtain ⟨he_lt, he_br, he_np, -, _⟩ := h_env
  simp +instances only [branchDecision, circuit_norm, h_input] at he_br he_lt he_np
  have h_real_eval : Expression.eval env.toEnvironment input_var_is_real = input_is_real := by
    simp only [input_var_is_real, circuit_norm, h_input]
    rfl
  have h_clk := Readers.ClkDiscipline.of_cpuState_spec h_cpu
  have evalPrev {v : Word (Expression (ZMod p))} {w : Word (ZMod p)}
      (evaluated : Eval.eval env.toEnvironment v = w) :
      #v[Expression.eval env.toEnvironment v[0], Expression.eval env.toEnvironment v[1],
         Expression.eval env.toEnvironment v[2], Expression.eval env.toEnvironment v[3]] =
        #v[w[0], w[1], w[2], w[3]] := by
    rw [← evaluated]
    simp only [ProvableType.Clean.getElem_eval_fields]
  obtain ⟨h_sig_bin, hbg_gate⟩ :=
    signed_selector_valid fb0 fb1 fb2 fb3 fb4 fb5 h_bin
  have evalA := evalPrev h_input.2.1.2.1.1
  have evalB := evalPrev h_input.2.1.2.2.2.2.1.1
  -- The same comparison columns certify the child assertion and determine the branch bit.
  rw [LtOperationSigned.populateFE_eval env
    #v[input_var_adapter_op_a_memory_prev_value[0], input_var_adapter_op_a_memory_prev_value[1],
       input_var_adapter_op_a_memory_prev_value[2], input_var_adapter_op_a_memory_prev_value[3]]
    #v[input_var_adapter_op_b_memory_prev_value[0], input_var_adapter_op_b_memory_prev_value[1],
       input_var_adapter_op_b_memory_prev_value[2], input_var_adapter_op_b_memory_prev_value[3]]
    _ _ _ _ evalA evalB h_rs1U h_rs2U] at he_lt
  simp only [circuit_norm, h_input] at he_lt
  have h_lt_spec := LtOperationSigned.spec_populate h_rs1U h_rs2U h_sig_bin h_bin hbg_gate
  have he_dec := he_br
  have hdecision := congrArg (fun c : Circuits.Types.LtOperationSigned (ZMod p) =>
    branchDecision input_isBeq input_isBne input_isBlt input_isBge input_isBltu input_isBgeu
      c.result.u16_compare_operation.bit
      (c.result.u16_flags[0] + c.result.u16_flags[1] + c.result.u16_flags[2] + c.result.u16_flags[3])) he_lt
  simp only [branchDecision, circuit_norm] at hdecision
  replace he_br := he_br.trans hdecision
  have brb : env.get (i₀ + 10) = 0 ∨ env.get (i₀ + 10) = 1 := he_br ▸ h_brbin
  -- Evaluate the witness program once at an arbitrary output limb.
  have hnp (k : ℕ) (hk : k < 3) :
      env.get (i₀ + 11 + k) =
        env.get (i₀ + 10) * (AddOperation.populate
          #v[input_state_pc[0], input_state_pc[1], input_state_pc[2], 0] input_adapter_op_c_imm)[k] +
        (input_is_real - env.get (i₀ + 10)) * (AddOperation.populate
          #v[input_state_pc[0], input_state_pc[1], input_state_pc[2], 0] #v[4, 0, 0, 0])[k] := by
    have hcell := nextPcIR_eval env
      #v[input_var_state_pc[0], input_var_state_pc[1], input_var_state_pc[2]]
      input_var_adapter_op_c_imm (var { index := i₀ + 10 }) input_var_is_real
      #v[input_state_pc[0], input_state_pc[1], input_state_pc[2]] input_adapter_op_c_imm
      (by simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
            List.getElem_cons_succ, ProvableType.Clean.getElem_eval_fields, h_input])
      (by
        rw [← h_input.2.1.2.2.2.2.2]
        apply Vector.ext
        intro i hi
        simp only [ProvableType.Clean.getElem_eval_fields]
        interval_cases i <;> rfl)
      h_pcU h_imm k hk
    simp only [circuit_norm, h_real_eval] at hcell
    exact (he_np ⟨k, hk⟩).trans hcell
  simp only [branchTargetWord, fallThroughWord] at h_bt3 h_ft3
  have taken := gatedPcCarries h_pcU h_imm
    (env.get (i₀ + 11)) (env.get (i₀ + 12)) (env.get (i₀ + 13)) (env.get (i₀ + 10)) (by
      intro active
      have hb := brb.resolve_left active
      have hr := h_bin.resolve_left fun off => active (he_br.trans (h_brpad off))
      have selected := hnp
      simp only [hb, hr, sub_self, one_mul, zero_mul, add_zero] at selected
      exact ⟨selected 0 (by decide), selected 1 (by decide), selected 2 (by decide),
        h_bt3 hr (he_br.symm.trans hb)⟩)
  have fall := gatedPcCarries h_pcU Word.isU64_four
    (env.get (i₀ + 11)) (env.get (i₀ + 12)) (env.get (i₀ + 13)) (input_is_real - env.get (i₀ + 10)) (by
      intro active
      have hr := h_bin.resolve_left fun off =>
        active (by rw [off, he_br.trans (h_brpad off), sub_self])
      have hb := brb.resolve_right fun on => active (by rw [hr, on, sub_self])
      have selected := hnp
      simp only [hb, hr, sub_zero, zero_mul, one_mul, zero_add] at selected
      exact ⟨selected 0 (by decide), selected 1 (by decide), selected 2 (by decide),
        h_ft3 hr (he_br.symm.trans hb)⟩)
  simp only [AddOperation.carries, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_succ, List.getElem_cons_zero, zero_add, add_zero, sub_zero] at taken fall
  have hnp0 := hnp 0 (by decide)
  have hnp1 := hnp 1 (by decide)
  have hnp2 := hnp 2 (by decide)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hnp0 hnp1 hnp2
  simp only [SP1Clean.BranchChip.committedNextPc,
    SP1Clean.BranchChip.branchTargetWord,
    SP1Clean.BranchChip.fallThroughWord, populateBranching, populateComparison,
    branchDecision, rs1WordInput, rs2WordInput, Inputs.is_real,
    Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ] at h_ranges
  have ep (i : ℕ) (hi : i < 3) :
      Expression.eval env.toEnvironment input_var_state_pc[i] = input_state_pc[i] := by
    rw [← h_input.1.2.2.2]
    simp only [ProvableType.Clean.getElem_eval_fields]
  have ec (i : ℕ) (hi : i < 4) :
      Expression.eval env.toEnvironment input_var_adapter_op_c_imm[i] = input_adapter_op_c_imm[i] := by
    rw [← h_input.2.1.2.2.2.2.2]
    simp only [ProvableType.Clean.getElem_eval_fields]
  simp +instances only [main, branchDecision, circuit_norm, h_input, ep, ec]
  refine ⟨?_, ?_⟩
  swap
  · unfold GeneratedTarget
    intro k
    rw [he_br] at hnp
    simpa only [branchTargetWord, fallThroughWord, populateBranching, populateComparison,
      branchDecision, rs1WordInput, rs2WordInput, Inputs.is_real, Fin.getElem_fin,
      Vector.getElem_mapRange, input_is_real, show (11 : ℕ) = 10 + 1 from rfl, Nat.add_assoc]
      using hnp k.val k.isLt
  refine
    ⟨⟨⟨h_rs1U, h_rs2U, h_bin, h_sig_bin⟩,
        by
          simp only [circuit_norm, he_lt]
          exact h_lt_spec⟩,
      IsBool.iff_mul_sub_one.mp fb0, IsBool.iff_mul_sub_one.mp fb1,
      IsBool.iff_mul_sub_one.mp fb2, IsBool.iff_mul_sub_one.mp fb3,
      IsBool.iff_mul_sub_one.mp fb4, IsBool.iff_mul_sub_one.mp fb5,
      IsBool.iff_mul_sub_one.mp h_bin, IsBool.iff_mul_sub_one.mp brb, ?_,
      taken.1, taken.2.1, taken.2.2.1, taken.2.2.2,
      fall.1, fall.2.1, fall.2.2.1, fall.2.2.2,
      ⟨h_bin, by simpa only [Readers.CPUState.Spec] using h_cpu⟩,
      ⟨⟨h_bin, h_bin, h_clk⟩,
        by simpa only [Readers.ITypeReaderImmutable.Spec] using h_it⟩,
      ?_, ?_, ?_⟩
  · rw [he_dec]
    simp
  · intro hneg
    have hr1 : input_is_real = 1 := hneg
    have hranges := h_ranges hr1
    rw [← he_br] at hranges
    have c14 : ((14 : ℕ) : ZMod p) = (14 : ZMod p) := Nat.cast_ofNat
    simp only [byteChannel, hnp0]
    rw [← c14]
    exact (byteRowSpec_range (n := 14) _ (by decide)).mpr hranges.1
  · intro hneg
    have hr1 : input_is_real = 1 := hneg
    have hranges := h_ranges hr1
    rw [← he_br] at hranges
    have c16 : ((16 : ℕ) : ZMod p) = (16 : ZMod p) := Nat.cast_ofNat
    simp only [byteChannel, hnp1]
    rw [← c16]
    exact (byteRowSpec_u16 _).mpr hranges.2.1
  · intro hneg
    have hr1 : input_is_real = 1 := hneg
    have hranges := h_ranges hr1
    rw [← he_br] at hranges
    have c16 : ((16 : ℕ) : ZMod p) = (16 : ZMod p) := Nat.cast_ofNat
    simp only [byteChannel, hnp2]
    rw [← c16]
    exact (byteRowSpec_u16 _).mpr hranges.2.2

end SP1Clean.BranchChip
