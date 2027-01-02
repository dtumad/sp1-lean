module

public import SP1Clean.Native.Witgen.StateDemand
public import Clean.Air.FlatComponent
import ToClean.Circuit.SubcircuitProjection
public import SP1Clean.Proofs.Chips.ShiftRightChip.Defs
public import SP1Clean.Proofs.Chips.ShiftRightChip.Populate.Congr
import SP1Clean.Proofs.Chips.ShiftRightChip.Soundness.Srl
import SP1Clean.Proofs.Chips.ShiftRightChip.Soundness.Sra
import SP1Clean.Proofs.Chips.ShiftRightChip.Soundness.Srlw
import SP1Clean.Proofs.Chips.ShiftRightChip.Soundness.Sraw
import SP1Clean.Math.EvalVec
public import Clean.Air.Circuit
import SP1Clean.Native.Readers.RegisterWrite
public import SP1Clean.Semantics.Specs.Chips.ShiftRight
import ToClean.Gadgets.Equality

/-! # `SP1Clean.ShiftRightChip` — contract: soundness / completeness / `circuit`

Split from the monolithic chip file: `main` + the `ElaboratedCircuit` instance + the soundness
`Assumptions` live in the sibling `Defs` module (`Assumptions` there, not here, so the per-op
`Soundness/<Op>.lean` split files can import it without a cycle through `Formal`). This module holds the
`ProverAssumptions`, the soundness/completeness proofs, and the bundled `circuit`.

**Soundness** is assembled here from the four per-conjunct `Soundness/{Srl,Sra,Srlw,Sraw}.lean` files —
each its own `GeneralFormalCircuit.Soundness` over a single-conjunct `Spec`, split out so the heavy
per-variant proofs compile in parallel — plus the shared `Operations.Requirements` tail (the same in every
variant, reused here from `SoundSrl`). `circuit_proof_start_core` only introduces the binders (no `simp`),
so the sub-theorems' raw `h_holds`/`h_input`/`h_assumptions` binders match directly.

**Completeness** uses the input-determined witness IR and its value-level evaluation laws.
The witness bounds discharge channel requirements. Both the legacy witness comparison and
the built-in Rust export tests compare generated rows against SP1. -/

public section

open Clean

namespace SP1Clean.ShiftRightChip

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]
attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- **Soundness.** The flag-gated RV64 `srl`/`sra`/`srlw`/`sraw` identities on the result column `cols.a`.
**Pieced together** from the four per-conjunct `Soundness/{Srl,Sra,Srlw,Sraw}.lean` files — each its own
`GeneralFormalCircuit.Soundness` over a single-conjunct `Spec`, split out so the heavy per-variant proofs
compile in parallel — plus the shared `Operations.Requirements` tail (the same in every variant, reused
here from `SoundSrl`). `circuit_proof_start_core` only introduces the binders (no `simp`), so the
sub-theorems' raw `h_holds`/`h_input`/`h_assumptions` binders match directly.

The former 4M ceiling was ~100× over: the four per-conjunct proofs carry the cost in their own modules,
so this assembly clears ≤40000 against the plain default. -/
theorem soundness : GeneralFormalCircuit.Soundness (ZMod p) main Assumptions Spec := by
  circuit_proof_start_core
  refine ⟨fun hr => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (SoundSrl.soundness  i₀ env input_var input h_input h_assumptions h_holds).1 hr
  · exact (SoundSra.soundness  i₀ env input_var input h_input h_assumptions h_holds).1 hr
  · exact (SoundSrlw.soundness i₀ env input_var input h_input h_assumptions h_holds).1 hr
  · exact (SoundSraw.soundness i₀ env input_var input h_input h_assumptions h_holds).1 hr
  · exact (SoundSrl.soundness  i₀ env input_var input h_input h_assumptions h_holds).2

omit [Fact (2 ^ 17 < p)] in
private theorem binary_pair {a b : ZMod p} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (exclusive : a = 1 → b = 0) : a + b = 0 ∨ a + b = 1 := by
  rcases ha with ha | ha
  · rwa [ha, zero_add]
  · exact .inr (by rw [exclusive ha, add_zero, ha])

/-- Completeness: input-determined witnesses satisfy every constraint under `ProverAssumptions`. -/
theorem completeness :
    GeneralFormalCircuit.Completeness (ZMod p) main ProverAssumptions (fun _ _ _ => True) := by
  circuit_proof_start_core
  simp +instances only [circuit_norm] at h_input
  provable_struct_simp
  obtain ⟨hbU, hcU, ha_prev, hbin, hf0, hf1, hf2, hf3, hop_a_0, himmc, himmbin, hpins, h_cpu,
    hrac_a, hrac_b, hrac_c, hdec, hprev_ab, hprev_c⟩ := h_assumptions
  simp only [circuit_norm, Inputs.is_real] at hbU hcU ha_prev hbin hf0 hf1 hf2 hf3 hop_a_0 himmc himmbin hpins h_cpu
  simp only [circuit_norm, Inputs.is_real] at hrac_a hrac_b hrac_c hdec hprev_ab hprev_c
  -- SC Phase 2pre: the GFC `ALUTypeReader` (composed via `let _ ←`, after the 11 `witnessVector`s)
  -- appends its honest-witness/completeness conjunct to `h_env` as the trailing `h_env_alu`.
  -- (SC Phase 2c) the composed `CPUState` GFC now pushes its `StateTruth` guarantee, so its
  -- completeness-provided facts are the (discarded) prepended component of `h_env`.
  obtain ⟨-, h_env_a, h_env_bmsb, h_env_srwmsb, h_env_cb, h_env_sram, h_env_v, h_env_lo, h_env_hi,
    h_env_lr, h_env_s, h_env_fl, -⟩ := h_env
  have h_clk := Readers.ClkDiscipline.of_cpuState_spec h_cpu
  -- project (not destructure — rcases on `h_input` disturbs the bound `h_env_*` hypotheses)
  have hbpv := h_input.2.1.2.2.2.2.1.1
  have hcpv := h_input.2.1.2.2.2.2.2.2.1.1
  have himm_eval := h_input.2.1.2.2.2.2.2.2.2
  have ec0 : Expression.eval env.toEnvironment input_var_adapter_op_c_memory_prev_value[0]
      = input_adapter_op_c_memory_prev_value[0] := by
    rw [ProvableType.Clean.getElem_eval_fields, hcpv]
  have heb : ∀ (k : ℕ) (hk : k < 4),
      Expression.eval env.toEnvironment (input_var_adapter_op_b_memory_prev_value[k]'hk)
        = input_adapter_op_b_memory_prev_value[k]'hk := by
    intro k hk
    rw [ProvableType.Clean.getElem_eval_fields, hbpv]
  simp only [circuit_norm] at h_env_a h_env_bmsb h_env_srwmsb h_env_cb h_env_sram h_env_v
  simp only [circuit_norm] at h_env_lo h_env_hi h_env_lr h_env_s h_env_fl
  set B := input_adapter_op_b_memory_prev_value with hB
  set c0 := input_adapter_op_c_memory_prev_value[0] with hc0
  let F := #v[input_isSrl, input_isSra, input_isSrlw, input_isSraw]
  change F[0] = 0 ∨ F[0] = 1 at hf0
  change F[1] = 0 ∨ F[1] = 1 at hf1
  change F[2] = 0 ∨ F[2] = 1 at hf2
  change F[3] = 0 ∨ F[3] = 1 at hf3
  have hsum : input_isSrl + input_isSra + input_isSrlw + input_isSraw =
      F[0] + F[1] + F[2] + F[3] := rfl
  let selectors := #v[input_var_isSrl, input_var_isSra, input_var_isSrlw, input_var_isSraw]
  have hselectors : Eval.eval env.toEnvironment selectors = F := by
    simp only [selectors, F, circuit_norm, h_input]
  have hsum01 : F[0] + F[1] + F[2] + F[3] = 0 ∨ F[0] + F[1] + F[2] + F[3] = 1 := hbin
  obtain ⟨ho0, ho1, ho2, ho3⟩ := one_hot_resolve F hf0 hf1 hf2 hf3 hsum01
  have he14 := binary_pair hf0 hf1 (fun h => (ho0 h).1)
  have he13 := binary_pair hf2 hf3 (fun h => (ho2 h).2.2)
  have honee : F[1] = 1 → F[3] = 0 := fun h => (ho1 h).2.2
  obtain ⟨hc0v, -, -, -⟩ := Word.lt_cases_of_isU64 hcU
  -- The witness stream is the exportable IR; the family eval lemmas rewrite each pinned
  -- obligation to the value-level witness functions.
  have hAIRa := populateAIR_eval selectors env input_var_adapter_op_b_memory_prev_value
    input_var_adapter_op_c_memory_prev_value[0] B
    c0 heb ec0 hbU hc0v
    (by simpa only [selectors, F, circuit_norm, h_input] using hf0)
    (by simpa only [selectors, F, circuit_norm, h_input] using hf1)
    (by simpa only [selectors, F, circuit_norm, h_input] using hf2)
    (by simpa only [selectors, F, circuit_norm, h_input] using hf3)
    (by simpa only [selectors, F, circuit_norm, h_input] using he14)
    (by simpa only [selectors, F, circuit_norm, h_input] using honee)
    (by simpa only [selectors, F, circuit_norm, h_input] using hsum01)
  have hIRbm := bMsbIR_eval selectors env input_var_adapter_op_b_memory_prev_value
    B heb hbU
  have hIRsw := srwMsbIR_eval selectors env input_var_adapter_op_b_memory_prev_value
    input_var_adapter_op_c_memory_prev_value[0] B
    c0 heb ec0 hbU hc0v
    (by simpa only [selectors, F, circuit_norm, h_input] using hf0)
    (by simpa only [selectors, F, circuit_norm, h_input] using hf1)
    (by simpa only [selectors, F, circuit_norm, h_input] using hf2)
    (by simpa only [selectors, F, circuit_norm, h_input] using hf3)
    (by simpa only [selectors, F, circuit_norm, h_input] using he14)
    (by simpa only [selectors, F, circuit_norm, h_input] using honee)
    (by simpa only [selectors, F, circuit_norm, h_input] using hsum01)
  have hIRcb := ShiftLeftChip.cBitsIR_eval env input_var_adapter_op_c_memory_prev_value[0]
    c0 ec0 hc0v
  have hIRsram := sraMsbV0123IR_eval selectors env input_var_adapter_op_b_memory_prev_value
    input_var_adapter_op_c_memory_prev_value[0] B
    c0 heb ec0 hbU hc0v
  have hIRv := vPowersInvIR_eval env input_var_adapter_op_c_memory_prev_value[0]
    c0 ec0 hc0v
  have hIRlo := lowerLimbIR_eval selectors env input_var_adapter_op_b_memory_prev_value
    input_var_adapter_op_c_memory_prev_value[0] B
    c0 heb ec0 hbU hc0v
    (by simpa only [selectors, F, circuit_norm, h_input] using he14)
  have hIRhi := higherLimbIR_eval selectors env input_var_adapter_op_b_memory_prev_value
    input_var_adapter_op_c_memory_prev_value[0] B
    c0 heb ec0 hbU hc0v
    (by simpa only [selectors, F, circuit_norm, h_input] using he14)
  have hIRlr := limbResultIR_eval selectors env input_var_adapter_op_b_memory_prev_value
    input_var_adapter_op_c_memory_prev_value[0] B
    c0 heb ec0 hbU hc0v
    (by simpa only [selectors, F, circuit_norm, h_input] using he14)
  have hIRs := shiftU16IR_eval selectors env input_var_adapter_op_c_memory_prev_value[0]
    c0 ec0 hc0v
  have hIRfl := wordImmIR_eval selectors env input_var_adapter_imm_c
  dsimp only [selectors] at hAIRa hIRbm hIRsw hIRsram hIRlo hIRhi hIRlr hIRs hIRfl hselectors
  simp only [hAIRa, hselectors] at h_env_a
  simp only [hIRbm, hselectors] at h_env_bmsb
  simp only [hIRsw, hselectors] at h_env_srwmsb
  simp only [hIRcb] at h_env_cb
  simp only [hIRsram, hselectors] at h_env_sram
  simp only [hIRv] at h_env_v
  simp only [hIRlo, hselectors] at h_env_lo
  simp only [hIRhi, hselectors] at h_env_hi
  simp only [hIRlr, hselectors] at h_env_lr
  simp only [hIRs, hselectors] at h_env_s
  simp only [hIRfl, circuit_norm, himm_eval, h_input] at h_env_fl
  -- Specialize the vector witness equalities at all physical limbs.
  simp [Fin.forall_fin_succ] at h_env_a h_env_cb h_env_v h_env_lo h_env_hi h_env_lr h_env_s
  simp at h_env_bmsb h_env_srwmsb h_env_sram
  have hfl4 : env.get (i₀ + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 4 + 4)
      = (F[2] + F[3]) * input_adapter_imm_c := by
    simpa only [circuit_norm, himm_eval, F] using h_env_fl
  have hz : ∀ w : ZMod p, input_adapter_op_a_0 * w = 0 := fun w => by rw [hop_a_0, zero_mul]
  simp +instances only [main, circuit_norm, h_input, Inputs.is_real]
  simp only [h_env_a, h_env_bmsb, h_env_srwmsb, h_env_cb, h_env_sram, h_env_v, h_env_lo, h_env_hi,
    hfl4]
  have hbUw : Word.isU64 B := hbU
  obtain ⟨hbU0, hbU1, hbU2, hbU3⟩ := Word.lt_cases_of_isU64 hbUw
  have hbmB := bMsb_bool B F hbUw hf1 hf3 (fun h => (ho1 h).2.2)
  obtain ⟨hcba0, hcba1, hcba2, hcba3, hcba4, hcba5⟩ := ShiftLeftChip.cBits_asserts c0
  simp only [← sub_eq_add_neg] at hcba0 hcba1 hcba2 hcba3 hcba4 hcba5
  obtain ⟨hsel0, hsb0, hsel1, hsb1, hsel2, hsb2, hsel3, hsb3, hone⟩ :=
    shiftU16_asserts c0 F he14 hsum01
  simp only [← sub_eq_add_neg] at hsb0 hsel1 hsb1 hsel2 hsb2 hsel3 hsb3 hone
  obtain ⟨hva0, hva1, hva2⟩ := vInv_asserts c0
  simp only [← sub_eq_add_neg] at hva0 hva1 hva2
  obtain ⟨hsp0, hsp1, hsp2, hsp3⟩ := split_asserts B c0 F
  simp only [← sub_eq_add_neg] at hsp0 hsp1 hsp2 hsp3
  obtain ⟨hlra0, hlra1, hlra2, hlra3⟩ := limbResult_asserts B c0 F
  simp only [← sub_eq_add_neg] at hlra0 hlra1 hlra2 hlra3
  obtain ⟨hmsb1, hmsb2, hmsb3⟩ := msb_asserts B c0 F hf0 hf1 hf2 hf3 hsum01
  simp only [← sub_eq_add_neg] at hmsb2 hmsb3
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15,
    hp16, hp17, hp18, hp19, hp20, hp21, hp22⟩ := place_asserts B c0 F hf0 hf1 hf2 hf3 hsum01
  simp only [← sub_eq_add_neg] at hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12 hp13 hp14 hp15
  simp only [← sub_eq_add_neg] at hp16 hp17 hp18 hp19 hp20 hp21 hp22
  refine ⟨⟨hbin, h_cpu⟩,
    ⟨⟨fun _ => hbU3, hf1⟩,
      hbmB, fun h1 => ?_⟩,
    ⟨⟨fun _ => hbU1, hf3⟩,
      hbmB, fun h3 => ?_⟩,
    ⟨⟨fun _ => populateA_val_lt B c0 F hbUw hf0 hf1 hf2 hf3 hsum01 1 (by norm_num), he13⟩,
      srwMsb_bool B c0 F hbUw hf0 hf1 hf2 hf3 hsum01, fun h13 => ?_⟩,
    ⟨⟨hbin, hbin, h_clk⟩, ⟨⟨hz _, hz _, hz _, hz _⟩, Or.inl hop_a_0, himmc, himmbin, hpins,
      hrac_a, hrac_b, hrac_c, hdec,
      fun hr => ⟨ha_prev hr, hbU, (hprev_ab hr).1, (hprev_ab hr).2⟩,
      fun hc => ⟨hcU, hprev_c hc⟩⟩⟩,
    -- RegisterWrite needs a binary selector sum and a 64-bit result. The prover assumptions give the
    -- latter through populateA_val_lt.
    ⟨⟨hsum01, fun _ => ?_, by simpa only [hsum] using h_clk.at_four⟩, trivial⟩,
    by rcases hbin with h | h <;> rw [h] <;> simp,
    mul_eq_zero.mpr (hf0.imp_right sub_eq_zero.mpr),
    mul_eq_zero.mpr (hf1.imp_right sub_eq_zero.mpr),
    mul_eq_zero.mpr (hf2.imp_right sub_eq_zero.mpr),
    mul_eq_zero.mpr (hf3.imp_right sub_eq_zero.mpr),
    ⟨trivial, by
      simp only [ShiftRightCore.circuit, ShiftRightChip.CoreSpec, circuit_norm,
        Vector.getElem_mapRange, h_env_a, h_env_cb, h_env_lo, h_env_hi, h_env_lr, h_env_s]
      exact ⟨by simp [F],
        hcba0, hcba1, hcba2, hcba3, hcba4, hcba5,
        by simp only [sub_zero]; exact_mod_cast hsel0,
        hsb0, hsel1, hsb1, hsel2, hsb2, hsel3, hsb3, hone,
        by exact_mod_cast hva0, by exact_mod_cast hva1, by exact_mod_cast hva2,
        hsp0, hsp1, hsp2, hsp3,
        hlra0, hlra1, hlra2, hlra3,
        hmsb1, hmsb2, hmsb3,
        hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15,
        hp16, hp17, hp18, hp19, hp20, hp21, hp22,
        hop_a_0⟩⟩,
    fun _ => by
      change ByteRowSpec _; convert ShiftLeftChip.byteRow_e32 c0 hc0v using 2; rw [sub_eq_add_neg],
    fun _ => by change ByteRowSpec _; convert byteRow_lower B c0 F 0 (by norm_num) using 2,
    fun _ => by
      change ByteRowSpec _; convert byteRow_higher B c0 F hbUw he14 0 (by norm_num) using 2
      rw [sub_eq_add_neg],
    fun _ => by change ByteRowSpec _; convert byteRow_lower B c0 F 1 (by norm_num) using 2,
    fun _ => by
      change ByteRowSpec _; convert byteRow_higher B c0 F hbUw he14 1 (by norm_num) using 2
      rw [sub_eq_add_neg],
    fun _ => by change ByteRowSpec _; convert byteRow_lower B c0 F 2 (by norm_num) using 2,
    fun _ => by
      change ByteRowSpec _; convert byteRow_higher B c0 F hbUw he14 2 (by norm_num) using 2
      rw [sub_eq_add_neg],
    fun _ => by change ByteRowSpec _; convert byteRow_lower B c0 F 3 (by norm_num) using 2,
    fun _ => by
      change ByteRowSpec _; convert byteRow_higher B c0 F hbUw he14 3 (by norm_num) using 2
      rw [sub_eq_add_neg]⟩
  · -- SRA: the sign witness is the high bit of `B[3]`
    rw [bMsb_eq_sra B F h1 (ho1 h1).2.2]
    exact (U16MSBOperation.spec_populate hbU3 1).2 rfl
  · -- SRAW: the sign witness is the high bit of `B[1]`
    rw [bMsb_eq_sraw B F h3 (ho3 h3).2.1]
    exact (U16MSBOperation.spec_populate hbU1 1).2 rfl
  · -- the word-variant sign witness is the high bit of the placed `a[1]`
    rw [show srwMsb B c0 F = U16MSBOperation.populate_msb (populateA B c0 F)[1] by
      change F[2] + F[3] = 1 at h13
      rw [srwMsb, ite_eq_left h13]]
    exact (U16MSBOperation.spec_populate
      (populateA_val_lt B c0 F hbUw hf0 hf1 hf2 hf3 hsum01 1 (by norm_num)) 1).2 rfl
  · -- `RegisterWrite` write value `a = populateA` is `U64` (each limb `< 2^16`, `populateA_val_lt`).
    refine Word.isU64_of_cases ?_ ?_ ?_ ?_ <;>
      simp only [Vector.getElem_mapRange, circuit_norm, h_env_a]
    · exact populateA_val_lt B c0 F hbUw hf0 hf1 hf2 hf3 hsum01 0 (by norm_num)
    · exact populateA_val_lt B c0 F hbUw hf0 hf1 hf2 hf3 hsum01 1 (by norm_num)
    · exact populateA_val_lt B c0 F hbUw hf0 hf1 hf2 hf3 hsum01 2 (by norm_num)
    · exact populateA_val_lt B c0 F hbUw hf0 hf1 hf2 hf3 hsum01 3 (by norm_num)

/-- ShiftRight's exposed channels: the State pair through the canonical `CPUState` child interface,
the Memory-channel closed form above, plus the Program-bus instruction fetch (descended from the
composed `ALUTypeReader`, gate `is_trusted = is_real`, opcode = the committed flag encoding). -/
@[expose] def stateExposure (input : Var Inputs (ZMod p)) (offset : ℕ) :
    List (ExposedChannel (ZMod p)) :=
  Readers.CPUState.exposedState (Readers.CPUState.sequential input.state input.is_real) ++
  expose memoryChannel (exposedMemoryInteractions input offset) ++
  expose programChannel (exposedProgramInteractions input)

private theorem main_stateInteractions_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).interactionsWith stateChannel.toRaw =
      (Readers.CPUState.stateInteractions
        (Readers.CPUState.sequential input.state input.is_real)).map ChannelInteraction.toRaw := by
  exact interactionsWith_main_state_eq input offset

/-- The ALU-type reader's five Memory interactions and `RegisterWrite`'s write push are the only
Memory interactions in `main`. Kept as its own opaque declaration to avoid a kernel proof-size cliff
when the three exposed-channel calculations are combined. -/
private theorem main_memoryInteractions_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).interactionsWith memoryChannel.toRaw =
      (exposedMemoryInteractions input offset).map ChannelInteraction.toRaw := by
  exact interactionsWith_main_memory_eq input offset

private theorem main_programInteractions_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).interactionsWith programChannel.toRaw =
      (exposedProgramInteractions input).map ChannelInteraction.toRaw := by
  exact interactionsWith_main_program_eq input offset

/-- The three channel calculations are opaque declarations above. This dispatcher therefore stays
small enough for the kernel to check without re-materializing all three expanded `main` proofs in one
term. -/
private theorem main_exposedChannelsLawful (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).ExposedChannelsLawful (stateExposure input offset) := by
  unfold Operations.ExposedChannelsLawful
  intro exposed exposedMem
  simp only [stateExposure, Readers.CPUState.exposedState, expose, List.mem_append,
    List.mem_singleton] at exposedMem
  rcases exposedMem with (rfl | rfl) | rfl
  · exact main_stateInteractions_eq input offset
  · exact main_memoryInteractions_eq input offset
  · exact main_programInteractions_eq input offset

omit [Fact (2 ^ 17 < p)] in
private theorem inputAgreement {input : Var Inputs (ZMod p)}
    {env env' : ProverEnvironment (ZMod p)}
    (h : ProvableStruct.Clean.eval env.toEnvironment input = ProvableStruct.Clean.eval env'.toEnvironment input) :
    (∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment input.adapter.op_b_memory.prev_value[i] =
        Expression.eval env'.toEnvironment input.adapter.op_b_memory.prev_value[i]) ∧
    Expression.eval env.toEnvironment input.adapter.op_c_memory.prev_value[0] =
      Expression.eval env'.toEnvironment input.adapter.op_c_memory.prev_value[0] ∧
    (∀ (i : ℕ) (_ : i < 4),
      Expression.eval env.toEnvironment (#v[input.isSrl, input.isSra, input.isSrlw, input.isSraw])[i] =
        Expression.eval env'.toEnvironment (#v[input.isSrl, input.isSra, input.isSrlw, input.isSraw])[i]) ∧
    Expression.eval env.toEnvironment input.adapter.imm_c =
      Expression.eval env'.toEnvironment input.adapter.imm_c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hv := congrArg (fun r : Inputs (ZMod p) => r.adapter.op_b_memory.prev_value) h
    change (ProvableStruct.Clean.eval env.toEnvironment input).adapter.op_b_memory.prev_value =
      (ProvableStruct.Clean.eval env'.toEnvironment input).adapter.op_b_memory.prev_value at hv
    rw [eval_opBPrev, eval_opBPrev] at hv
    simpa only [Vector.getElem_map] using congrArg (fun v : Word (ZMod p) => v[i]) hv
  · have hv := congrArg (fun r : Inputs (ZMod p) => r.adapter.op_c_memory.prev_value) h
    change (ProvableStruct.Clean.eval env.toEnvironment input).adapter.op_c_memory.prev_value =
      (ProvableStruct.Clean.eval env'.toEnvironment input).adapter.op_c_memory.prev_value at hv
    rw [eval_opCPrev, eval_opCPrev] at hv
    simpa only [Vector.getElem_map] using congrArg (fun v : Word (ZMod p) => v[0]) hv
  · intro i hi
    interval_cases i
    · exact Inputs.eval_congr_isSrl h
    · exact Inputs.eval_congr_isSra h
    · exact Inputs.eval_congr_isSrlw h
    · exact Inputs.eval_congr_isSraw h
  · have hv := congrArg (fun r : Inputs (ZMod p) => r.adapter.imm_c) h
    simpa only [eval_immC] using hv

/-- The `ShiftRight` chip row as a `GeneralFormalCircuit`: flag-gated RV64 `srl`/`sra`/`srlw`/`sraw`
semantic contract; output is the native `Columns` row struct. Soundness is proved (assembled
from the four per-op `Soundness/<Op>.lean` files); completeness is proved above (the former
deferred seam is closed).

The former 4M ceiling was ~100× over: every field here is a reference to an already-elaborated theorem,
so the bundle clears ≤40000 against the plain default. -/
@[expose] def circuit : GeneralFormalCircuit (ZMod p) Inputs Columns :=
  { name := "sp1.native.shift_right", main, elaborated,
    computableWitnesses := by
      preserve_tactic_target
      intro n input env env'
      constructor
      · simp only [main, circuit_norm, Nat.add_zero,
          Gadgets.Equality.toSubcircuit_computableWitnesses]
        repeat' apply And.intro
        all_goals intro h
        all_goals first
          | exact Subcircuit.computableWitnesses_of_localLength_zero _ _ _ _ rfl
          | intro _
            have hi := inputAgreement h
            first
              | exact populateAIR_congr env env' _ _ _ hi.1 hi.2.1 hi.2.2.1
              | exact bMsbIR_congr env env' _ _ hi.1 hi.2.2.1
              | exact srwMsbIR_congr env env' _ _ _ hi.1 hi.2.1 hi.2.2.1
              | exact ShiftLeftChip.cBitsIR_congr env env' _ hi.2.1
              | exact sraMsbV0123IR_congr env env' _ _ _ hi.1 hi.2.1 hi.2.2.1
              | exact vPowersInvIR_congr env env' _ hi.2.1
              | exact lowerLimbIR_congr env env' _ _ _ hi.1 hi.2.1 hi.2.2.1
              | exact higherLimbIR_congr env env' _ _ _ hi.1 hi.2.1 hi.2.2.1
              | exact limbResultIR_congr env env' _ _ _ hi.1 hi.2.1 hi.2.2.1
              | exact shiftU16IR_congr env env' _ _ hi.2.1 hi.2.2.1
              | exact wordImmIR_congr env env' _ _ hi.2.2.2 hi.2.2.1
      · intro h h_agrees
        simp only [CircuitType.eval_var_prover_to_verifier, ProvableStruct.Clean.eval_eq_eval] at h
        have length_eq : (main input).localLength n = elaborated.localLength input :=
          elaborated.localLength_eq input n
        rw [length_eq, localLength_eq] at h_agrees
        rw [elaborated.output_eq]
        simp (disch := omega) only [circuit_norm, h, h_agrees.get_eq]
        repeat' apply And.intro
        all_goals
          apply Vector.ext
          intro i hi
          simp (disch := omega) only [circuit_norm, h_agrees.get_eq],
    Assumptions := Assumptions, Spec := Spec,
    ProverAssumptions := ProverAssumptions, ProverSpec := fun _ _ _ => True,
    soundness := soundness, completeness := completeness,
    -- The shallow selector sum discharges the nine disabled byte pulls. Active multiplicities still
    -- need the assembled provider ledger.
    channelsWithRequirements := [memoryChannel.toRaw],
    requirementsChannelsLawful := fun input_var i₀ =>
      requirementsChannelsLawful_main input_var i₀,
    exposedChannels := stateExposure,
    exposedChannels_eq := by exact main_exposedChannelsLawful }

/-- Folded circuit projections used by whole-chip row codecs. -/
@[circuit_norm] theorem circuit_main_eq : (circuit (p := p)).main = main := rfl

@[circuit_norm] theorem circuit_localLength_eq (input : Var Inputs (ZMod p)) :
    (circuit (p := p)).localLength input = 33 := rfl

@[circuit_norm] theorem circuit_size_eq :
    (circuit (p := p)).size = size Inputs + 33 := by
  rw [GeneralFormalCircuit.size_eq, circuit_localLength_eq]

/-- The completed ShiftRight circuit exposes exactly the Memory interaction list above.  Stated via
the exposure-lawfulness theorem directly (not through `circuit`), keeping it independent of the
proof-bearing bundle. -/
theorem interactionsWith_memory_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).interactionsWith memoryChannel.toRaw =
      (exposedMemoryInteractions input offset).map ChannelInteraction.toRaw := by
  exact main_exposedChannelsLawful input offset
    ⟨memoryChannel.toRaw, (exposedMemoryInteractions input offset).map ChannelInteraction.toRaw⟩
    (by simp [stateExposure, Readers.CPUState.exposedState, expose])

/-- The row contains no Clean lookup operations; cross-table checks use channels. -/
theorem lookups_empty :
    ((circuit (p := p)).instantiate.operations 0).lookups = [] := by
  simp only [circuit_norm, witnessAny, GeneralFormalCircuit.toSubcircuit,
    GeneralFormalCircuit.toWithHint, GeneralFormalCircuit.WithHint.toSubcircuit,
    Operations.toNested_toFlat]
  simp [ShiftRightChip.main, Readers.CPUState.circuit,
    Readers.CPUState.main, Readers.ALUTypeReader.circuit,
    Readers.ALUTypeReader.main, Readers.RegisterWrite.circuit,
    Readers.RegisterWrite.main,
    Readers.RegisterAccessCols.circuit,
    Readers.RegisterAccessCols.main,
    Readers.RegisterAccessTimestamp.circuit,
    Readers.RegisterAccessTimestamp.main,
    U16MSBOperation.circuit,
    U16MSBOperation.main, ShiftRightCore.circuit,
    ShiftRightCore.main, Gadgets.Equality.main, circuit_norm]

/-- Upstream Clean creates one row per active State request using the shared hint layout. -/
@[expose] def generation : Air.Flat.WitnessGeneration.Generation (ZMod p) Inputs :=
  Native.Witgen.stateDemand (circuit (p := p)).name (fun input : Inputs (Clean.FExpr (ZMod p)) => input.state)
    (fun input => input.is_real)

/-- The ShiftRight chip as a flat-AIR component: one circuit, checked independently on each row.

A plain `def`, deliberately not an `abbrev` (see `AddChip.component` for the measurement). -/
@[expose] def component : Air.Flat.Component (ZMod p) where
  circuit := circuit
  Assumptions := circuit.Assumptions
  generation := generation

end SP1Clean.ShiftRightChip
