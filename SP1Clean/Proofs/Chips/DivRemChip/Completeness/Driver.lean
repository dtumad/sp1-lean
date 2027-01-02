module

public import SP1Clean.Proofs.Chips.DivRemChip.Defs
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Bounds
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Glue
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Shapes
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Euclid
import SP1Clean.Proofs.Chips.DivRemChip.Soundness
import SP1Clean.Proofs.Chips.DivRemChip.Assembly
import SP1Clean.Proofs.Chips.DivRemChip.Completeness.CompareComplete
import SP1Clean.Proofs.Chips.DivRemChip.Completeness.CoreComplete
import SP1Clean.Math.EvalVec
import SP1Clean.Circuits.Gadgets.DivRem.Selection
import SP1Clean.Proofs.Chips.DivRemChip.Completeness.BytePulls
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Abs

/-! # Completeness of the DivRem chip

The population lemma connects Clean's local witnesses to the comparison
inputs, the arithmetic contract and the result word. The parent proof then
uses these values at the five subcircuit boundaries in operation order.
-/

public section

open Clean

namespace SP1Clean.DivRemChip

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

-- `2 ^ 24` (subsuming `2 ^ 17`): the chip composes `MulOperation` — see `Defs`.
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

omit [Fact (2 ^ 24 < p)] in
/-- Reassemble a flattened witness using Clean's decoder. The program may carry
a literal width even when the output has a structured type. -/
private theorem readBlock {α : TypeMap} [ProvableType α] {n off : ℕ} (width : size α = n)
    {env : ProverEnvironment (ZMod p)} {xs : Vector (FExpr (ZMod p)) n} {wit : α (ZMod p)}
    (stored : env.ExtendsVector ((WitgenIR.ofCompositeFExpr (value := fields n) xs).eval env) off)
    (correct : ∀ (i : ℕ) (_ : i < n), xs[i].eval { env } = ((toElements wit).cast width)[i]) :
    valueFromOffset α off env.toEnvironment = wit := by
  subst n
  have cells : (Vector.mapRange (size α) fun i => env.get (off + i)) = toElements wit :=
    ProverEnvironment.ExtendsVector.ofFields stored correct
  exact (congrArg (ProvableType.fromElements (M := α)) cells).trans
    (ProvableType.fromElements_toElements wit)

omit [Fact (2 ^ 24 < p)] in
private theorem overflowBlock {env : ProverEnvironment (ZMod p)} {off : ℕ}
    {xs : Circuits.Types.IsEqualWordOperation (FExpr (ZMod p))}
    {wit : Circuits.Types.IsEqualWordOperation (ZMod p)}
    (stored : env.ExtendsVector ((WitgenIR.ofCompositeFExpr (value := fields 11)
      ((toElements xs).cast (show size Circuits.Types.IsEqualWordOperation = 11 from rfl))).eval env) off)
    (correct : Witgen.eval { env } xs = wit) :
    valueFromOffset Circuits.Types.IsEqualWordOperation off env.toEnvironment = wit := by
  apply readBlock rfl stored
  intro i hi
  rw [Vector.getElem_cast, Witgen.getElem_eval_toElements, correct, Vector.getElem_cast]

private theorem populated_contracts (env : ProverEnvironment (ZMod p)) (input : Var Inputs (ZMod p))
    (off : ℕ) (ir : ZMod p) (B C : Word (ZMod p)) (F : Vector (ZMod p) 8)
    (h_env : env.UsesLocalWitnessesCompleteness off ((populateRow input).operations off))
    (hir : Expression.eval env.toEnvironment input.is_real = ir)
    (hbpv : Eval.eval env.toEnvironment input.adapter.op_b_memory.prev_value = B)
    (hcpv : Eval.eval env.toEnvironment input.adapter.op_c_memory.prev_value = C)
    (hFlags : selectorFlags (Eval.eval env.toEnvironment input.selectors) = F)
    (hop : Expression.eval env.toEnvironment input.adapter.op_a_0 = 0)
    (hbU : B.isU64) (hcU : C.isU64) (hbin : ir = 0 ∨ ir = 1)
    (one : OneHot F)
    (hpadvals : ir = 0 → B = #v[0, 0, 0, 0] ∧ C = #v[1, 0, 0, 0] ∧ F = #v[0, 1, 0, 0, 0, 0, 0, 0]) :
    Eval.eval env (DivRemCompare.Inputs.ofCols (populatedRowAt input off)) =
      CompareComplete.honestInputs ir B C F ∧
    DivRemCore.CoreSpec (Eval.eval env (populatedRowAt input off)) ∧
    (Vector.mapRange 4 fun i => env.get (off + 1 + 4 + i)) = populateA B C F := by
  -- Clean’s bind lemma shares each operation list. Keep the witness programs
  -- folded while exposing the 210 cells and their offsets to the kernel.
  simp only [populateRow, Circuit.bind_def, Circuit.pure_def, Circuit.operations,
    witnessVectorIR, witnessField, witnessProgram, Witnessable.witnessIR_fields,
    Witnessable.witnessIR_provable, Clean.witnessIR, Operations.localLength,
    Nat.add_zero, List.cons_append, List.nil_append, ProverEnvironment.UsesLocalWitnessesCompleteness,
    and_true] at h_env
  obtain ⟨h_env_flags, h_env_qc, h_env_a, h_env_b, h_env_c, h_env_mullo, h_env_mulhi, h_env_scal,
    h_env_ctq, h_env_carry, h_env_ovb, h_env_ovc, h_env_isc0, h_env_absc, h_env_absr, h_env_rc,
    h_env_max, h_env_wcneg, h_env_wrneg, h_env_misc, h_env_cl, h_env_f, h_env_nei, h_env_bit,
    h_env_rem, h_env_quot, h_env_bmsb, h_env_cmsb, h_env_remmsb, h_env_quotmsb⟩ := h_env
  have hbpvE : ∀ (i : ℕ) (_ : i < 4), Expression.eval env.toEnvironment
      input.adapter.op_b_memory.prev_value[i] = B[i] := by
    intro i hi; rw [ProvableType.Clean.getElem_eval_fields, hbpv]
  have hcpvE : ∀ (i : ℕ) (_ : i < 4), Expression.eval env.toEnvironment
      input.adapter.op_c_memory.prev_value[i] = C[i] := by
    intro i hi; rw [ProvableType.Clean.getElem_eval_fields, hcpv]
  have hfALL : ∀ (k : ℕ) (_ : k < 8),
      (selectorFlags (Eval.eval env.toEnvironment input.selectors))[k] = 0 ∨ (selectorFlags (Eval.eval env.toEnvironment input.selectors))[k] = 1 := by
    intro k hk
    rw [hFlags]
    exact one.bit ⟨k, hk⟩
  have eDIVU := flagF_eval input.selectors env 1 (by decide)
  have eQC := quotCompFE_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
  have eA := aFE_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
  have eBc := compF_eval (selectors := input.selectors) (env := env) (vC := B) (hWC := hbpvE) (hUC := hbU)
  have eCc := compF_eval (selectors := input.selectors) (env := env) (vC := C) (hWC := hcpvE) (hUC := hcU)
  have eSCAL := scalFE_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
    (vir := ir) (hir := hir)
  have eCTQ := ctqProgram_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
  have eCARRY := carryProgram_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU) (hf := hfALL)
  have eOVB := ovbFE_eval (selectors := input.selectors) (env := env) (vB := B) (hWB := hbpvE)
    (vir := ir) (hir := hir)
  have eOVC := ovcFE_eval (selectors := input.selectors) (env := env) (vC := C) (hWC := hcpvE)
    (vir := ir) (hir := hir)
  have eISC0 := isC0FE_eval (selectors := input.selectors) (env := env) (vC := C) (hWC := hcpvE) (hUC := hcU)
  have eABSC := absCFE_eval (selectors := input.selectors) (env := env) (vC := C) (hWC := hcpvE) (hUC := hcU)
  have eABSR := absRemFE_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
  have eRC := remCompFE_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
  have eMAX := maxAbsFE_eval (selectors := input.selectors) (env := env) (vC := C) (hWC := hcpvE) (hUC := hcU)
  have eWCNEG := wCnegFE_eval (selectors := input.selectors) (env := env) (vC := C) (hWC := hcpvE) (hUC := hcU)
    (vir := ir) (hir := hir)
  have eWRNEG := wRnegProgram_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
    (vir := ir) (hir := hir)
  have eMISC := miscFE_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
    (vir := ir) (hir := hir)
  have eCL := clProgram_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
    (vir := ir) (hir := hir)
  have eLTF := ltfProgram_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
    (vir := ir) (hir := hir)
  have eNEI := neiProgram_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
    (vir := ir) (hir := hir)
  have eBIT := bitProgram_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
    (vir := ir) (hir := hir)
  have eREM := remFE_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
  have eQUOT := quotFE_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
  have eBM := bMsbFE_eval (selectors := input.selectors) (env := env) (vB := B) (hWB := hbpvE) (hUB := hbU)
  have eCM := cMsbFE_eval (selectors := input.selectors) (env := env) (vC := C) (hWC := hcpvE) (hUC := hcU)
  have eRM := remMsbFE_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
  have eQM := quotMsbFE_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
  have hf02 := one.signed64
  rw [← hFlags] at hf02
  have eMULLO := mulLowerProgram_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
    (vir := ir) (hir := hir)
  have eMULHI := mulUpperProgram_eval (selectors := input.selectors) (env := env) (vB := B) (vC := C)
    (hWB := hbpvE) (hWC := hcpvE) (hUB := hbU) (hUC := hcU)
    (vir := ir) (hir := hir) (hf02 := hf02)
  -- Seven flags read the input; DIVU is the single derived selector witness.
  have hfl0 : Expression.eval env.toEnvironment input.selectors[0] = F[0] := by
    simp only [← hFlags, selectorFlags, circuit_norm]
  have hfl1 : env.get off = F[1] := by
    rw [← hFlags]
    simpa only [circuit_norm, Nat.add_zero, eDIVU] using h_env_flags
  have hfl2 : Expression.eval env.toEnvironment input.selectors[1] = F[2] := by
    simp only [← hFlags, selectorFlags, circuit_norm]
  have hfl3 : Expression.eval env.toEnvironment input.selectors[2] = F[3] := by
    simp only [← hFlags, selectorFlags, circuit_norm]
  have hfl4 : Expression.eval env.toEnvironment input.selectors[3] = F[4] := by
    simp only [← hFlags, selectorFlags, circuit_norm]
  have hfl5 : Expression.eval env.toEnvironment input.selectors[4] = F[5] := by
    simp only [← hFlags, selectorFlags, circuit_norm]
  have hfl6 : Expression.eval env.toEnvironment input.selectors[5] = F[6] := by
    simp only [← hFlags, selectorFlags, circuit_norm]
  have hfl7 : Expression.eval env.toEnvironment input.selectors[6] = F[7] := by
    simp only [← hFlags, selectorFlags, circuit_norm]
  -- The field programs supply entire vectors at their original offsets.
  have hQCvec := ProverEnvironment.ExtendsVector.ofFields h_env_qc eQC
  have hAvec := ProverEnvironment.ExtendsVector.ofFields h_env_a eA
  have hBvec := ProverEnvironment.ExtendsVector.ofFields h_env_b eBc
  have hCvec := ProverEnvironment.ExtendsVector.ofFields h_env_c eCc
  have hABSCvec := ProverEnvironment.ExtendsVector.ofFields h_env_absc eABSC
  have hABSRvec := ProverEnvironment.ExtendsVector.ofFields h_env_absr eABSR
  have hRCvec := ProverEnvironment.ExtendsVector.ofFields h_env_rc eRC
  have hMAXvec := ProverEnvironment.ExtendsVector.ofFields h_env_max eMAX
  have hWCNEGvec := ProverEnvironment.ExtendsVector.ofFields h_env_wcneg eWCNEG
  have hRvec := ProverEnvironment.ExtendsVector.ofFields h_env_rem eREM
  have hQvec := ProverEnvironment.ExtendsVector.ofFields h_env_quot eQUOT
  have hWRNEGvec := ProverEnvironment.ExtendsVector.ofProgram h_env_wrneg eWRNEG
  have hLTCLvec := ProverEnvironment.ExtendsVector.ofProgram h_env_cl eCL
  have hLTFvec := ProverEnvironment.ExtendsVector.ofProgram h_env_f eLTF
  have hCTQvecW := ProverEnvironment.ExtendsVector.ofProgram h_env_ctq eCTQ
  have hCARRYvecW := ProverEnvironment.ExtendsVector.ofProgram h_env_carry eCARRY
  have hMULLO := (CoreComplete.evaluatedMulBlock_eq h_env_mullo).trans eMULLO
  have hMULHI := (CoreComplete.evaluatedMulBlock_eq h_env_mulhi).trans eMULHI
  simp only [hFlags] at hQCvec hAvec hBvec hCvec hABSCvec hABSRvec hRCvec hMAXvec hWCNEGvec hRvec hQvec
  simp only [hFlags] at hWRNEGvec hLTCLvec hLTFvec hCTQvecW hCARRYvecW hMULLO hMULHI eOVB eOVC
  have hOVB := overflowBlock h_env_ovb eOVB
  have hOVC := overflowBlock h_env_ovc eOVC
  simp only [hFlags] at eISC0
  have hISC0 := readBlock (wit := isC0Witness C F) rfl h_env_isc0 eISC0
  -- Split the seven scalar controls and the three event multiplicities once.
  have scal := ProverEnvironment.ExtendsVector.ofFields h_env_scal eSCAL
  have misc := ProverEnvironment.ExtendsVector.ofFields h_env_misc eMISC
  rw [hFlags] at scal misc
  have scalar (i : Fin 7) := congrArg (fun v : Vector (ZMod p) 7 => v[i.val]) scal
  have event (i : Fin 3) := congrArg (fun v : Vector (ZMod p) 3 => v[i.val]) misc
  simp only [Fin.forall_fin_succ, Fin.val_succ, Fin.val_zero, Nat.reduceAdd, Nat.add_zero,
    Vector.getElem_mapRange, populateScal_0, populateScal_1, populateScal_2, populateScal_3,
    populateScal_4, populateScal_5, populateScal_6, populateMisc_0, populateMisc_1, populateMisc_2]
    at scalar event
  obtain ⟨hOV, hBN, hBNNO, hBNNNO, hSC4, hREMNEG, hCN, -⟩ := scalar
  obtain ⟨hMISC0, hMISC1, hMISC2, -⟩ := event
  have hNEI := h_env_nei ⟨0, by decide⟩
  have hBIT := h_env_bit ⟨0, by decide⟩
  simp only [Witgen.M.eval_toIRLiteral, explicit_provable_type, eNEI, eBIT, hFlags, Nat.add_zero]
    at hNEI hBIT
  have hBM := h_env_bmsb ⟨0, by decide⟩
  have hCM := h_env_cmsb ⟨0, by decide⟩
  have hRM := h_env_remmsb ⟨0, by decide⟩
  have hQM := h_env_quotmsb ⟨0, by decide⟩
  have hSelectors := hFlags
  simp only [circuit_norm] at hSelectors
  simp only [circuit_norm, Nat.add_zero, eBM, eCM, eRM, eQM, hSelectors] at hBM hCM hRM hQM
  -- The padding template selects DIVU, so its signed sum is zero.
  have hsr : F[0] + F[2] + F[4] + F[5] = 1 → ir = 1 := by
    rcases hbin with h | h
    · simp [(hpadvals h).2.2]
    · exact fun _ => h
  refine ⟨?_, ?_, hAvec⟩
  · exact CompareComplete.evaluatedInputs_eq env input off
      ir B C F hir hbpv hcpv hfl4 hfl5 hfl6 hfl7 hSC4 hCvec
      hABSCvec hABSRvec hRCvec hMAXvec hWCNEGvec hWRNEGvec hLTCLvec hLTFvec
      hNEI hBIT hRvec hQvec hBM hCM hRM hQM hMISC0 hMISC1 hMISC2 hOVB hOVC
      hISC0
  · refine ⟨CoreComplete.evaluatedProductSpec env input off ir B C F
      hQCvec hCvec hCTQvecW hMULLO hMULHI hir hSC4 hfl0 hfl1 hfl2 hfl3 hcU hbin
      one hpadvals, ?_,
      ⟨CoreComplete.evaluatedSelectionEvidenceSpec env input off ir F
        hir hSC4 hfl0 hfl1 hfl2 hfl3 hfl4 hfl5 hfl6 hfl7 hbin one,
      CoreComplete.evaluatedRangeSpec env input off B C F hcU hCTQvecW
        hCARRYvecW hRCvec hABSCvec hABSRvec hQvec hRvec hREMNEG⟩⟩
    exact CoreComplete.evaluatedPopulatedOwnAssertsComplete env input off
      ir B C F hbU hcU hbin one hsr
      hfl0 hfl1 hfl2 hfl3 hfl4 hfl5 hfl6 hfl7 hir
      hSC4 hOV hBN hBNNO hBNNNO hREMNEG hCN hMISC0 hMISC1 hMISC2
      hBM hCM hRM hQM
      hBvec hCvec hQvec hQCvec hRvec hRCvec hAvec hABSCvec hABSRvec hMAXvec
      hCTQvecW hCARRYvecW hWCNEGvec hWRNEGvec hbpv hcpv
      hOVB hOVC hISC0
      hBIT hop

/-- Completeness: `main`'s honest `Populate` witnesses from explicit selector inputs satisfy every constraint under `ProverAssumptions`. -/
theorem completeness :
    GeneralFormalCircuit.Completeness (ZMod p) main ProverAssumptions (fun _ _ _ => True) := by
  circuit_proof_start_core
  let inputExpr := input_var
  rw [show main input_var = populateRow input_var >>= constrainRow input_var from rfl,
    Circuit.ConstraintsHold.bind_usesLocalWitnesses] at h_env
  replace h_env := h_env.1
  refine ⟨?_, trivial⟩
  simp +instances only [circuit_norm] at h_input
  provable_struct_simp
  dsimp only [ProverAssumptions, Readers.RTypeReader.WitnessAccess] at h_assumptions
  obtain ⟨hbU, hcU, ha_prev, hbin, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hpad,
    hop_a_0, h_cpu, hrac_a, hrac_b, hrac_c, hdec, hprevclk⟩ := h_assumptions
  have hsum := selectorFlags_sum_eq_one input_selectors
  have hbpv : Eval.eval env.toEnvironment input_var_adapter_op_b_memory_prev_value = input_adapter_op_b_memory_prev_value := by
    exact h_input.2.2.1.2.2.2.2.1.1
  have hcpv : Eval.eval env.toEnvironment input_var_adapter_op_c_memory_prev_value = input_adapter_op_c_memory_prev_value := by
    exact h_input.2.2.1.2.2.2.2.2.2.1
  have hir : Expression.eval env.toEnvironment input_var_is_real = input_is_real := h_input.1
  -- reduce the reducible operand projections, then abbreviate the operands and flags
  simp only [Inputs.op_b_val, Inputs.op_c_val] at hbU hcU
  set B := input_adapter_op_b_memory_prev_value with hBdef
  set C := input_adapter_op_c_memory_prev_value with hCdef
  have hselectors : Eval.eval env.toEnvironment input_var_selectors =
      input_selectors := by
    exact h_input.2.2.2
  -- Keep the derived flags folded in the large witness-pin hypotheses.
  let F := selectorFlags (Eval.eval env.toEnvironment input_var_selectors)
  have hFdef : F = selectorFlags input_selectors := congrArg selectorFlags hselectors
  have hFlags : selectorFlags (Eval.eval env.toEnvironment input_var_selectors) = F := rfl
  rw [← hFdef] at hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hsum
  have one : OneHot F := flags_val_sum hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hsum
  have hz : ∀ w : ZMod p, input_adapter_op_a_0 * w = 0 := fun w => by rw [hop_a_0, zero_mul]
  -- the padding template
  have hpadvals : input_is_real = 0 →
      B = #v[0, 0, 0, 0] ∧ C = #v[1, 0, 0, 0] ∧ F = #v[0, 1, 0, 0, 0, 0, 0, 0] := by
    intro h0
    obtain ⟨hb', hc', hf'⟩ := hpad h0
    simp only [Inputs.op_b_val, Inputs.op_c_val] at hb' hc'
    exact ⟨hb', hc', hFdef.trans hf'⟩
  obtain ⟨hCompareInputs, hCore, hAvec⟩ := populated_contracts env inputExpr i₀
    input_is_real B C F h_env hir hbpv hcpv hFlags ((h_input.2.2.1.2.2.1).trans hop_a_0)
    hbU hcU hbin one hpadvals
  have h_clk := Readers.ClkDiscipline.of_cpuState_spec h_cpu
  -- Split the witness-only prefix from the five folded proof boundaries in `constrainRow`.
  -- This is definitional factoring only: the flat operation order remains the Rust row order.
  simp only [main, ConstraintsHold.Completeness, Circuit.bind_forAllNoOffset]
  refine ⟨by
    simp only [populateRow, Circuit.bind_forAllNoOffset, witnessField, witnessVectorIR, witnessProgram, Witnessable.witnessIR_provable, Witnessable.witnessIR_fields, witnessIR, Circuit.pure_def, Circuit.operations,
      Operations.forAllNoOffset, and_true], ?_⟩
  -- Expose the five folded constraint boundaries after the witness-only prefix.
  rw [populateRow_output_eq]
  simp only [constrainRow, Circuit.bind_forAllNoOffset,
    subcircuitWithAssertion, assertion, Circuit.pure_def, Circuit.operations,
    Operations.forAllNoOffset, GeneralFormalCircuit.toSubcircuit_completeness,
    FormalAssertion.toSubcircuit_completeness, and_true]
  refine ⟨?cpu, ?rtype, ?compare, ?core, ?regwrite⟩
  case cpu =>
    simp +instances only [circuit_norm, h_input]
    exact ⟨hbin, h_cpu⟩
  case rtype =>
    simp +instances only [Readers.RTypeReader.circuit, Readers.RTypeReader.ProverAssumptionsD,
      Readers.RTypeReader.Assumptions, Readers.RTypeReader.Spec, populatedRowAt, circuit_norm, h_input]
    exact ⟨⟨hbin, hbin, h_clk⟩, ⟨⟨hz _, hz _, hz _, hz _⟩, Or.inl hop_a_0, hrac_a, hrac_b,
      hrac_c, hdec, fun hr => ⟨ha_prev hr, hbU, hcU, (hprevclk hr).1, (hprevclk hr).2.1,
        (hprevclk hr).2.2⟩⟩⟩
  case compare =>
    refine ⟨?_, ?_⟩
    · simp only [DivRemCompare.circuit]
      rw [hCompareInputs]
      exact CompareComplete.honestAssumptions input_is_real B C F hbU hcU hbin
        one
    · simp only [DivRemCompare.circuit]
      rw [hCompareInputs]
      exact CompareComplete.honestSpec input_is_real B C F hbU hcU hbin
        one hpadvals
  case core =>
    simp only [DivRemCore.circuit, DivRemCore.Assumptions, true_and]
    exact hCore
  case regwrite =>
    simp +instances only [Readers.RegisterWrite.circuit, Readers.RegisterWrite.Assumptions,
      Readers.RegisterWrite.Spec, populatedRowAt_a_eq, circuit_norm, h_input]
    exact ⟨hbin, fun _ => by rw [hAvec]; exact populateA_isU64 B C F, h_clk.at_four⟩

end SP1Clean.DivRemChip
