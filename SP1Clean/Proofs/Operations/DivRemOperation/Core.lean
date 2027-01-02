module

import ToClean.Circuit.ComputableWitnesses
public import SP1Clean.Native.Operations.DivRemOperation.Core
public import SP1Clean.Semantics.Specs.DivRem
public import SP1Clean.Circuits.Gadgets.DivRem.CoreContract
import SP1Clean.Circuits.Gadgets.DivRem.Selection
import SP1Clean.Circuits.Channels.ByteTable
import SP1Clean.Math.Gate
meta import SP1Clean.Proofs.CircuitProofStart

/-! # `DivRemCore` — the `FormalAssertion` bundle (soundness / completeness / contract)

The DivRem product/own-assert/byte-range assertion cluster as a Clean `FormalAssertion` over the
whole committed row (`DivRemChip.Columns`). The circuit
(`Native/Operations/DivRemOperation/Core.lean`) witnesses nothing, so both directions are
input-level repackaging: soundness maps the two composed `MulOperation` contracts, including their committed result
words, the own-assert tail (through the `ownAsserts_map_eval` var↔value
transport), and the 32 gated byte-pull guarantees onto the matching `CoreSpec` conjuncts — deriving
the selection block (`is_real`/flag binariness, one-hot, `SelectionSpec`) from the gate equations
inside the own-assert tail via the `OwnAsserts.lean` membership lemmas — and completeness feeds
each constraint back from the same conjuncts. -/

public section

open Clean

namespace SP1Clean.DivRemCore

open Circuit
open SP1Clean.Channels (byteChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

omit [Fact (2 ^ 24 < p)] in
/-- **Var↔value transport for the own-assert tail.** Mapping `Expression.eval` over the
carrier-generic `ownAsserts` chain at `R = Expression (ZMod p)` yields the same chain at
`R = ZMod p`, given the per-field evaluation pins (exactly the components of a
`circuit_proof_start` `h_input`). This is the one lemma that lets `CoreSpec`'s raw
`OwnAssertsHold` bundle be stated over the evaluated row while both `FormalAssertion`
directions stay pure repackaging. -/
theorem ownAsserts_map_eval (env : Environment (ZMod p)) (colsV : Var DivRemChip.Columns (ZMod p))
    (cols : DivRemChip.Columns (ZMod p))
    (pDiv : Expression.eval env colsV.is_div = cols.is_div)
    (pDivu : Expression.eval env colsV.is_divu = cols.is_divu)
    (pRem : Expression.eval env colsV.is_rem = cols.is_rem)
    (pRemu : Expression.eval env colsV.is_remu = cols.is_remu)
    (pDivw : Expression.eval env colsV.is_divw = cols.is_divw)
    (pRemw : Expression.eval env colsV.is_remw = cols.is_remw)
    (pDivuw : Expression.eval env colsV.is_divuw = cols.is_divuw)
    (pRemuw : Expression.eval env colsV.is_remuw = cols.is_remuw)
    (pIr : Expression.eval env colsV.is_real = cols.is_real)
    (pIrnw : Expression.eval env colsV.is_real_not_word = cols.is_real_not_word)
    (pOv : Expression.eval env colsV.is_overflow = cols.is_overflow)
    (pBn : Expression.eval env colsV.b_neg = cols.b_neg)
    (pBnno : Expression.eval env colsV.b_neg_not_overflow = cols.b_neg_not_overflow)
    (pBnnno : Expression.eval env colsV.b_not_neg_not_overflow = cols.b_not_neg_not_overflow)
    (pRn : Expression.eval env colsV.rem_neg = cols.rem_neg)
    (pCn : Expression.eval env colsV.c_neg = cols.c_neg)
    (pAce : Expression.eval env colsV.abs_c_alu_event = cols.abs_c_alu_event)
    (pAre : Expression.eval env colsV.abs_rem_alu_event = cols.abs_rem_alu_event)
    (pRcm : Expression.eval env colsV.remainder_check_multiplicity = cols.remainder_check_multiplicity)
    (pBm : Expression.eval env colsV.b_msb.msb = cols.b_msb.msb)
    (pRm : Expression.eval env colsV.rem_msb.msb = cols.rem_msb.msb)
    (pCm : Expression.eval env colsV.c_msb.msb = cols.c_msb.msb)
    (pQm : Expression.eval env colsV.quot_msb.msb = cols.quot_msb.msb)
    (pOvb : Expression.eval env colsV.is_overflow_b.is_diff_zero.result = cols.is_overflow_b.is_diff_zero.result)
    (pOvc : Expression.eval env colsV.is_overflow_c.is_diff_zero.result = cols.is_overflow_c.is_diff_zero.result)
    (pIsc0 : Expression.eval env colsV.is_c_0.result = cols.is_c_0.result)
    (pLtb : Expression.eval env colsV.remainder_lt_operation.u16_compare_operation.bit = cols.remainder_lt_operation.u16_compare_operation.bit)
    (pOpa0 : Expression.eval env colsV.adapter.op_a_0 = cols.adapter.op_a_0)
    (vBpv : Eval.eval env colsV.adapter.op_b_memory.prev_value = cols.adapter.op_b_memory.prev_value)
    (vCpv : Eval.eval env colsV.adapter.op_c_memory.prev_value = cols.adapter.op_c_memory.prev_value)
    (vA : Eval.eval env colsV.a = cols.a)
    (vB : Eval.eval env colsV.b = cols.b)
    (vC : Eval.eval env colsV.c = cols.c)
    (vQ : Eval.eval env colsV.quotient = cols.quotient)
    (vQC : Eval.eval env colsV.quotient_comp = cols.quotient_comp)
    (vR : Eval.eval env colsV.remainder = cols.remainder)
    (vRC : Eval.eval env colsV.remainder_comp = cols.remainder_comp)
    (vAR : Eval.eval env colsV.abs_remainder = cols.abs_remainder)
    (vAC : Eval.eval env colsV.abs_c = cols.abs_c)
    (vMax : Eval.eval env colsV.max_abs_c_or_1 = cols.max_abs_c_or_1)
    (vCnegV : Eval.eval env colsV.c_neg_operation.value = cols.c_neg_operation.value)
    (vRnegV : Eval.eval env colsV.rem_neg_operation.value = cols.rem_neg_operation.value)
    (vCtq : Eval.eval env colsV.c_times_quotient = cols.c_times_quotient)
    (vCarry : Eval.eval env colsV.carry = cols.carry) :
    (DivRemChip.ownAsserts colsV).map (Expression.eval env)
      = DivRemChip.ownAsserts cols := by
  simp only [DivRemChip.ownAsserts, DivRemChip.operandAsserts, DivRemChip.divisionAsserts,
    DivRemChip.checkAsserts, List.map_append, List.map_cons, List.map_nil, eval_sub, Expression.eval,
    pDiv, pDivu, pRem, pRemu, pDivw, pRemw, pDivuw, pRemuw, pIr, pIrnw, pOv, pBn, pBnno, pBnnno,
    pRn, pCn, pAce, pAre, pRcm, pBm, pRm, pCm, pQm, pOvb, pOvc, pIsc0, pLtb, pOpa0,
    ProvableType.Clean.getElem_eval_fields,
    vBpv, vCpv, vA, vB, vC, vQ, vQC, vR, vRC, vAR, vAC, vMax, vCnegV, vRnegV,
    vCtq, vCarry]

omit [Fact (2 ^ 24 < p)] in
/-- Evaluating the assertion list preserves satisfaction in both directions.
The equality only mentions expressions read by the assertions. Other columns
can still be opaque when applying the lemma to a generated row. -/
theorem ownAssertsHold_iff {env : Environment (ZMod p)}
    {colsV : Var DivRemChip.Columns (ZMod p)} {cols : DivRemChip.Columns (ZMod p)}
    (pins : (DivRemChip.ownAsserts colsV).map (Expression.eval env) = DivRemChip.ownAsserts cols) :
    OwnAssertsHold cols ↔ ∀ e ∈ DivRemChip.ownAsserts colsV, Expression.eval env e = 0 := by
  simp only [OwnAssertsHold, ← pins, List.forall_mem_map]

/-- The core cluster is self-contained. Its composed multiplications recover operand limb bounds
from their own safe byte-decomposition pulls, while the gate/flag facts come from the core's
own-assert tail. No range fact has to be assumed by the parent chip. -/
@[expose] def Assumptions (_cols : DivRemChip.Columns (ZMod p)) : Prop := True

theorem soundness : FormalAssertion.Soundness (ZMod p) main Assumptions CoreSpec := by
  circuit_proof_start [CoreSpec]
  clear h_assumptions
  obtain ⟨hMulLo, hMulUp, hOwn, hByte⟩ := h_holds
  -- normalize the own-assert block to list-membership form
  simp only [DivRemChip.assertZeros, DivRemChip.forAllNoOffset_map_assert] at hOwn
  -- the gate/flag binaries and the one-hot sum, extracted from the own-assert tail by membership
  have e355 := hOwn _ (DivRemChip.isReal_gate_mem_ownAsserts _)
  have e343 := hOwn _ (DivRemChip.isRealNotWord_gate_mem_ownAsserts _)
  have e325 := hOwn _ (DivRemChip.isDiv_gate_mem_ownAsserts _)
  have e327 := hOwn _ (DivRemChip.isDivu_gate_mem_ownAsserts _)
  have e329 := hOwn _ (DivRemChip.isRem_gate_mem_ownAsserts _)
  have e331 := hOwn _ (DivRemChip.isRemu_gate_mem_ownAsserts _)
  have e333 := hOwn _ (DivRemChip.isDivw_gate_mem_ownAsserts _)
  have e335 := hOwn _ (DivRemChip.isRemw_gate_mem_ownAsserts _)
  have e337 := hOwn _ (DivRemChip.isDivuw_gate_mem_ownAsserts _)
  have e339 := hOwn _ (DivRemChip.isRemuw_gate_mem_ownAsserts _)
  have e367 := hOwn _ (DivRemChip.flagsSum_mem_ownAsserts _)
  simp only [circuit_norm, h_input] at e355 e343 e325 e327 e329 e331 e333 e335 e337 e339 e367
  have bIr := bool_of_mul_pred e355
  have bIrnw := bool_of_mul_pred e343
  have bDiv := bool_of_mul_pred e325
  have bDivu := bool_of_mul_pred e327
  have bRem := bool_of_mul_pred e329
  have bRemu := bool_of_mul_pred e331
  have bDivw := bool_of_mul_pred e333
  have bRemw := bool_of_mul_pred e335
  have bDivuw := bool_of_mul_pred e337
  have bRemuw := bool_of_mul_pred e339
  have hsum1 : input_is_divu + input_is_remu + input_is_div + input_is_rem + input_is_divw
      + input_is_remw + input_is_divuw + input_is_remuw = 1 := by linear_combination - e367
  have hvals := DivRemChip.flags_val_sum bDivu bRemu bDiv bRem bDivw bRemw bDivuw bRemuw hsum1
  have hsum2 : input_is_div.val + input_is_divu.val + input_is_rem.val + input_is_remu.val
      + input_is_divw.val + input_is_remw.val + input_is_divuw.val + input_is_remuw.val = 1 := by
    omega
  have bDR := bool_add_of_val_le_one (a := input_is_div) (b := input_is_rem) (by omega)
  have bDRu := bool_add_of_val_le_one (a := input_is_divu) (b := input_is_remu) (by omega)
  -- the two composed Mul contracts
  have hSpecLo := hMulLo ⟨bIr, fun h => absurd h zero_ne_one, bIr, Or.inl rfl,
    Or.inl rfl, Or.inl rfl, Or.inl rfl, by simpa using bIr⟩
  have hSpecUp := hMulUp ⟨bIrnw, fun h => absurd h zero_ne_one, Or.inl rfl, bDR,
    bDRu, Or.inl rfl, Or.inl rfl, by
      rcases bool_add_four_of_val_le_one (a := input_is_div) (b := input_is_rem)
        (c := input_is_divu) (d := input_is_remu) (by omega) with h | h
      · left; linear_combination h
      · right; linear_combination h⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨hSpecLo, hSpecUp⟩
  · -- the raw own-assert bundle, transported to the evaluated row
    refine (ownAssertsHold_iff ?_).mpr hOwn
    apply ownAsserts_map_eval <;> simp only [h_input]
  · -- the binary gates, one-hot equation, and committed case selection
    simp only [SelectionEvidenceSpec]
    exact ⟨bIr, bIrnw, bDiv, bDivu, bRem, bRemu, bDivw, bRemw, bDivuw, bRemuw, hsum1,
      fun _ => selection_of_flags hsum2⟩
  · -- Each enabled pull proves the corresponding limb bound.
    have range := byteRowSpec_u16 (p := p)
    simp only [Nat.cast_ofNat] at range
    simpa only [RangeSpec, byteChannel, range, ProvableType.Clean.getElem_eval_fields,
      h_input, Nat.cast_ofNat, Nat.forall_lt_succ_left', Nat.not_lt_zero, forall_false,
      implies_true, and_true, and_assoc, imp_and] using hByte
  · -- The byte pulls require binary selectors.
    and_intros <;>
      first
        | exact Or.inl rfl
        | trivial

theorem completeness : FormalAssertion.Completeness (ZMod p) main Assumptions CoreSpec := by
  circuit_proof_start [CoreSpec]
  clear h_assumptions
  obtain ⟨hProduct, hOwnH, hSelection, hRange⟩ := h_spec
  unfold ProductSpec at hProduct
  obtain ⟨hSpecLo, hSpecUp⟩ := hProduct
  simp only [SelectionEvidenceSpec] at hSelection
  obtain ⟨bIr, bIrnw, bDiv, bDivu, bRem, bRemu, bDivw, bRemw, bDivuw, bRemuw,
    hsum1, hsel⟩ := hSelection
  have hvals := DivRemChip.flags_val_sum bDivu bRemu bDiv bRem bDivw bRemw bDivuw bRemuw hsum1
  have bDR := bool_add_of_val_le_one (a := input_is_div) (b := input_is_rem) (by omega)
  have bDRu := bool_add_of_val_le_one (a := input_is_divu) (b := input_is_remu) (by omega)
  refine ⟨⟨⟨bIr, fun h => absurd h zero_ne_one, bIr, Or.inl rfl, Or.inl rfl,
      Or.inl rfl, Or.inl rfl, by simpa using bIr⟩, hSpecLo⟩,
    ⟨⟨bIrnw, fun h => absurd h zero_ne_one, Or.inl rfl, bDR, bDRu, Or.inl rfl,
      Or.inl rfl, by
        rcases bool_add_four_of_val_le_one (a := input_is_div) (b := input_is_rem)
          (c := input_is_divu) (d := input_is_remu) (by omega) with h | h
        · left; linear_combination h
        · right; linear_combination h⟩, hSpecUp⟩, ?_, ?_⟩
  · simp only [DivRemChip.assertZeros, DivRemChip.forAllNoOffset_map_assert]
    refine (ownAssertsHold_iff ?_).mp hOwnH
    apply ownAsserts_map_eval <;> simp only [h_input]
  · have range := byteRowSpec_u16 (p := p)
    simp only [Nat.cast_ofNat] at range
    simpa only [RangeSpec, byteChannel, range, ProvableType.Clean.getElem_eval_fields,
      h_input, Nat.cast_ofNat, Nat.forall_lt_succ_left', Nat.not_lt_zero, forall_false,
      implies_true, and_true, and_assoc, imp_and] using hRange

private theorem main_requirementsChannelsLawful (input_var : Var DivRemChip.Columns (ZMod p)) (i₀ : ℕ) :
    ((main input_var).operations i₀).RequirementsChannelsLawful
      (elaborated (p := p)).channelsWithGuarantees [] := by
  have h_byte : (byteChannel (p := p)).toRaw ∈ (elaborated (p := p)).channelsWithGuarantees := by
    simp only [circuit_norm]
  dsimp only [Operations.RequirementsChannelsLawful]
  refine ⟨?_, ?_, ?_⟩
  · simp only [main, Circuit.operations, Circuit.bind_def, assertion,
      DivRemChip.assertZeros, Channel.pullIf,
      Operations.localLength]
    simp only [Operations.subcircuitChannelsWithRequirements_append,
      Operations.subcircuitChannelsWithRequirements_subcircuit,
      Operations.subcircuitChannelsWithRequirements_interact,
      Operations.subcircuitChannelsWithRequirements_nil,
      DivRemChip.subChannelsR_map_assert,
      FormalAssertion.toSubcircuit_channelsWithRequirements,
      MulOperation.circuit, List.append_nil, List.nil_subset]
  · intro channel h_channel
    simp only [main, Circuit.operations, Circuit.bind_def, assertion,
      DivRemChip.assertZeros, Channel.pullIf,
      Operations.localLength] at h_channel
    simp only [Operations.shallowChannels_append, Operations.shallowChannels_subcircuit,
      Operations.shallowChannels_interact, Operations.shallowChannels_nil,
      DivRemChip.shallowChannels_map_assert, List.nil_append] at h_channel
    simp only [ChannelInteraction.toRaw_channel, List.mem_append, List.mem_singleton,
      or_self] at h_channel
    subst channel
    exact Or.inl h_byte
  · intro env h_constraints
    simp only [main, Circuit.operations, Circuit.bind_def, assertion,
      DivRemChip.assertZeros, Channel.pullIf,
      Operations.localLength] at h_constraints ⊢
    simp only [ConstraintsHold.Shallow, Operations.forAllNoOffset_append,
      Operations.forAllNoOffset, DivRemChip.forAllNoOffset_map_assert, true_and,
      and_true] at h_constraints
    have real := h_constraints _ (DivRemChip.isReal_gate_mem_ownAsserts _)
    simp only [circuit_norm] at real
    have bIr := bool_of_mul_pred real
    have h_pull_ir (msg : ByteRow (Expression (ZMod p))) :
        (byteChannel.pulledIf input_var.is_real msg).toRaw.Requirements env := by
      simpa only [circuit_norm] using bIr
    simp only [Operations.InChannelsOrRequirements, Operations.forAllNoOffset_append,
      Operations.forAllNoOffset, DivRemChip.forAllNoOffset_map_assert, List.not_mem_nil,
      false_or, true_and, and_true]
    and_intros
    all_goals first
      | exact h_pull_ir _
      | (intro e he; trivial)

/-- The DivRem product/own-assert/byte-range assertion cluster as a Clean-native
`FormalAssertion`: two composed `MulOperation` assertions, the eight product-glue asserts, the
chip's own assertZero tail, and the 32 gated byte-range pulls over the committed row; no fresh
witnesses, semantic contract `DivRemCore.CoreSpec`. -/
@[expose] def circuit : FormalAssertion (ZMod p) DivRemChip.Columns :=
  { main, elaborated,
    computableWitnesses := FormalCircuitBase.computableWitnesses_unit_of_localLength_zero
      elaborated (fun _ => rfl),
    Assumptions := Assumptions,
    Spec := CoreSpec,
    soundness := soundness,
    completeness := completeness,
    channelsWithRequirements := [],
    requirementsChannelsLawful := by exact main_requirementsChannelsLawful }

@[circuit_norm] lemma channelsWithRequirements_eq :
    (circuit (p := p)).channelsWithRequirements = [] := rfl

@[circuit_norm] lemma circuit_localLength (x : Var DivRemChip.Columns (ZMod p)) :
    circuit.localLength x = 0 := rfl

end SP1Clean.DivRemCore
