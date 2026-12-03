import SP1Clean.Machine.Grounding.Contracts

/-! # UType instruction grounding -/

open LeanRV64D

namespace SP1Clean.Soundness

open Sail LeanRV64D LeanRV64D.Functions
open Air.Flat Circuit
open SP1Clean.Soundness.Target
open SP1Clean.Soundness.TimedGrounding
open SP1Clean.Semantics
open SP1Clean.Channels (StateMsg MemoryMsg)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

variable [Fact (2 ^ 25 < p)]

/-- U-type records the same conditional destination effect as the shared J-type reader. -/
theorem uTypeChip_commitEq (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = uTypeChipDescriptor (p := p)) :
    (decoded.toChipRow data).view.commit =
      Trace.CommitEffect.destination (decoded.toChipRow data).view.adapter.op_a_0 := by
  chip_subst uTypeChipDescriptor (p := p)
  rfl

/-- The folded U-type chip `Spec` exposes the J-type reader's selector and x0 zeroing facts. -/
theorem uTypeChip_specFacts (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = uTypeChipDescriptor (p := p))
    (real : (decoded.toChipRow data).view.is_real = 1)
    (spec : (decoded.toChipRow data).chipSpec data) :
    ((decoded.toChipRow data).view.adapter.op_a_0 = 0 ∨
      (decoded.toChipRow data).view.adapter.op_a_0 = 1) ∧
    ((decoded.toChipRow data).view.adapter.op_a_0 = 1 →
      Word.toBitVec64 (decoded.toChipRow data).view.rdWrite = 0) := by
  chip_subst uTypeChipDescriptor (p := p)
  let env := Environment.fromArray physical data
  change UTypeChip.Spec
    (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput env)
    (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowOutput env) data at spec
  have realInput :
      (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput env).is_real = 1 := by
    change ((uTypeChipDescriptor (p := p)).decodeRow data physical).view.is_real = 1 at real
    rw [uTypeViewOf_decodeRow] at real
    simpa only [uTypeViewOf, UTypeChip.rowView] using real
  let readerInput : Readers.JTypeReader.Inputs (ZMod p) :=
    { cols := (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowOutput env).adapter
      is_real := (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput env).is_real
      is_trusted := (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput env).is_real
      clk_high := (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowOutput
        env).state.clk_high
      clk_low := (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowOutput
          env).state.clk_0_16 +
        (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowOutput
          env).state.clk_16_24 * 65536
      pc := (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowOutput env).state.pc
      opcode :=
        (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput env).is_auipc * 48 +
          (1 - (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput
            env).is_auipc) * 49
      wv0 := (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowOutput
        env).add_operation.value[0]
      wv1 := (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowOutput
        env).add_operation.value[1]
      wv2 := (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowOutput
        env).add_operation.value[2]
      wv3 := (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowOutput
        env).add_operation.value[3] }
  have reader : Readers.JTypeReader.Spec readerInput := by
    simpa only [readerInput] using spec.1
  have trusted : readerInput.is_trusted = 1 := by
    simpa only [readerInput] using realInput
  have facts :
      (readerInput.cols.op_a_0 = 0 ∨ readerInput.cols.op_a_0 = 1) ∧
      (readerInput.cols.op_a_0 = 1 →
        Word.toBitVec64
          (#v[readerInput.wv0, readerInput.wv1, readerInput.wv2, readerInput.wv3] :
            Word (ZMod p)) = 0) :=
    ⟨Readers.JTypeReader.opA0_binary_of_spec readerInput reader trusted,
      jtypeWrite_zero_of_spec readerInput reader⟩
  change
    (((uTypeChipDescriptor (p := p)).decodeRow data physical).view.adapter.op_a_0 = 0 ∨
      ((uTypeChipDescriptor (p := p)).decodeRow data physical).view.adapter.op_a_0 = 1) ∧
    (((uTypeChipDescriptor (p := p)).decodeRow data physical).view.adapter.op_a_0 = 1 →
      Word.toBitVec64
        ((uTypeChipDescriptor (p := p)).decodeRow data physical).view.rdWrite = 0)
  rw [uTypeViewOf_decodeRow]
  simp only [uTypeViewOf, UTypeChip.rowView, Circuits.Types.JTypeReader.toAdapterView]
  simpa only [env, readerInput, wordFour_eta] using facts

/-- U-type's immediate, PC, padding, and U-immediate decode assumptions all come from the active
Program row plus its physical LUI/AUIPC selector gate. -/
theorem uTypeChip_assumptionsLocal :
    ChipAssumptionsLocalContract (uTypeChipDescriptor (p := p)) := by
  intro proverData decoded hchip staticInputs real program decode _memory
  have rowConstraints := staticInputs.constraints
  have programSpec := staticInputs.programRowSpec real
  have immBOne := uTypeChip_jtypeMemoryInteractionShape.imm_b_eq_one decoded proverData hchip
  have immediate : Word.isU64 (decoded.toChipRow proverData).view.adapter.op_b := by
    apply decode.immediate_words_isU64.1
    simpa only [programAccess, ProgramAccess.toRow] using immBOne
  have pcWord : Word.isU64
      (#v[(decoded.toChipRow proverData).view.state.pc[0],
        (decoded.toChipRow proverData).view.state.pc[1],
        (decoded.toChipRow proverData).view.state.pc[2], 0] : Word (ZMod p)) :=
    Word.isU64_of_cases programSpec.2.1 programSpec.2.2.1 programSpec.2.2.2.1 (by simp)
  chip_subst uTypeChipDescriptor (p := p)
  let env := Environment.fromArray physical proverData
  have inputEq : Eval.eval env (varFromOffset UTypeChip.Inputs 0) =
      (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput env) :=
    eval_varFromOffset_valueFromOffset UTypeChip.Inputs 0 env
  change Word.isU64 (uTypeViewOf env).adapter.op_b at immediate
  rw [uTypeViewOf_adapter, inputEq] at immediate
  change Word.isU64
    (#v[(uTypeViewOf env).state.pc[0], (uTypeViewOf env).state.pc[1],
      (uTypeViewOf env).state.pc[2], 0] : Word (ZMod p)) at pcWord
  rw [uTypeViewOf_state, inputEq] at pcWord
  have selector :=
    UTypeChip.isAuipc_binary_of_constraints env rowConstraints
  have decode' : decodedInROM program (programAccess (uTypeViewOf env)).toRow := by
    simpa only [DecodedInstructionRow.toChipRow, uTypeViewOf_decodeRow, env] using decode
  have decodeRelation :
      Word.toBitVec64
          (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput
            env).adapter.op_b_imm =
        RV64.lui (UTypeChip.immOf
          (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput env).adapter) := by
    rcases selector with selectorZero | selectorOne
    · have opcodeEq :
          (programAccess (uTypeViewOf env)).toRow.opcode =
            ((uopToOpcode uop.LUI).toNat : ZMod p) := by
        simp [programAccess, ProgramAccess.toRow, uTypeViewOf, UTypeChip.rowView,
          selectorZero, uopToOpcode, Opcode.toNat]
      have immC : (programAccess (uTypeViewOf env)).toRow.imm_c = 1 := rfl
      obtain ⟨word, imm, rd, fetch, decodedAll, opA, opB⟩ :=
        decodesUType uop.LUI decode' opcodeEq immC
      have opBInput :
          (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput
              env).adapter.op_b_imm =
            bitVecToWord ((imm.signExtend 64) <<< 12) := by
        change (uTypeViewOf env).adapter.op_b =
          bitVecToWord ((imm.signExtend 64) <<< 12) at opB
        rw [uTypeViewOf_adapter, inputEq] at opB
        exact opB
      have immEq := SP1Clean.UTypeChip.immOf_bind imm
        (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput env).adapter opBInput
      rw [opBInput, immEq, toBitVec64_bitVecToWord]
      exact uTypeSignExtend_shiftLeft imm
    · have opcodeEq :
          (programAccess (uTypeViewOf env)).toRow.opcode =
            ((uopToOpcode uop.AUIPC).toNat : ZMod p) := by
        simp [programAccess, ProgramAccess.toRow, uTypeViewOf, UTypeChip.rowView,
          selectorOne, uopToOpcode, Opcode.toNat]
      have immC : (programAccess (uTypeViewOf env)).toRow.imm_c = 1 := rfl
      obtain ⟨word, imm, rd, fetch, decodedAll, opA, opB⟩ :=
        decodesUType uop.AUIPC decode' opcodeEq immC
      have opBInput :
          (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput
              env).adapter.op_b_imm =
            bitVecToWord ((imm.signExtend 64) <<< 12) := by
        change (uTypeViewOf env).adapter.op_b =
          bitVecToWord ((imm.signExtend 64) <<< 12) at opB
        rw [uTypeViewOf_adapter, inputEq] at opB
        exact opB
      have immEq := SP1Clean.UTypeChip.immOf_bind imm
        (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput env).adapter opBInput
      rw [opBInput, immEq, toBitVec64_bitVecToWord]
      exact uTypeSignExtend_shiftLeft imm
  have concrete : UTypeChip.Assumptions
      (({ circuit := UTypeChip.circuit (p := p), Assumptions := (UTypeChip.circuit (p := p)).Assumptions, generation := UTypeChip.generation } : Component (ZMod p)).rowInput env) proverData :=
      ⟨immediate, pcWord, decodeRelation⟩
  exact (uTypeChipDescriptor_assumptions_iff proverData physical).mpr concrete

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem uTypeChip_assumptions :
    ChipAssumptionsContract (uTypeChipDescriptor (p := p)) := by
  intro witness constraints balanced decoded hchip member
  exact uTypeChip_assumptionsLocal witness.data decoded hchip
    (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- U-type accepts both destination branches. -/
theorem uTypeChip_routingLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = uTypeChipDescriptor (p := p) →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ program : GuestProgram,
        decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
          RdGuardFact (uTypeChipDescriptor (p := p)) (decoded.toChipRow proverData).view := by
  intros
  trivial

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem uTypeChip_routing : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = uTypeChipDescriptor (p := p) →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ program : GuestProgram,
        decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
          RdGuardFact (uTypeChipDescriptor (p := p)) (decoded.toChipRow witness.data).view := by
  intro witness constraints decoded hchip member real program decode
  exact uTypeChip_routingLocal witness.data decoded hchip
    (decodedInstructionRow_constraints witness constraints decoded member) real program decode

/-- U-type readiness consists of the Program-row PC bound and the physical variant-selector gate. -/
theorem uTypeChip_readinessLocal : ChipReadinessLocalContract (uTypeChipDescriptor (p := p)) := by
  intro proverData decoded hchip staticInputs real guard program decode
    openInputs state operands sourceA _pulls
  have rowConstraints := staticInputs.constraints
  have programSpec := staticInputs.programRowSpec real
  chip_subst uTypeChipDescriptor (p := p)
  exact ⟨programSpec.2.1,
    UTypeChip.isAuipc_binary_of_constraints
      (Environment.fromArray physical proverData) rowConstraints⟩

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem uTypeChip_readiness : ChipReadinessContract (uTypeChipDescriptor (p := p)) := by
  intro witness constraints balanced decoded hchip member
  exact uTypeChip_readinessLocal witness.data decoded hchip
    (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- U-type's chip-specific residue for the destination-only J-type constructor. -/
theorem uTypeChip_jtypeGroundingData :
    JTypeChipGroundingData (uTypeChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := uTypeChip_jtypeMemoryInteractionShape
  viewClockBounds := uTypeChip_viewClockBounds
  timestampBound := uTypeChip_activeTimestampBound
  commit_eq := uTypeChip_commitEq
  specFacts := uTypeChip_specFacts
  assumptionsLocal := uTypeChip_assumptionsLocal
  routingLocal := uTypeChip_routingLocal
  readinessLocal := uTypeChip_readinessLocal

/-- **The U-type bundle instance**, assembled by the shared J-type constructor. -/
theorem uTypeChip_groundingContracts :
    ChipGroundingContracts (uTypeChipDescriptor (p := p)) :=
  uTypeChip_jtypeGroundingData.toContracts


end SP1Clean.Soundness
