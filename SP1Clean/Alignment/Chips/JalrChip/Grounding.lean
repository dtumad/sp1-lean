import SP1Clean.Machine.Grounding.Contracts

/-! # Jalr instruction grounding -/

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

/-- JALR records its conditional destination effect exactly. -/
theorem jalrChip_commitEq (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = jalrChipDescriptor (p := p)) :
    (decoded.toChipRow data).view.commit =
      Trace.CommitEffect.destination (decoded.toChipRow data).view.adapter.op_a_0 := by
  chip_subst jalrChipDescriptor (p := p)
  rfl

/-- The folded JALR chip `Spec` exposes the mutable I-type reader's destination selector and x0
zeroing facts. -/
theorem jalrChip_specFacts (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = jalrChipDescriptor (p := p))
    (real : (decoded.toChipRow data).view.is_real = 1)
    (spec : (decoded.toChipRow data).chipSpec data) :
    ((decoded.toChipRow data).view.adapter.op_a_0 = 0 ∨
      (decoded.toChipRow data).view.adapter.op_a_0 = 1) ∧
    ((decoded.toChipRow data).view.adapter.op_a_0 = 1 →
      Word.toBitVec64 (decoded.toChipRow data).view.rdWrite = 0) := by
  chip_subst jalrChipDescriptor (p := p)
  let env := Environment.fromArray physical data
  change JalrChip.Spec
    (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput env)
    (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowOutput env) data at spec
  have realInput :
      (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput env).is_real = 1 := by
    change ((jalrChipDescriptor (p := p)).decodeRow data physical).view.is_real = 1 at real
    rw [jalrViewOf_decodeRow] at real
    simpa only [jalrViewOf, JalrChip.rowView] using real
  let readerInput : Readers.ITypeReader.Inputs (ZMod p) :=
    { cols := (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowOutput env).adapter
      is_real := (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput env).is_real
      is_trusted := (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput env).is_real
      clk_high := (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowOutput
        env).state.clk_high
      clk_low := (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowOutput
          env).state.clk_0_16 +
        (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowOutput
          env).state.clk_16_24 * 65536
      pc := (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowOutput env).state.pc
      opcode := 47
      wv0 := (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowOutput
        env).op_a_operation.value[0]
      wv1 := (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowOutput
        env).op_a_operation.value[1]
      wv2 := (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowOutput
        env).op_a_operation.value[2]
      wv3 := (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowOutput
        env).op_a_operation.value[3] }
  have reader : Readers.ITypeReader.Spec readerInput := by
    simpa only [readerInput] using spec.1
  have trusted : readerInput.is_trusted = 1 := by
    simpa only [readerInput] using realInput
  have facts :
      (readerInput.cols.op_a_0 = 0 ∨ readerInput.cols.op_a_0 = 1) ∧
      (readerInput.cols.op_a_0 = 1 →
        Word.toBitVec64
          (#v[readerInput.wv0, readerInput.wv1, readerInput.wv2, readerInput.wv3] :
            Word (ZMod p)) = 0) :=
    ⟨Readers.ITypeReader.opA0_binary_of_spec readerInput reader trusted,
      itypeWrite_zero_of_spec readerInput reader⟩
  change
    (((jalrChipDescriptor (p := p)).decodeRow data physical).view.adapter.op_a_0 = 0 ∨
      ((jalrChipDescriptor (p := p)).decodeRow data physical).view.adapter.op_a_0 = 1) ∧
    (((jalrChipDescriptor (p := p)).decodeRow data physical).view.adapter.op_a_0 = 1 →
      Word.toBitVec64
        ((jalrChipDescriptor (p := p)).decodeRow data physical).view.rdWrite = 0)
  rw [jalrViewOf_decodeRow]
  simp only [jalrViewOf, JalrChip.rowView, Circuits.Types.ITypeReader.toAdapterView]
  simpa only [env, readerInput, wordFour_eta] using facts

omit [Fact (2 ^ 25 < p)] in
private theorem jalrAssumptions_of_components
    {input : JalrChip.Inputs (ZMod p)} {data : ProverData (ZMod p)}
    (immediate : Word.isU64 input.adapter.op_c_imm)
    (source : Word.isU64
      (#v[input.adapter.op_b_memory.prev_value[0], input.adapter.op_b_memory.prev_value[1],
        input.adapter.op_b_memory.prev_value[2],
        input.adapter.op_b_memory.prev_value[3]] : Word (ZMod p)))
    (pc : Word.isU64
      (#v[input.state.pc[0], input.state.pc[1], input.state.pc[2], 0] : Word (ZMod p))) :
    JalrChip.Assumptions input data :=
  ⟨immediate, source, pc⟩

/-- JALR's immediate, source word, and PC assumptions are grounded by the committed
Program row and the exact source-B Memory pull. -/
theorem jalrChip_assumptionsLocal :
    ChipAssumptionsLocalContract (jalrChipDescriptor (p := p)) := by
  intro proverData decoded hchip staticInputs real program decode memory
  have sourceU64 := itypeOperandB_isU64_of_shape
    jalrChip_itypeMemoryInteractionShape decoded proverData hchip real memory
  have immCOne :=
    jalrChip_itypeMemoryInteractionShape.imm_c_eq_one decoded proverData hchip
  have immediate : Word.isU64 (decoded.toChipRow proverData).view.adapter.op_c := by
    apply decode.immediate_words_isU64.2
    simpa only [programAccess, ProgramAccess.toRow] using immCOne
  have programSpec := staticInputs.programRowSpec real
  have pcWord : Word.isU64
      (#v[(decoded.toChipRow proverData).view.state.pc[0],
        (decoded.toChipRow proverData).view.state.pc[1],
        (decoded.toChipRow proverData).view.state.pc[2], 0] : Word (ZMod p)) :=
    Word.isU64_of_cases programSpec.2.1 programSpec.2.2.1 programSpec.2.2.2.1 (by simp)
  chip_subst jalrChipDescriptor (p := p)
  let env := Environment.fromArray physical proverData
  have inputEq : Eval.eval env (varFromOffset JalrChip.Inputs 0) =
      (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput env) :=
    eval_varFromOffset_valueFromOffset JalrChip.Inputs 0 env
  have sourceRaw : Word.isU64
      (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput
        env).adapter.op_b_memory.prev_value := by
    simpa only [DecodedInstructionRow.toChipRow, jalrViewOf_decodeRow,
      jalrViewOf_adapter, inputEq, Circuits.Types.ITypeReader.toAdapterView, env] using sourceU64
  have sourceInput : Word.isU64
      (#v[(({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_b_memory.prev_value[0],
        (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_b_memory.prev_value[1],
        (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_b_memory.prev_value[2],
        (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_b_memory.prev_value[3]] : Word (ZMod p)) := by
    rw [wordFour_eta]
    exact sourceRaw
  have immediateInput : Word.isU64
      (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput
        env).adapter.op_c_imm := by
    simpa only [DecodedInstructionRow.toChipRow, jalrViewOf_decodeRow,
      jalrViewOf_adapter, inputEq, Circuits.Types.ITypeReader.toAdapterView, env] using immediate
  have pcInput : Word.isU64
      (#v[(({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput env).state.pc[0],
        (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput env).state.pc[1],
        (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput env).state.pc[2],
        0] : Word (ZMod p)) := by
    simpa only [DecodedInstructionRow.toChipRow, jalrViewOf_decodeRow,
      jalrViewOf_state, inputEq, env] using pcWord
  have concrete : JalrChip.Assumptions
      (({ circuit := JalrChip.circuit (p := p), Assumptions := (JalrChip.circuit (p := p)).Assumptions, generation := JalrChip.generation } : Component (ZMod p)).rowInput env) proverData :=
    jalrAssumptions_of_components immediateInput sourceInput pcInput
  exact (jalrChipDescriptor_assumptions_iff proverData physical).mpr concrete

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem jalrChip_assumptions :
    ChipAssumptionsContract (jalrChipDescriptor (p := p)) := by
  intro witness constraints balanced decoded hchip member
  exact jalrChip_assumptionsLocal witness.data decoded hchip
    (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- JALR's source register is committed as a register operand. -/
theorem jalrChip_immBEq (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = jalrChipDescriptor (p := p)) :
    (programAccess (decoded.toChipRow data).view).toRow.imm_b = 0 := by
  chip_subst jalrChipDescriptor (p := p)
  rfl

/-- JALR accepts both destination branches. -/
theorem jalrChip_routingLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = jalrChipDescriptor (p := p) →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ program : GuestProgram,
        decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
          RdGuardFact (jalrChipDescriptor (p := p))
            (decoded.toChipRow proverData).view := by
  intros
  trivial

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem jalrChip_routing : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = jalrChipDescriptor (p := p) →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ program : GuestProgram,
        decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
          RdGuardFact (jalrChipDescriptor (p := p))
            (decoded.toChipRow witness.data).view := by
  intro witness constraints decoded hchip member real program decode
  exact jalrChip_routingLocal witness.data decoded hchip
    (decodedInstructionRow_constraints witness constraints decoded member) real program decode

/-- JALR has no residual `advanceReady` condition beyond the facts already in its `Spec`. -/
theorem jalrChip_readinessLocal :
    ChipReadinessLocalContract (jalrChipDescriptor (p := p)) := by
  intro proverData decoded hchip staticInputs real guard program decode
    openInputs state operands sourceA _pulls
  chip_subst jalrChipDescriptor (p := p)
  exact True.intro

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem jalrChip_readiness :
    ChipReadinessContract (jalrChipDescriptor (p := p)) := by
  intro witness constraints balanced decoded hchip member
  exact jalrChip_readinessLocal witness.data decoded hchip
    (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- JALR's residue for the conditional-destination I-type constructor. -/
theorem jalrChip_conditionalITypeGroundingData :
    ConditionalITypeChipGroundingData (jalrChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := jalrChip_itypeMemoryInteractionShape
  viewClockBounds := jalrChip_viewClockBounds
  timestampBounds := jalrChip_activeTimestampBounds
  commit_eq := jalrChip_commitEq
  imm_b_eq := jalrChip_immBEq
  specFacts := jalrChip_specFacts
  assumptionsLocal := jalrChip_assumptionsLocal
  routingLocal := jalrChip_routingLocal
  readinessLocal := jalrChip_readinessLocal

/-- **The JALR bundle instance**, assembled by the conditional I-type constructor. -/
theorem jalrChip_groundingContracts :
    ChipGroundingContracts (jalrChipDescriptor (p := p)) :=
  jalrChip_conditionalITypeGroundingData.toContracts


end SP1Clean.Soundness
