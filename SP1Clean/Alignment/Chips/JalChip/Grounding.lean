import SP1Clean.Machine.Grounding.Contracts

/-! # Jal instruction grounding -/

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

/-- JAL's row view records its conditional destination effect exactly. -/
theorem jalChip_commitEq (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = jalChipDescriptor (p := p)) :
    (decoded.toChipRow data).view.commit =
      Trace.CommitEffect.destination (decoded.toChipRow data).view.adapter.op_a_0 := by
  chip_subst jalChipDescriptor (p := p)
  rfl

/-- The folded JAL chip `Spec` exposes the J-type reader's destination selector and x0 zeroing. -/
theorem jalChip_specFacts (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = jalChipDescriptor (p := p))
    (real : (decoded.toChipRow data).view.is_real = 1)
    (spec : (decoded.toChipRow data).chipSpec data) :
    ((decoded.toChipRow data).view.adapter.op_a_0 = 0 ∨
      (decoded.toChipRow data).view.adapter.op_a_0 = 1) ∧
    ((decoded.toChipRow data).view.adapter.op_a_0 = 1 →
      Word.toBitVec64 (decoded.toChipRow data).view.rdWrite = 0) := by
  chip_subst jalChipDescriptor (p := p)
  let env := Environment.fromArray physical data
  change JalChip.Spec
    (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowInput env)
    (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowOutput env) data at spec
  have realInput :
      (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowInput env).is_real = 1 := by
    change ((jalChipDescriptor (p := p)).decodeRow data physical).view.is_real = 1 at real
    rw [jalViewOf_decodeRow] at real
    simpa only [jalViewOf, JalChip.rowView] using real
  let readerInput : Readers.JTypeReader.Inputs (ZMod p) :=
    { cols := (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowOutput env).adapter
      is_real := (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowInput env).is_real
      is_trusted := (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowInput env).is_real
      clk_high := (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowOutput
        env).state.clk_high
      clk_low := (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowOutput
          env).state.clk_0_16 +
        (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowOutput
          env).state.clk_16_24 * 65536
      pc := (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowOutput env).state.pc
      opcode := 46
      wv0 := (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowOutput
        env).op_a_operation.value[0]
      wv1 := (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowOutput
        env).op_a_operation.value[1]
      wv2 := (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowOutput
        env).op_a_operation.value[2]
      wv3 := (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowOutput
        env).op_a_operation.value[3] }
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
    (((jalChipDescriptor (p := p)).decodeRow data physical).view.adapter.op_a_0 = 0 ∨
      ((jalChipDescriptor (p := p)).decodeRow data physical).view.adapter.op_a_0 = 1) ∧
    (((jalChipDescriptor (p := p)).decodeRow data physical).view.adapter.op_a_0 = 1 →
      Word.toBitVec64
        ((jalChipDescriptor (p := p)).decodeRow data physical).view.rdWrite = 0)
  rw [jalViewOf_decodeRow]
  simp only [jalViewOf, JalChip.rowView, Circuits.Types.JTypeReader.toAdapterView]
  simpa only [env, readerInput, wordFour_eta] using facts

/-- JAL's three circuit assumptions follow from the committed Program row on an active row. -/
theorem jalChip_assumptionsLocal :
    ChipAssumptionsLocalContract (jalChipDescriptor (p := p)) := by
  intro proverData decoded hchip staticInputs real program decode _memory
  have programSpec := staticInputs.programRowSpec real
  have immBOne := jalChip_jtypeMemoryInteractionShape.imm_b_eq_one decoded proverData hchip
  have immediate : Word.isU64 (decoded.toChipRow proverData).view.adapter.op_b := by
    apply decode.immediate_words_isU64.1
    simpa only [programAccess, ProgramAccess.toRow] using immBOne
  have pcWord : Word.isU64
      (#v[(decoded.toChipRow proverData).view.state.pc[0],
        (decoded.toChipRow proverData).view.state.pc[1],
        (decoded.toChipRow proverData).view.state.pc[2], 0] : Word (ZMod p)) :=
    Word.isU64_of_cases programSpec.2.1 programSpec.2.2.1 programSpec.2.2.2.1 (by simp)
  chip_subst jalChipDescriptor (p := p)
  let env := Environment.fromArray physical proverData
  have inputEq : Eval.eval env (varFromOffset JalChip.Inputs 0) =
      (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowInput env) :=
    eval_varFromOffset_valueFromOffset JalChip.Inputs 0 env
  change Word.isU64 (jalViewOf env).adapter.op_b at immediate
  rw [jalViewOf_adapter, inputEq] at immediate
  change Word.isU64
    (#v[(jalViewOf env).state.pc[0], (jalViewOf env).state.pc[1],
      (jalViewOf env).state.pc[2], 0] : Word (ZMod p)) at pcWord
  rw [jalViewOf_state, inputEq] at pcWord
  have concrete : JalChip.Assumptions
      (({ circuit := JalChip.circuit (p := p), Assumptions := (JalChip.circuit (p := p)).Assumptions, generation := JalChip.generation } : Component (ZMod p)).rowInput env) proverData :=
      ⟨immediate, pcWord⟩
  exact (jalChipDescriptor_assumptions_iff proverData physical).mpr concrete

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem jalChip_assumptions :
    ChipAssumptionsContract (jalChipDescriptor (p := p)) := by
  intro witness constraints balanced decoded hchip member
  exact jalChip_assumptionsLocal witness.data decoded hchip
    (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- JAL accepts either destination branch, so its registry routing guard is vacuous. -/
theorem jalChip_routingLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = jalChipDescriptor (p := p) →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ program : GuestProgram,
        decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
          RdGuardFact (jalChipDescriptor (p := p)) (decoded.toChipRow proverData).view := by
  intros
  trivial

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem jalChip_routing : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = jalChipDescriptor (p := p) →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ program : GuestProgram,
        decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
          RdGuardFact (jalChipDescriptor (p := p)) (decoded.toChipRow witness.data).view := by
  intro witness constraints decoded hchip member real program decode
  exact jalChip_routingLocal witness.data decoded hchip
    (decodedInstructionRow_constraints witness constraints decoded member) real program decode

/-- JAL's explicit high-limb assertion supplies its sole `advanceReady` fact. -/
theorem jalChip_readinessLocal : ChipReadinessLocalContract (jalChipDescriptor (p := p)) := by
  intro proverData decoded hchip staticInputs real guard program decode
    openInputs state operands sourceA _pulls
  have rowConstraints := staticInputs.constraints
  chip_subst jalChipDescriptor (p := p)
  exact JalChip.addValueHigh_eq_zero_of_constraints
    (Environment.fromArray physical proverData) rowConstraints

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem jalChip_readiness : ChipReadinessContract (jalChipDescriptor (p := p)) := by
  intro witness constraints balanced decoded hchip member
  exact jalChip_readinessLocal witness.data decoded hchip
    (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- JAL's chip-specific residue for the destination-only J-type constructor. -/
theorem jalChip_jtypeGroundingData :
    JTypeChipGroundingData (jalChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := jalChip_jtypeMemoryInteractionShape
  viewClockBounds := jalChip_viewClockBounds
  timestampBound := jalChip_activeTimestampBound
  commit_eq := jalChip_commitEq
  specFacts := jalChip_specFacts
  assumptionsLocal := jalChip_assumptionsLocal
  routingLocal := jalChip_routingLocal
  readinessLocal := jalChip_readinessLocal

/-- **The JAL bundle instance**, assembled by the shared J-type constructor. -/
theorem jalChip_groundingContracts :
    ChipGroundingContracts (jalChipDescriptor (p := p)) :=
  jalChip_jtypeGroundingData.toContracts


end SP1Clean.Soundness
