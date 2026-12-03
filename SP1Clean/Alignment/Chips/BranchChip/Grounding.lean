import SP1Clean.Machine.Grounding.Contracts

/-! # Branch instruction grounding -/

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

/-- Branch commits neither a register nor RAM write. -/
theorem branchChip_commitEq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = branchChipDescriptor (p := p)) :
    (decoded.toChipRow data).view.commit = Trace.CommitEffect.noWrite := by
  chip_subst branchChipDescriptor (p := p)
  rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem branchAssumptions_of_components
    {input : BranchChip.Inputs (ZMod p)} {data : ProverData (ZMod p)}
    (immediate : Word.isU64 input.adapter.op_c_imm)
    (sourceA : Word.isU64
      (#v[input.adapter.op_a_memory.prev_value[0], input.adapter.op_a_memory.prev_value[1],
        input.adapter.op_a_memory.prev_value[2],
        input.adapter.op_a_memory.prev_value[3]] : Word (ZMod p)))
    (sourceB : Word.isU64
      (#v[input.adapter.op_b_memory.prev_value[0], input.adapter.op_b_memory.prev_value[1],
        input.adapter.op_b_memory.prev_value[2],
        input.adapter.op_b_memory.prev_value[3]] : Word (ZMod p)))
    (pc : Word.isU64
      (#v[input.state.pc[0], input.state.pc[1], input.state.pc[2], 0] : Word (ZMod p))) :
    BranchChip.Assumptions input data :=
  ⟨immediate, sourceA, sourceB, pc⟩

/-- Branch's immediate, both source words, and PC assumptions come respectively from the committed
Program row, exact immutable-reader pulls, and the Program-row limb bounds. -/
theorem branchChip_assumptionsLocal :
    ChipAssumptionsLocalContract (branchChipDescriptor (p := p)) := by
  intro proverData decoded hchip staticInputs real program decode memory
  have operands := immutableItypeOperandWords_isU64_of_shape
    branchChip_immutableItypeMemoryInteractionShape decoded proverData hchip real memory
  have immCOne :=
    branchChip_immutableItypeMemoryInteractionShape.imm_c_eq_one decoded proverData hchip
  have immediate : Word.isU64 (decoded.toChipRow proverData).view.adapter.op_c := by
    apply decode.immediate_words_isU64.2
    simpa only [programAccess, ProgramAccess.toRow] using immCOne
  have programSpec := staticInputs.programRowSpec real
  have pcWord : Word.isU64
      (#v[(decoded.toChipRow proverData).view.state.pc[0],
        (decoded.toChipRow proverData).view.state.pc[1],
        (decoded.toChipRow proverData).view.state.pc[2], 0] : Word (ZMod p)) :=
    Word.isU64_of_cases programSpec.2.1 programSpec.2.2.1 programSpec.2.2.2.1 (by simp)
  chip_subst branchChipDescriptor (p := p)
  let env := Environment.fromArray physical proverData
  have inputEq : Eval.eval env (varFromOffset BranchChip.Inputs 0) =
      (({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput env) :=
    eval_varFromOffset_valueFromOffset BranchChip.Inputs 0 env
  obtain ⟨sourceA, sourceB⟩ := operands
  have sourceARaw : Word.isU64
      (({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput
        env).adapter.op_a_memory.prev_value := by
    simpa only [DecodedInstructionRow.toChipRow, branchViewOf_decodeRow,
      branchViewOf_adapter, inputEq, Circuits.Types.ITypeReader.toAdapterView, env] using sourceA
  have sourceAInput : Word.isU64
      (#v[(({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_a_memory.prev_value[0],
        (({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_a_memory.prev_value[1],
        (({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_a_memory.prev_value[2],
        (({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_a_memory.prev_value[3]] : Word (ZMod p)) := by
    rw [wordFour_eta]
    exact sourceARaw
  have sourceBRaw : Word.isU64
      (({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput
        env).adapter.op_b_memory.prev_value := by
    simpa only [DecodedInstructionRow.toChipRow, branchViewOf_decodeRow,
      branchViewOf_adapter, inputEq, Circuits.Types.ITypeReader.toAdapterView, env] using sourceB
  have sourceBInput : Word.isU64
      (#v[(({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_b_memory.prev_value[0],
        (({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_b_memory.prev_value[1],
        (({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_b_memory.prev_value[2],
        (({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_b_memory.prev_value[3]] : Word (ZMod p)) := by
    rw [wordFour_eta]
    exact sourceBRaw
  have immediateInput : Word.isU64
      (({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput
        env).adapter.op_c_imm := by
    simpa only [DecodedInstructionRow.toChipRow, branchViewOf_decodeRow,
      branchViewOf_adapter, inputEq, Circuits.Types.ITypeReader.toAdapterView, env] using immediate
  have pcInput : Word.isU64
      (#v[(({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput env).state.pc[0],
        (({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput env).state.pc[1],
        (({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput env).state.pc[2],
        0] : Word (ZMod p)) := by
    simpa only [DecodedInstructionRow.toChipRow, branchViewOf_decodeRow,
      branchViewOf_state, inputEq, env] using pcWord
  have concrete : BranchChip.Assumptions
      (({ circuit := BranchChip.circuit (p := p), Assumptions := (BranchChip.circuit (p := p)).Assumptions, generation := BranchChip.generation } : Component (ZMod p)).rowInput env) proverData :=
    branchAssumptions_of_components immediateInput sourceAInput sourceBInput pcInput
  exact (branchChipDescriptor_assumptions_iff proverData physical).mpr concrete

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem branchChip_assumptions :
    ChipAssumptionsContract (branchChipDescriptor (p := p)) := by
  intro witness constraints balanced decoded hchip member
  exact branchChip_assumptionsLocal witness.data decoded hchip
    (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Branch accepts any source-A register, including x0. -/
theorem branchChip_routingLocal : ∀ (proverData : ProverData (ZMod p)) (decoded : DecodedInstructionRow p),
    decoded.chip = branchChipDescriptor (p := p) →
      decoded.chip.table.operations.ConstraintsHold (decoded.environment proverData) →
      (decoded.toChipRow proverData).is_real = 1 →
      ∀ program : GuestProgram,
        decodedInROM program (programAccess (decoded.toChipRow proverData).view).toRow →
          RdGuardFact (branchChipDescriptor (p := p))
            (decoded.toChipRow proverData).view := by
  intros
  trivial

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem branchChip_routing : ∀ (witness : EnsembleWitness (sp1Ensemble (p := p))),
    witness.Constraints →
    ∀ decoded : DecodedInstructionRow p, decoded.chip = branchChipDescriptor (p := p) →
      decoded ∈ decodedInstructionRows (p := p) witness.tables →
      (decoded.toChipRow witness.data).is_real = 1 →
      ∀ program : GuestProgram,
        decodedInROM program (programAccess (decoded.toChipRow witness.data).view).toRow →
          RdGuardFact (branchChipDescriptor (p := p))
            (decoded.toChipRow witness.data).view := by
  intro witness constraints decoded hchip member real program decode
  exact branchChip_routingLocal witness.data decoded hchip
    (decodedInstructionRow_constraints witness constraints decoded member) real program decode

/-- Branch readiness is exactly the grounded source-A binding; opcode one-hotness is now an honest
conjunct of the whole-chip semantic `Spec`. -/
theorem branchChip_readinessLocal :
    ChipReadinessLocalContract (branchChipDescriptor (p := p)) := by
  intro proverData decoded hchip staticInputs real guard program decode
    openInputs state operands sourceA _pulls
  chip_subst branchChipDescriptor (p := p)
  exact sourceA

/-- Legacy witness-facing specialization of the component-local contract. -/
theorem branchChip_readiness :
    ChipReadinessContract (branchChipDescriptor (p := p)) := by
  intro witness constraints balanced decoded hchip member
  exact branchChip_readinessLocal witness.data decoded hchip
    (decodedRowStaticInputs_of_witness witness constraints balanced decoded member)

/-- Branch's residue for the immutable I-type constructor. -/
theorem branchChip_immutableITypeGroundingData :
    ImmutableITypeChipGroundingData (branchChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := branchChip_immutableItypeMemoryInteractionShape
  viewClockBounds := branchChip_viewClockBounds
  timestampBounds := branchChip_activeTimestampBounds
  commit_eq := branchChip_commitEq
  assumptionsLocal := branchChip_assumptionsLocal
  routingLocal := branchChip_routingLocal
  readinessLocal := branchChip_readinessLocal

/-- **The Branch bundle instance**, assembled by the immutable I-type constructor. -/
theorem branchChip_groundingContracts :
    ChipGroundingContracts (branchChipDescriptor (p := p)) :=
  branchChip_immutableITypeGroundingData.toContracts


end SP1Clean.Soundness
