module

public import SP1Clean.Machine.Grounding.Contracts

/-! # AluX0 instruction grounding -/

public section

open LeanRV64D

namespace SP1Clean.Soundness

open Sail LeanRV64D LeanRV64D.Functions
open Air.Flat Circuit
open SP1Clean.Soundness.TimedGrounding
open SP1Clean.Semantics
open SP1Clean.Channels (StateMsg MemoryMsg)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

variable [Fact (2 ^ 25 < p)]

/-- AluX0's residue for the immutable immediate-capable ALU constructor. -/
theorem aluX0Chip_immutableALUTypeGroundingData :
    ImmutableALUTypeChipGroundingData (aluX0ChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := aluX0Chip_immutableALUTypeMemoryInteractionShape
  viewClockBounds := aluX0Chip_viewClockBounds
  timestampBounds := aluX0Chip_activeTimestampBounds
  commit_eq := by chip_field_rfl aluX0ChipDescriptor (p := p)
  assumptionsLocal := by
    intro proverData decoded hchip staticInputs real program decode memory
    chip_subst aluX0ChipDescriptor (p := p)
    trivial
  routingLocal := by
    intro proverData decoded hchip rowConstraints real program decode
    chip_subst aluX0ChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input : Var AluX0Chip.Inputs (ZMod p) :=
      varFromOffset AluX0Chip.Inputs 0
    let offset := size AluX0Chip.Inputs
    have mainConstraints : ((AluX0Chip.main input).operations offset).ConstraintsHold env :=
      (Component.constraintsHold_iff env).mp rowConstraints
    have inputReal : (Eval.eval env input).is_real = 1 := by
      change ((aluX0ChipDescriptor (p := p)).decodeRow proverData physical).view.is_real = 1
        at real
      rw [aluX0ViewOf_decodeRow, aluX0ViewOf_isReal] at real
      exact real
    have inputFlag := AluX0Chip.opA0_eq_one_of_constraints
      input offset env mainConstraints inputReal
    have viewFlag :
        (aluX0ViewOf env).adapter.op_a_0 = 1 := by
      rw [aluX0ViewOf_adapter]
      exact inputFlag
    apply decode.op_a_eq_zero_of_op_a_0_eq_one
    simpa only [programAccess, ProgramAccess.toRow,
      DecodedInstructionRow.toChipRow, aluX0ViewOf_decodeRow, env] using viewFlag
  readinessLocal := by
    intro proverData decoded hchip staticInputs real guard program decode
      openInputs state _operands _sourceA _pulls
    have programSpec := staticInputs.programRowSpec real
    have chipSpec := staticInputs.chipSpec openInputs
    chip_subst aluX0ChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    have decodedSpec :
        ((aluX0ChipDescriptor (p := p)).decodeRow proverData physical).chipSpec
          proverData := by
      change
        ((aluX0ChipDescriptor (p := p)).decodeRow proverData physical).chipSpec
          proverData at chipSpec
      exact chipSpec
    have circuitSpec :=
      ((aluX0ChipDescriptor (p := p)).decodeRow_chipSpec_iff proverData physical).mp
        decodedSpec
    have concreteSpec : AluX0Chip.Spec
        ((aluX0ChipDescriptor (p := p)).decodeRow proverData physical).inputs
        ((aluX0ChipDescriptor (p := p)).decodeRow proverData physical).cols
        proverData := circuitSpec
    have inputReal :
        (Eval.eval env
          (varFromOffset (F := ZMod p) AluX0Chip.Inputs 0)).is_real = 1 := by
      change ((aluX0ChipDescriptor (p := p)).decodeRow proverData physical).view.is_real = 1
        at real
      rw [aluX0ViewOf_decodeRow, aluX0ViewOf_isReal] at real
      exact real
    have decodedInputReal :
        ((aluX0ChipDescriptor (p := p)).decodeRow proverData physical).inputs.is_real = 1 := by
      simpa only [SupportedChip.decodeRow, aluX0ChipDescriptor_table, AluX0Chip.component, Component.rowInput,
        ← eval_varFromOffset_valueFromOffset, env] using inputReal
    have inputOpcodeBound :=
      concreteSpec.2.2.2.2 decodedInputReal
    have viewOpcodeBound :
        ((aluX0ChipDescriptor (p := p)).decodeRow proverData physical).view.opcode.val < 29 := by
      rw [aluX0ViewOf_decodeRow, aluX0ViewOf_opcode]
      simpa only [SupportedChip.decodeRow, aluX0ChipDescriptor_table, AluX0Chip.component, Component.rowInput,
        ← eval_varFromOffset_valueFromOffset, env] using inputOpcodeBound
    exact ⟨guard, programSpec.2.1, viewOpcodeBound⟩

/-- **The AluX0 bundle instance**, assembled by the immutable ALU constructor. -/
theorem aluX0Chip_groundingContracts :
    ChipGroundingContracts (aluX0ChipDescriptor (p := p)) :=
  aluX0Chip_immutableALUTypeGroundingData.toContracts

end SP1Clean.Soundness
