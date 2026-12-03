import SP1Clean.Machine.Grounding.Contracts
import SP1Clean.Alignment.Chips.MulChip.Contracts

/-! # Mul instruction grounding -/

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

local instance mulContractFieldBound : Fact (2 ^ 24 < p) :=
  ⟨by have := Fact.out (p := 2 ^ 25 < p); omega⟩

/-- MUL's chip-specific residue for the common R-type grounding constructor.  Its additional
five-way readiness fact is derived from the seven chip-owned physical control assertions. -/
theorem mulChip_rtypeGroundingData :
    RTypeChipGroundingData (mulChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := mulChip_rtypeMemoryInteractionShape
  viewClockBounds := mulChip_viewClockBounds
  timestampBounds := mulChip_activeTimestampBounds
  commit_eq := by chip_field_rfl mulChipDescriptor (p := p)
  imm_b_eq := by chip_field_rfl mulChipDescriptor (p := p)
  imm_c_eq := by chip_field_rfl mulChipDescriptor (p := p)
  assumptionsLocal := by
    intro proverData decoded hchip staticInputs real program decode memory
    chip_subst mulChipDescriptor (p := p)
    exact trivial
  routingLocal := by
    intro proverData decoded hchip rowConstraints real program decode
    chip_subst mulChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input : Var MulChip.Inputs (ZMod p) := varFromOffset MulChip.Inputs 0
    let offset := size MulChip.Inputs
    have shallow := shallowConstraints_of_componentConstraints
      (MulChip.circuit (p := p)) env rowConstraints
    have inputFlag := MulChip.eval_opA0_eq_zero_of_shallowConstraints input offset env shallow
    have outputEq : Eval.eval env ((MulChip.circuit (p := p)).output input offset) =
        ({ circuit := MulChip.circuit (p := p), Assumptions := (MulChip.circuit (p := p)).Assumptions, generation := MulChip.generation } : Component (ZMod p)).rowOutput env := by
      simp only [input, offset, Component.rowOutput, circuit_norm]
    have flagZero : (MulChip.rowView
        (({ circuit := MulChip.circuit (p := p), Assumptions := (MulChip.circuit (p := p)).Assumptions, generation := MulChip.generation } : Component (ZMod p)).rowInput env)
        (({ circuit := MulChip.circuit (p := p), Assumptions := (MulChip.circuit (p := p)).Assumptions, generation := MulChip.generation } : Component (ZMod p)).rowOutput env)).adapter.op_a_0 = 0 := by
      change (({ circuit := MulChip.circuit (p := p), Assumptions := (MulChip.circuit (p := p)).Assumptions, generation := MulChip.generation } : Component (ZMod p)).rowOutput env).adapter.op_a_0 = 0
      rw [← outputEq, ← MulChip.eval_output_adapter input offset env]
      rw [MulChip.eval_inputs, Readers.RTypeReader.eval_opA0]
      exact inputFlag
    exact decode.op_a_ne_zero_of_op_a_0_eq_zero flagZero
  readinessLocal := by
    intro proverData decoded hchip staticInputs real guard program decode
      _openInputs state _operands _sourceA _pulls
    have realView : (decoded.toChipRow proverData).view.is_real = 1 := real
    have rowConstraints := staticInputs.constraints
    chip_subst mulChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input : Var MulChip.Inputs (ZMod p) := varFromOffset MulChip.Inputs 0
    let offset := size MulChip.Inputs
    have shallow := shallowConstraints_of_componentConstraints
      (MulChip.circuit (p := p)) env rowConstraints
    have inputEq : Eval.eval env input =
        ({ circuit := MulChip.circuit (p := p), Assumptions := (MulChip.circuit (p := p)).Assumptions, generation := MulChip.generation } : Component (ZMod p)).rowInput env :=
      eval_varFromOffset_valueFromOffset MulChip.Inputs 0 env
    have outputEq : Eval.eval env ((MulChip.circuit (p := p)).output input offset) =
        ({ circuit := MulChip.circuit (p := p), Assumptions := (MulChip.circuit (p := p)).Assumptions, generation := MulChip.generation } : Component (ZMod p)).rowOutput env := by
      simp only [input, offset, Component.rowOutput, circuit_norm]
    have adapter := MulChip.eval_output_adapter input offset env
    rw [inputEq, outputEq] at adapter
    have realInput : Expression.eval env input.is_real = 1 := by
      change ((mulChipDescriptor (p := p)).decodeRow proverData physical).view.is_real = 1 at realView
      rw [mulViewOf_decodeRow, mulViewOf_isReal, ← inputEq,
        ProvableStruct.eval_eq_eval, MulChip.eval_isReal] at realView
      exact realView
    have oneHot := MulChip.selectorOneHot_of_shallowConstraints input offset env shallow realInput
    rw [MulChip.eval_selectors, outputEq] at oneHot
    exact ⟨adapter, guard, oneHot⟩

/-- **The MUL bundle instance**, assembled by the shared R-type constructor. -/
theorem mulChip_groundingContracts :
    ChipGroundingContracts (mulChipDescriptor (p := p)) :=
  mulChip_rtypeGroundingData.toContracts


end SP1Clean.Soundness
