import SP1Clean.Machine.Grounding.Contracts

/-! # ShiftRight instruction grounding -/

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

/-- ShiftRight's residue for the shared immediate-capable ALU constructor. -/
theorem shiftRightChip_aluTypeGroundingData :
    ALUTypeChipGroundingData (shiftRightChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := shiftRightChip_aluTypeMemoryInteractionShape.constrained
  viewClockBounds := shiftRightChip_viewClockBounds
  timestampBounds := shiftRightChip_activeTimestampBounds
  commit_eq := by chip_field_rfl shiftRightChipDescriptor (p := p)
  imm_b_eq := by chip_field_rfl shiftRightChipDescriptor (p := p)
  assumptionsLocal := by
    intro proverData decoded hchip staticInputs real program decode memory
    have rowConstraints := staticInputs.constraints
    have operands := aluTypeOperandWords_isU64_of_shape
      shiftRightChip_aluTypeMemoryInteractionShape.constrained decoded proverData hchip
        rowConstraints real memory
    have opCU64 : Word.isU64
        (decoded.toChipRow proverData).view.adapter.op_c_memory.prev_value := by
      rcases shiftRightChip_immBinary decoded proverData decode with register | immediate
      · exact operands.2 register
      · have binding := shiftRightChip_opCBinding_of_constraints decoded proverData hchip
          rowConstraints immediate
        rw [binding]
        exact shiftRightChip_immediate_isU64 decoded proverData decode immediate
    chip_subst shiftRightChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    change Word.isU64
        (({ circuit := ShiftRightChip.circuit (p := p), Assumptions := (ShiftRightChip.circuit (p := p)).Assumptions, generation := ShiftRightChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_b_memory.prev_value ∧
      Word.isU64
        (({ circuit := ShiftRightChip.circuit (p := p), Assumptions := (ShiftRightChip.circuit (p := p)).Assumptions, generation := ShiftRightChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_c_memory.prev_value
    rw [ShiftRightChip.inputOutputAdapter env]
    simpa only [DecodedInstructionRow.toChipRow, shiftRightViewOf_decodeRow, shiftRightViewOf,
      ShiftRightChip.physicalView, ShiftRightChip.rowView,
      Circuits.Types.ALUTypeReader.toAdapterView, env] using ⟨operands.1, opCU64⟩
  routingLocal := by
    chip_routing_rowViewOpA0 ShiftRightChip.rowViewOpA0_eq_zero_of_constraints,
      shiftRightChipDescriptor (p := p)
  readinessLocal := by
    intro proverData decoded hchip staticInputs real guard program decode
      _openInputs state _operands _sourceA _pulls
    have rowConstraints := staticInputs.constraints
    have programSpec := staticInputs.programRowSpec real
    have immBinary := shiftRightChip_immBinary decoded proverData decode
    have binding := fun immediate =>
      shiftRightChip_opCBinding_of_constraints decoded proverData hchip
        rowConstraints immediate
    chip_subst shiftRightChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    have active := ShiftRightChip.rowViewSelectorActive_of_constraints env rowConstraints real
    exact
      ⟨programSpec.2.1, ShiftRightChip.inputOutputAdapter env, guard,
        immBinary, binding, active⟩

/-- **The ShiftRight bundle instance**, assembled by the shared ALU-type constructor. -/
theorem shiftRightChip_groundingContracts :
    ChipGroundingContracts (shiftRightChipDescriptor (p := p)) :=
  shiftRightChip_aluTypeGroundingData.toContracts


end SP1Clean.Soundness
