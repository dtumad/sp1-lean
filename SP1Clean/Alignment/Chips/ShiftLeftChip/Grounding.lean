import SP1Clean.Machine.Grounding.Contracts

/-! # ShiftLeft instruction grounding -/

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

/-- ShiftLeft's residue for the shared immediate-capable ALU constructor. -/
theorem shiftLeftChip_aluTypeGroundingData :
    ALUTypeChipGroundingData (shiftLeftChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := shiftLeftChip_aluTypeMemoryInteractionShape.constrained
  viewClockBounds := shiftLeftChip_viewClockBounds
  timestampBounds := shiftLeftChip_activeTimestampBounds
  commit_eq := by chip_field_rfl shiftLeftChipDescriptor (p := p)
  imm_b_eq := by chip_field_rfl shiftLeftChipDescriptor (p := p)
  assumptionsLocal := by
    intro proverData decoded hchip staticInputs real program decode memory
    have rowConstraints := staticInputs.constraints
    have operands := aluTypeOperandWords_isU64_of_shape
      shiftLeftChip_aluTypeMemoryInteractionShape.constrained decoded proverData hchip
        rowConstraints real memory
    have opCU64 : Word.isU64
        (decoded.toChipRow proverData).view.adapter.op_c_memory.prev_value := by
      rcases shiftLeftChip_immBinary decoded proverData decode with register | immediate
      · exact operands.2 register
      · have binding := shiftLeftChip_opCBinding_of_constraints decoded proverData hchip
          rowConstraints immediate
        rw [binding]
        exact shiftLeftChip_immediate_isU64 decoded proverData decode immediate
    chip_subst shiftLeftChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    change Word.isU64
        (({ circuit := ShiftLeftChip.circuit (p := p), Assumptions := (ShiftLeftChip.circuit (p := p)).Assumptions, generation := ShiftLeftChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_b_memory.prev_value ∧
      Word.isU64
        (({ circuit := ShiftLeftChip.circuit (p := p), Assumptions := (ShiftLeftChip.circuit (p := p)).Assumptions, generation := ShiftLeftChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_c_memory.prev_value
    rw [ShiftLeftChip.inputOutputAdapter env]
    simpa only [ShiftLeftChip.Inputs.op_b_val, ShiftLeftChip.Inputs.op_c_val,
      DecodedInstructionRow.toChipRow, shiftLeftViewOf_decodeRow, shiftLeftViewOf,
      ShiftLeftChip.physicalView, ShiftLeftChip.rowView,
      Circuits.Types.ALUTypeReader.toAdapterView, env] using ⟨operands.1, opCU64⟩
  routingLocal := by
    chip_routing_rowViewOpA0 ShiftLeftChip.rowViewOpA0_eq_zero_of_constraints,
      shiftLeftChipDescriptor (p := p)
  readinessLocal := by
    intro proverData decoded hchip staticInputs real guard program decode
      _openInputs state _operands _sourceA _pulls
    have rowConstraints := staticInputs.constraints
    have programSpec := staticInputs.programRowSpec real
    have immBinary := shiftLeftChip_immBinary decoded proverData decode
    have binding := fun immediate =>
      shiftLeftChip_opCBinding_of_constraints decoded proverData hchip
        rowConstraints immediate
    chip_subst shiftLeftChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    have active := ShiftLeftChip.rowViewSelectorActive_of_constraints env rowConstraints real
    exact
      ⟨programSpec.2.1, ShiftLeftChip.inputOutputAdapter env, guard,
        immBinary, binding, active⟩

/-- **The ShiftLeft bundle instance**, assembled by the shared ALU-type constructor. -/
theorem shiftLeftChip_groundingContracts :
    ChipGroundingContracts (shiftLeftChipDescriptor (p := p)) :=
  shiftLeftChip_aluTypeGroundingData.toContracts


end SP1Clean.Soundness
