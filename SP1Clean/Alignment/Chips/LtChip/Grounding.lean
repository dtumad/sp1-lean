import SP1Clean.Machine.Grounding.Contracts

/-! # Lt instruction grounding -/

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

/-- Lt's residue for the shared immediate-capable ALU constructor. -/
theorem ltChip_aluTypeGroundingData :
    ALUTypeChipGroundingData (ltChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := ltChip_aluTypeMemoryInteractionShape.constrained
  viewClockBounds := ltChip_viewClockBounds
  timestampBounds := ltChip_activeTimestampBounds
  commit_eq := by chip_field_rfl ltChipDescriptor (p := p)
  imm_b_eq := by chip_field_rfl ltChipDescriptor (p := p)
  assumptionsLocal := by
    intro proverData decoded hchip staticInputs real program decode memory
    have rowConstraints := staticInputs.constraints
    have operands := aluTypeOperandWords_isU64_of_shape
      ltChip_aluTypeMemoryInteractionShape.constrained decoded proverData hchip
        rowConstraints real memory
    have opCU64 : Word.isU64
        (decoded.toChipRow proverData).view.adapter.op_c_memory.prev_value := by
      rcases ltChip_immBinary decoded proverData decode with register | immediate
      · exact operands.2 register
      · have binding := ltChip_opCBinding_of_constraints decoded proverData hchip
          rowConstraints immediate
        rw [binding]
        exact ltChip_immediate_isU64 decoded proverData decode immediate
    chip_subst ltChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    change Word.isU64
        (({ circuit := LtChip.circuit (p := p), Assumptions := (LtChip.circuit (p := p)).Assumptions, generation := LtChip.generation } : Component (ZMod p)).rowInput
          env).adapter.op_b_memory.prev_value ∧
      Word.isU64 (({ circuit := LtChip.circuit (p := p), Assumptions := (LtChip.circuit (p := p)).Assumptions, generation := LtChip.generation } : Component (ZMod p)).rowInput
        env).adapter.op_c_memory.prev_value
    rw [LtChip.inputOutputAdapter env]
    simpa only [LtChip.Inputs.op_b_val, LtChip.Inputs.op_c_val,
      DecodedInstructionRow.toChipRow, ltViewOf_decodeRow, ltViewOf, LtChip.physicalView,
      LtChip.rowView, Circuits.Types.ALUTypeReader.toAdapterView, env] using ⟨operands.1, opCU64⟩
  routingLocal := by
    chip_routing_rowViewOpA0 LtChip.rowViewOpA0_eq_zero_of_constraints,
      ltChipDescriptor (p := p)
  readinessLocal := by
    intro proverData decoded hchip staticInputs real guard program decode
      _openInputs state _operands _sourceA _pulls
    have rowConstraints := staticInputs.constraints
    have programSpec := staticInputs.programRowSpec real
    have immBinary := ltChip_immBinary decoded proverData decode
    have binding := fun immediate => ltChip_opCBinding_of_constraints decoded proverData hchip
      rowConstraints immediate
    chip_subst ltChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    have active := LtChip.rowViewSelectorActive_of_constraints env rowConstraints real
    exact ⟨LtChip.inputOutputAdapter env, programSpec.2.1, immBinary, active, guard, binding⟩

/-- **The Lt bundle instance**, assembled by the shared ALU-type constructor. -/
theorem ltChip_groundingContracts :
    ChipGroundingContracts (ltChipDescriptor (p := p)) :=
  ltChip_aluTypeGroundingData.toContracts


end SP1Clean.Soundness
