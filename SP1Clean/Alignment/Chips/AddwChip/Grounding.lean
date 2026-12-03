import SP1Clean.Machine.Grounding.Contracts

/-! # Addw instruction grounding -/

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

/-- Addw's residue for the shared immediate-capable ALU constructor. -/
theorem addwChip_aluTypeGroundingData :
    ALUTypeChipGroundingData (addwChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := addwChip_aluTypeMemoryInteractionShape.constrained
  viewClockBounds := addwChip_viewClockBounds
  timestampBounds := addwChip_activeTimestampBounds
  commit_eq := by chip_field_rfl addwChipDescriptor (p := p)
  imm_b_eq := by chip_field_rfl addwChipDescriptor (p := p)
  assumptionsLocal := by
    intro proverData decoded hchip staticInputs real program decode memory
    have rowConstraints := staticInputs.constraints
    have operands := aluTypeOperandWords_isU64_of_shape
      addwChip_aluTypeMemoryInteractionShape.constrained decoded proverData hchip
        rowConstraints real memory
    have opCU64 : Word.isU64
        (decoded.toChipRow proverData).view.adapter.op_c_memory.prev_value := by
      rcases addwChip_immBinary decoded proverData decode with register | immediate
      · exact operands.2 register
      · have binding := addwChip_opCBinding_of_constraints decoded proverData hchip
          rowConstraints immediate
        rw [binding]
        exact addwChip_immediate_isU64 decoded proverData decode immediate
    chip_subst addwChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    change Word.isU64
      (({ circuit := AddwChip.circuit (p := p), Assumptions := (AddwChip.circuit (p := p)).Assumptions, generation := AddwChip.generation } : Component (ZMod p)).rowInput env).adapter.op_c_memory.prev_value
    rw [AddwChip.inputOutputAdapter env]
    simpa only [DecodedInstructionRow.toChipRow, addwViewOf_decodeRow, addwViewOf,
      AddwChip.rowView, Circuits.Types.ALUTypeReader.toAdapterView, env] using opCU64
  routingLocal := by
    intro proverData decoded hchip rowConstraints real program decode
    chip_subst addwChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input : Var AddwChip.Inputs (ZMod p) := varFromOffset AddwChip.Inputs 0
    let offset := size AddwChip.Inputs
    have mainConstraints : Operations.ConstraintsHold env
        ((AddwChip.main input).operations offset) :=
      (Component.constraintsHold_iff env).mp rowConstraints
    have inputFlag := AddwChip.eval_inputOpA0_eq_zero_of_mainConstraints
      input offset env mainConstraints
    have viewFlag : (addwViewOf env).adapter.op_a_0 = 0 := by
      rw [addwViewOf_opA0]
      exact inputFlag
    have decodedFlag :
        ((addwChipDescriptor (p := p)).decodeRow proverData physical).view.adapter.op_a_0 = 0 := by
      rw [addwViewOf_decodeRow]
      exact viewFlag
    exact decode.op_a_ne_zero_of_op_a_0_eq_zero decodedFlag
  readinessLocal := by
    intro proverData decoded hchip staticInputs real guard program decode
      _openInputs state _operands _sourceA _pulls
    have rowConstraints := staticInputs.constraints
    have programSpec := staticInputs.programRowSpec real
    have immBinary := addwChip_immBinary decoded proverData decode
    have binding := fun immediate => addwChip_opCBinding_of_constraints decoded proverData hchip
      rowConstraints immediate
    chip_subst addwChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    exact ⟨AddwChip.inputOutputAdapter env, programSpec.2.1, immBinary, binding, guard⟩

/-- **The Addw bundle instance**, assembled by the shared ALU-type constructor. -/
theorem addwChip_groundingContracts :
    ChipGroundingContracts (addwChipDescriptor (p := p)) :=
  addwChip_aluTypeGroundingData.toContracts


end SP1Clean.Soundness
