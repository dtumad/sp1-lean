import SP1Clean.Machine.Grounding.Contracts

/-! # Bitwise instruction grounding -/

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

/-- Bitwise's residue for the shared immediate-capable ALU constructor. -/
theorem bitwiseChip_aluTypeGroundingData :
    ALUTypeChipGroundingData (bitwiseChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := bitwiseChip_aluTypeMemoryInteractionShape.constrained
  viewClockBounds := bitwiseChip_viewClockBounds
  timestampBounds := bitwiseChip_activeTimestampBounds
  commit_eq := by chip_field_rfl bitwiseChipDescriptor (p := p)
  imm_b_eq := by chip_field_rfl bitwiseChipDescriptor (p := p)
  assumptionsLocal := by
    intro proverData decoded hchip _staticInputs _real _program _decode _memory
    chip_subst bitwiseChipDescriptor (p := p)
    exact trivial
  routingLocal := by
    chip_routing_rowViewOpA0 BitwiseChip.rowViewOpA0_eq_zero_of_constraints,
      bitwiseChipDescriptor (p := p)
  readinessLocal := by
    intro proverData decoded hchip staticInputs real guard program decode
      _openInputs state _operands _sourceA _pulls
    have rowConstraints := staticInputs.constraints
    have programSpec := staticInputs.programRowSpec real
    have immBinary := bitwiseChip_immBinary decoded proverData decode
    have binding := fun immediate => bitwiseChip_opCBinding_of_constraints decoded proverData hchip
      rowConstraints immediate
    chip_subst bitwiseChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    have active := BitwiseChip.rowViewSelectorActive_of_constraints env rowConstraints real
    exact ⟨BitwiseChip.inputOutputAdapter env, programSpec.2.1, immBinary, active, guard, binding⟩

/-- **The Bitwise bundle instance**, assembled by the shared ALU-type constructor. -/
theorem bitwiseChip_groundingContracts :
    ChipGroundingContracts (bitwiseChipDescriptor (p := p)) :=
  bitwiseChip_aluTypeGroundingData.toContracts


end SP1Clean.Soundness
