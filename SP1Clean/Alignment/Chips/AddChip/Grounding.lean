module

public import SP1Clean.Machine.Grounding.Contracts
import SP1Clean.Alignment.Chips.AddChip.Contracts

/-! # Add instruction grounding -/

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

/-- Add's chip-specific residue for the common R-type grounding constructor. -/
theorem addChip_rtypeGroundingData :
    RTypeChipGroundingData (addChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := addChip_rtypeMemoryInteractionShape
  viewClockBounds := addChip_viewClockBounds
  timestampBounds := addChip_activeTimestampBounds
  commit_eq := by chip_field_rfl addChipDescriptor (p := p)
  imm_b_eq := by chip_field_rfl addChipDescriptor (p := p)
  imm_c_eq := by chip_field_rfl addChipDescriptor (p := p)
  assumptionsLocal := by
    intro proverData decoded hchip staticInputs real program decode memory
    chip_subst addChipDescriptor (p := p)
    exact trivial
  routingLocal := by
    chip_routing_rowViewOpA0 AddChip.rowViewOpA0_eq_zero_of_constraints,
      addChipDescriptor (p := p)
  readinessLocal := by
    intro proverData decoded hchip staticInputs real guard program decode
      _openInputs state _operands _sourceA _pulls
    chip_subst addChipDescriptor (p := p)
    exact ⟨AddChip.inputOutputAdapter (Environment.fromArray physical proverData), guard⟩

/-- **The Add bundle instance**, assembled by the shared R-type constructor. -/
theorem addChip_groundingContracts :
    ChipGroundingContracts (addChipDescriptor (p := p)) :=
  addChip_rtypeGroundingData.toContracts

end SP1Clean.Soundness
