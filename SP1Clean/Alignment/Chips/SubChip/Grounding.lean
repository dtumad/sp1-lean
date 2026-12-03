import SP1Clean.Machine.Grounding.Contracts
import SP1Clean.Alignment.Chips.SubChip.Contracts

/-! # Sub instruction grounding -/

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

/-- Sub's chip-specific residue for the common R-type grounding constructor. -/
theorem subChip_rtypeGroundingData :
    RTypeChipGroundingData (subChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := subChip_rtypeMemoryInteractionShape
  viewClockBounds := subChip_viewClockBounds
  timestampBounds := subChip_activeTimestampBounds
  commit_eq := by chip_field_rfl subChipDescriptor (p := p)
  imm_b_eq := by chip_field_rfl subChipDescriptor (p := p)
  imm_c_eq := by chip_field_rfl subChipDescriptor (p := p)
  assumptionsLocal := by
    intro proverData decoded hchip staticInputs real program decode memory
    chip_subst subChipDescriptor (p := p)
    exact trivial
  routingLocal := by
    chip_routing_rowViewOpA0 SubChip.rowViewOpA0_eq_zero_of_constraints,
      subChipDescriptor (p := p)
  readinessLocal := by
    intro proverData decoded hchip staticInputs real guard program decode
      _openInputs state _operands _sourceA _pulls
    chip_subst subChipDescriptor (p := p)
    exact ⟨SubChip.inputOutputAdapter (Environment.fromArray physical proverData), guard⟩

/-- **The Sub bundle instance**, assembled by the shared R-type constructor. -/
theorem subChip_groundingContracts :
    ChipGroundingContracts (subChipDescriptor (p := p)) :=
  subChip_rtypeGroundingData.toContracts


end SP1Clean.Soundness
