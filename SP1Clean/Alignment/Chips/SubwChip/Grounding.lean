module

public import SP1Clean.Machine.Grounding.Contracts
import SP1Clean.Alignment.Chips.SubwChip.Contracts
public import SP1Clean.Soundness.Grounding.RTypeChips

/-! # Subw instruction grounding -/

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

/-- SUBW's chip-specific residue for the common R-type grounding constructor. -/
theorem subwChip_rtypeGroundingData :
    RTypeChipGroundingData (subwChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := subwChip_rtypeMemoryInteractionShape
  viewClockBounds := subwChip_viewClockBounds
  timestampBounds := subwChip_activeTimestampBounds
  commit_eq := by chip_field_rfl subwChipDescriptor (p := p)
  imm_b_eq := by chip_field_rfl subwChipDescriptor (p := p)
  imm_c_eq := by chip_field_rfl subwChipDescriptor (p := p)
  assumptionsLocal := by
    intro proverData decoded hchip staticInputs real program decode memory
    chip_subst subwChipDescriptor (p := p)
    exact trivial
  routingLocal := by
    chip_routing_rowViewOpA0 SubwChip.rowViewOpA0_eq_zero_of_constraints,
      subwChipDescriptor (p := p)
  readinessLocal := by
    intro proverData decoded hchip staticInputs real guard program decode
      _openInputs state _operands _sourceA _pulls
    chip_subst subwChipDescriptor (p := p)
    exact ⟨SubwChip.inputOutputAdapter (Environment.fromArray physical proverData), guard⟩

/-- **The SUBW bundle instance**, assembled by the shared R-type constructor. -/
theorem subwChip_groundingContracts :
    ChipGroundingContracts (subwChipDescriptor (p := p)) :=
  subwChip_rtypeGroundingData.toContracts

end SP1Clean.Soundness
