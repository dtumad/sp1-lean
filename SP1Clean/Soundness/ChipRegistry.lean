module

public import SP1Clean.Soundness.SupportedMachine

/-! # Registered instruction chips

The registry projects the same `supportedChips` used by the machine.
Every `ChipKind` carries an `advance` proof. Coverage demonstrates that
opcode dispatch selects exactly this list of chip descriptors.
-/

public section

namespace SP1Clean.Soundness

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-- Every chip with a capstone-integration `ChipKind`. To wire a new chip, extend the neutral
`InstructionChipId` enumeration, define its Sail-adjacent `kind`, and add the corresponding
`supportedChipFor` case; do not add another independent list here. -/
@[expose] def allChipKinds : List (ChipKind p) :=
  (supportedChips (p := p)).map (·.kind)

/-- Regression guard: the wired-chip count is inherited from the complete neutral identity list. -/
theorem allChipKinds_length : (allChipKinds (p := p)).length = 25 := by
  simpa [allChipKinds] using supportedChips_length (p := p)

end SP1Clean.Soundness
