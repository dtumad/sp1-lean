import SP1Clean.Machine.Grounding.Contracts

/-! # DivRem instruction grounding -/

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

local instance divRemContractFieldBound : Fact (2 ^ 24 < p) :=
  ⟨by have := Fact.out (p := 2 ^ 25 < p); omega⟩

/-- DivRem's chip-specific residue for the common R-type grounding constructor.  Its two operand
range assumptions are recovered from the active source pulls and the finished Memory channel. -/
theorem divRemChip_rtypeGroundingData :
    RTypeChipGroundingData (divRemChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := divRemChip_rtypeMemoryInteractionShape
  viewClockBounds := divRemChip_viewClockBounds
  timestampBounds := divRemChip_activeTimestampBounds
  commit_eq := by chip_field_rfl divRemChipDescriptor (p := p)
  imm_b_eq := by chip_field_rfl divRemChipDescriptor (p := p)
  imm_c_eq := by chip_field_rfl divRemChipDescriptor (p := p)
  assumptionsLocal := by
    intro proverData decoded hchip staticInputs real program decode memory
    have operands := rtypeOperandWords_isU64_of_shape divRemChip_rtypeMemoryInteractionShape
      decoded proverData hchip real memory
    chip_subst divRemChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    have adapter := DivRemChip.inputOutputAdapter env
    change Word.isU64
        (({ circuit := DivRemChip.circuit (p := p), Assumptions := (DivRemChip.circuit (p := p)).Assumptions, generation := DivRemChip.generation } : Component (ZMod p)).rowInput env).adapter.op_b_memory.prev_value ∧
      Word.isU64
        (({ circuit := DivRemChip.circuit (p := p), Assumptions := (DivRemChip.circuit (p := p)).Assumptions, generation := DivRemChip.generation } : Component (ZMod p)).rowInput env).adapter.op_c_memory.prev_value
    rw [adapter]
    simpa only [env, DecodedInstructionRow.toChipRow, divRemViewOf_decodeRow, divRemViewOf,
      DivRemChip.rowView, Circuits.Types.RTypeReader.toAdapterView] using operands
  routingLocal := by
    chip_routing_rowViewOpA0 DivRemChip.rowViewOpA0_eq_zero_of_constraints,
      divRemChipDescriptor (p := p)
  readinessLocal := by
    intro proverData decoded hchip staticInputs real guard program decode
      _openInputs state _operands _sourceA _pulls
    chip_subst divRemChipDescriptor (p := p)
    exact ⟨DivRemChip.inputOutputAdapter (Environment.fromArray physical proverData), guard⟩

/-- **The DivRem bundle instance**, assembled by the shared R-type constructor. -/
theorem divRemChip_groundingContracts :
    ChipGroundingContracts (divRemChipDescriptor (p := p)) :=
  divRemChip_rtypeGroundingData.toContracts


end SP1Clean.Soundness
