import SP1Clean.Machine.Grounding.Contracts

/-! # Addi instruction grounding -/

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

/-- Addi's chip-specific residue for the common I-type grounding constructor. -/
theorem addiChip_itypeGroundingData :
    ITypeChipGroundingData (addiChipDescriptor (p := p)) where
  migrated := rfl
  memoryShape := addiChip_itypeMemoryInteractionShape
  viewClockBounds := addiChip_viewClockBounds
  timestampBounds := addiChip_activeTimestampBounds
  commit_eq := by chip_field_rfl addiChipDescriptor (p := p)
  imm_b_eq := by chip_field_rfl addiChipDescriptor (p := p)
  assumptionsLocal := by
    intro proverData decoded hchip staticInputs real program decode memory
    have immediate := addiChip_immediate_isU64 decoded proverData hchip decode
    chip_subst addiChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    change Word.isU64
      (({ circuit := AddiChip.circuit (p := p), Assumptions := (AddiChip.circuit (p := p)).Assumptions, generation := AddiChip.generation } : Component (ZMod p)).rowInput env).adapter.op_c_imm
    have inputEq : Eval.eval env (varFromOffset AddiChip.Inputs 0) =
        ({ circuit := AddiChip.circuit (p := p), Assumptions := (AddiChip.circuit (p := p)).Assumptions, generation := AddiChip.generation } : Component (ZMod p)).rowInput env :=
      eval_varFromOffset_valueFromOffset AddiChip.Inputs 0 env
    rw [← inputEq]
    change Word.isU64
      (((addiChipDescriptor (p := p)).decodeRow proverData physical).view.adapter.op_c)
      at immediate
    rw [addiViewOf_decodeRow, addiViewOf_adapter] at immediate
    simpa only [Circuits.Types.ITypeReader.toAdapterView] using immediate
  routingLocal := by
    intro proverData decoded hchip rowConstraints real program decode
    chip_subst addiChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input : Var AddiChip.Inputs (ZMod p) := varFromOffset AddiChip.Inputs 0
    let offset := size AddiChip.Inputs
    have mainConstraints : Operations.ConstraintsHold env
        ((AddiChip.main input).operations offset) :=
      (Component.constraintsHold_iff env).mp rowConstraints
    have inputFlag := AddiChip.eval_inputOpA0_eq_zero_of_mainConstraints
      input offset env mainConstraints
    have viewFlag : (addiViewOf env).adapter.op_a_0 = 0 := by
      rw [addiViewOf_opA0]
      exact inputFlag
    have decodedFlag :
        ((addiChipDescriptor (p := p)).decodeRow proverData physical).view.adapter.op_a_0 = 0 := by
      rw [addiViewOf_decodeRow]
      exact viewFlag
    exact decode.op_a_ne_zero_of_op_a_0_eq_zero decodedFlag
  readinessLocal := by
    intro proverData decoded hchip staticInputs real guard program decode
      _openInputs state _operands _sourceA _pulls
    chip_subst addiChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    exact ⟨AddiChip.inputOutputAdapter env, AddiChip.inputOutputState env, guard⟩

/-- **The Addi bundle instance**, assembled by the shared I-type constructor. -/
theorem addiChip_groundingContracts :
    ChipGroundingContracts (addiChipDescriptor (p := p)) :=
  addiChip_itypeGroundingData.toContracts


end SP1Clean.Soundness
