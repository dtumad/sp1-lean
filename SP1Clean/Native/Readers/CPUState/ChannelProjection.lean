module

public import SP1Clean.Native.Readers.CPUState
import ToClean.Circuit.InteractionRecovery

/-! # Exact Byte, Program and Memory projections of the CPUState subcircuit -/

public section

open Clean

namespace SP1Clean.Readers.CPUState
open SP1Clean.Channels Circuit
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

private theorem interactionsWith_other (ch : RawChannel (ZMod p))
    (other : ch ∉ [byteChannel.toRaw, stateChannel.toRaw])
    (input : Var Inputs (ZMod p)) (offset : ℕ) (ops : Operations (ZMod p)) :
    Operations.interactionsWith ch (.subcircuit ((circuit (p := p)).toSubcircuit offset input) :: ops) =
      Operations.interactionsWith ch ops :=
  InteractionRecovery.interactionsWith_generalSubcircuit_eq_nil _ _ _ _ other (by simp [channelsWithRequirements_eq])

/-- The CPU state reader contributes no Memory occurrences. -/
theorem interactionsWith_memory_subcircuit (input : Var Inputs (ZMod p)) (offset : ℕ) (ops : Operations (ZMod p)) :
    Operations.interactionsWith memoryChannel.toRaw (.subcircuit ((circuit (p := p)).toSubcircuit offset input) :: ops) =
      Operations.interactionsWith memoryChannel.toRaw ops :=
  interactionsWith_other _ (by simp [Channels.memoryChannel_eq_byteChannel_false, Channels.memoryChannel_eq_stateChannel_false]) _ _ _

/-- The CPU state reader contributes no Program occurrences. -/
theorem interactionsWith_program_subcircuit (input : Var Inputs (ZMod p)) (offset : ℕ) (ops : Operations (ZMod p)) :
    Operations.interactionsWith programChannel.toRaw (.subcircuit ((circuit (p := p)).toSubcircuit offset input) :: ops) =
      Operations.interactionsWith programChannel.toRaw ops :=
  interactionsWith_other _ (by simp [Channels.programChannel_eq_byteChannel_false, Channels.programChannel_eq_stateChannel_false]) _ _ _

/-- The two clock checks, in emission order, including on padding rows. -/
@[expose] def byteInteractions (input : Var Inputs (ZMod p)) :
    List (ChannelInteraction (byteChannel (p := p))) :=
  [ byteChannel.pulledIf input.is_real
      ⟨6, (input.cols.clk_0_16 - 1) * (8 : ZMod p)⁻¹,
        Expression.const ((13 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf input.is_real ⟨3, 0, input.cols.clk_16_24, 0⟩ ]

/-- A CPU state subcircuit contributes precisely its two gated clock checks. -/
theorem interactionsWith_byte_subcircuit (input : Var Inputs (ZMod p))
    (offset : ℕ) (ops : Operations (ZMod p)) :
    Operations.interactionsWith byteChannel.toRaw
        (.subcircuit ((circuit (p := p)).toSubcircuit offset input) :: ops) =
      (byteInteractions input).map ChannelInteraction.toRaw ++
        Operations.interactionsWith byteChannel.toRaw ops := by
  refine InteractionRecovery.interactionsWith_generalSubcircuit_of_main_exact_list
    circuit byteChannel.toRaw input offset ops _ ?_
  change ((main input).operations offset).interactionsWith byteChannel.toRaw = _
  simp [main, byteInteractions, circuit_norm]

/-- The Byte projection of a standalone CPU state circuit. -/
theorem interactionsWith_byte (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((circuit input).operations offset).interactionsWith byteChannel.toRaw =
      (byteInteractions input).map ChannelInteraction.toRaw := by
  simp only [Circuit.operations, subcircuitWithAssertion, interactionsWith_byte_subcircuit,
    Operations.interactionsWith_nil, List.append_nil]

end SP1Clean.Readers.CPUState
