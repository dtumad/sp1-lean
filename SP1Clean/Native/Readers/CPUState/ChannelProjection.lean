import SP1Clean.Native.Readers.CPUState

/-! # Exact Program and Memory projections of the CPUState subcircuit -/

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

end SP1Clean.Readers.CPUState
