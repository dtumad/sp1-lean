module

public import SP1Clean.Math.SP1Field
public import Clean.Circuit.Expression

/-! # Typed inputs and honest-prover contracts for an installed instruction family -/

@[expose] public section

namespace SP1Clean.TraceGen

/-- One family's event encoding and inactive input, both valid under arbitrary prover data. -/
structure InstructionCompiler {Event Input : Type} (valid : Event → Prop)
    (assumes : Input → ProverData (ZMod SP1Prime) → ProverHint (ZMod SP1Prime) → Prop) where
  /-- Encode the physical input row of an active event. -/
  active : Event → Input
  /-- Inactive input replicated to fill the demand table. -/
  padding : Input
  active_valid : ∀ event, valid event → ∀ data hint, assumes (active event) data hint
  padding_valid : ∀ data hint, assumes padding data hint

end SP1Clean.TraceGen
