module

public import SP1Clean.Proofs.Chips.HostHaltChip.Formal
public import SP1Clean.Proofs.Chips.HostNoopChip.Choice
public import Clean.Circuit.Extensions
import ToClean.Circuit.InteractionRecovery
import ToClean.Air.ChannelClosure

/-! # The physical ledgers of native control handlers

Each handler consumes exactly one full HostCall message. HALT additionally uses Byte checks;
neither handler emits Memory, State, Exit, or PublicValues records. Local semantic contracts
follow from raw constraints and, for HALT, the enclosing ensemble's Byte guarantees.
-/

public section

open Clean

namespace SP1Clean

open Circuit Channels Air.Flat
open scoped Classical

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

omit [Fact (2 ^ 17 < p)] in
private theorem control_equality_empty (target : RawChannel (ZMod p))
    (input : Var (ProvablePair Word Word) (ZMod p)) (offset : ℕ) :
    (FlatOperation.interactions ((Gadgets.Equality.circuit Word).toSubcircuit offset input).ops.toFlat).filter
      (fun (i : AbstractInteraction (ZMod p)) => decide (i.channel = target)) = [] :=
  InteractionRecovery.filter_interactions_formalAssertion_eq_nil
    (Gadgets.Equality.circuit Word) target input List.not_mem_nil List.not_mem_nil

namespace HostHaltChip

theorem main_host_interactions (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).interactionsWith HostCallChip.channel.toRaw =
      [(HostCallChip.channel.pulled input.call).toRaw] := by
  have bounded := InteractionRecovery.interactionsWith_main_eq_nil
    (BoundedWord.circuit (bound p) bound_fits).base HostCallChip.channel.toRaw
    ⟨input.call.arg1, input.comparison⟩ offset
    (by simp [BoundedWord.circuit, circuit_norm, HostCallChip.channel, byteChannel])
  simp only [main, circuit_norm, List.nil_append]
  simp only [Operations.interactionsWith, Circuit.operations] at bounded ⊢
  simp only [GeneralFormalCircuit.toSubcircuit_interactions,
    control_equality_empty, List.nil_append]
  simpa [circuit_norm, HostExitBoundary.channel, HostCallChip.channel, Channel.toRaw] using bounded

theorem host_values (input : Var Inputs (ZMod p)) (offset : ℕ) (env : Environment (ZMod p)) :
    ((main input).operations offset).interactionValuesWith HostCallChip.channel.toRaw env =
      [HostCallChip.channel.pulledValue (Eval.eval env input.call)] := by
  simp only [Operations.interactionValuesWith, main_host_interactions,
    List.map_cons, List.map_nil, Channel.eval_pulled]

/-- In particular, the handler cannot supply another Exit or alter the instruction Memory ledger. -/
theorem main_other_interactions (target : RawChannel (ZMod p))
    (notByte : target ≠ byteChannel.toRaw) (notHost : target ≠ HostCallChip.channel.toRaw)
    (notExit : target ≠ HostExitBoundary.channel.toRaw)
    (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).interactionsWith target = [] := by
  apply InteractionRecovery.interactionsWith_main_eq_nil circuit.base target input offset
  simp [circuit, circuit_norm, notByte, notHost, notExit]

theorem row_spec_of_byte (env : Environment (ZMod p))
    (constraints : ((circuit.main (varFromOffset Inputs 0)).operations (size Inputs)).ConstraintsHold env)
    (byte : ((circuit.main (varFromOffset Inputs 0)).operations (size Inputs)).ChannelGuarantees
      byteChannel.toRaw env) :
    Spec (valueFromOffset Inputs 0 env) := by
  suffices guarantees : ((circuit.main (varFromOffset Inputs 0)).operations (size Inputs)).FullGuarantees env by
    have result := (circuit.spec_of_constraintsHold (size Inputs) env (varFromOffset Inputs 0)
      (by trivial) constraints guarantees).1
    simpa only [circuit, eval_varFromOffset_valueFromOffset] using result
  rw [Operations.guarantees_iff _ _ _ (circuit.in_channels_or_guarantees_full
    (varFromOffset Inputs 0) (size Inputs) env)]
  intro selected member
  change selected ∈ [byteChannel.toRaw, HostCallChip.channel.toRaw] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact byte
  · obtain rfl := List.mem_singleton.mp member
    exact Operations.channelGuarantees_of_trivial _ (by simp [HostCallChip.channel, Channel.toRaw]) _ _

/-- The checked host handler emits exactly one complete terminal receipt. -/
theorem terminal_values (input : Var Inputs (ZMod p)) (offset : ℕ) (env : Environment (ZMod p)) :
    ((main input).operations offset).interactionValuesWith HostExitBoundary.channel.toRaw env =
      [HostExitBoundary.channel.pushedValue (Eval.eval env input.call.arg1)] := by
  have bounded := InteractionRecovery.interactionsWith_main_eq_nil
    (BoundedWord.circuit (bound p) bound_fits).base HostExitBoundary.channel.toRaw
    ⟨input.call.arg1, input.comparison⟩ offset
    (by simp [BoundedWord.circuit, circuit_norm, HostExitBoundary.channel, byteChannel])
  have raw : ((main input).operations offset).interactionsWith HostExitBoundary.channel.toRaw =
      [(HostExitBoundary.channel.pushed input.call.arg1).toRaw] := by
    simp only [main, circuit_norm, List.nil_append]
    simp only [Operations.interactionsWith, Circuit.operations] at bounded ⊢
    simp only [GeneralFormalCircuit.toSubcircuit_interactions,
      control_equality_empty, List.nil_append]
    simpa [circuit_norm, HostExitBoundary.channel, HostCallChip.channel, Channel.toRaw] using bounded
  simp only [Operations.interactionValuesWith, raw, List.map_cons, List.map_nil, Channel.eval_pushed]

end HostHaltChip

namespace HostNoopChip

omit [Fact (2 ^ 17 < p)] in
theorem main_host_interactions (kind : Kind) (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main kind input).operations offset).interactionsWith HostCallChip.channel.toRaw =
      [(HostCallChip.channel.pulled input).toRaw] := by
  simp only [main, circuit_norm, control_equality_empty, List.nil_append]

omit [Fact (2 ^ 17 < p)] in
theorem host_values (kind : Kind) (input : Var Inputs (ZMod p)) (offset : ℕ) (env : Environment (ZMod p)) :
    ((main kind input).operations offset).interactionValuesWith HostCallChip.channel.toRaw env =
      [HostCallChip.channel.pulledValue (Eval.eval env input)] := by
  simp only [Operations.interactionValuesWith, main_host_interactions,
    List.map_cons, List.map_nil, Channel.eval_pulled]

omit [Fact (2 ^ 17 < p)] in
theorem main_other_interactions (kind : Kind) (target : RawChannel (ZMod p))
    (notHost : target ≠ HostCallChip.channel.toRaw) (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main kind input).operations offset).interactionsWith target = [] := by
  apply InteractionRecovery.interactionsWith_main_eq_nil (circuit kind).base target input offset
  simp [circuit, circuit_norm, notHost]

omit [Fact (2 ^ 17 < p)] in
theorem row_spec_of_constraints (kind : Kind) (env : Environment (ZMod p))
    (constraints : (((circuit kind).main (varFromOffset Inputs 0)).operations (size Inputs)).ConstraintsHold env) :
    Spec kind (valueFromOffset Inputs 0 env) := by
  suffices guarantees : (((circuit kind).main (varFromOffset Inputs 0)).operations (size Inputs)).FullGuarantees env by
    have result := ((circuit kind).spec_of_constraintsHold (size Inputs) env (varFromOffset Inputs 0)
      (by trivial) constraints guarantees).1
    simpa only [circuit, eval_varFromOffset_valueFromOffset] using result
  rw [Operations.guarantees_iff _ _ _ ((circuit kind).in_channels_or_guarantees_full
    (varFromOffset Inputs 0) (size Inputs) env)]
  intro selected member
  change selected ∈ [HostCallChip.channel.toRaw] at member
  obtain rfl := List.mem_singleton.mp member
  exact Operations.channelGuarantees_of_trivial _ (by simp [HostCallChip.channel, Channel.toRaw]) _ _

omit [Fact (2 ^ 17 < p)] in
/-- The shared no-effect row contributes one complete HostCall pull at every physical occurrence. -/
theorem choice_host_values (input : Var Inputs (ZMod p)) (offset : ℕ) (env : Environment (ZMod p)) :
    ((choiceMain input).operations offset).interactionValuesWith HostCallChip.channel.toRaw env =
      [HostCallChip.channel.pulledValue (Eval.eval env input)] := by
  have raw : ((choiceMain input).operations offset).interactionsWith HostCallChip.channel.toRaw =
      [(HostCallChip.channel.pulled input).toRaw] := by
    simp only [choiceMain, circuit_norm, List.nil_append]
  simp only [Operations.interactionValuesWith, raw, List.map_cons, List.map_nil, Channel.eval_pulled]

/-- Raw constraints of the shared physical row select one complete call contract. -/
theorem choice_spec_of_constraints (env : Environment (ZMod p))
    (constraints : ((choiceCircuit.main (varFromOffset Inputs 0)).operations (size Inputs)).ConstraintsHold env) :
    ChoiceSpec (valueFromOffset Inputs 0 env) := by
  suffices guarantees : ((choiceCircuit.main (varFromOffset Inputs 0)).operations (size Inputs)).FullGuarantees env by
    have result := (choiceCircuit.spec_of_constraintsHold (size Inputs) env (varFromOffset Inputs 0)
      (by trivial) constraints guarantees).1
    simpa only [choiceCircuit, eval_varFromOffset_valueFromOffset] using result
  rw [Operations.guarantees_iff _ _ _ (choiceCircuit.in_channels_or_guarantees_full
    (varFromOffset Inputs 0) (size Inputs) env)]
  intro selected member
  change selected ∈ [HostCallChip.channel.toRaw] at member
  obtain rfl := List.mem_singleton.mp member
  exact Operations.channelGuarantees_of_trivial _ (by simp [HostCallChip.channel, Channel.toRaw]) _ _

end HostNoopChip
end SP1Clean
