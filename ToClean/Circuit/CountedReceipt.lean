module

public import ToClean.Circuit.EmittedInteraction
public import ToClean.Circuit.Receipt

/-! # Counted receipts from existing circuit rows

Clean supports channel multiplicities but has no combinator that adds a count to a circuit
while preserving its input and existing witness offsets. A final witness cell carries the
requested multiplicity. The original activity selector gates the count on every physical row.
-/

@[expose] public section

open Clean

namespace Clean.Circuit.CountedReceipt

open Air.Flat

variable {F : Type} [FiniteField F]
  {Input Output Message : TypeMap} [ProvableType Input] [ProvableType Output] [ProvableType Message]

/-- A private count computed from the input and prover hint. -/
structure CountHint (F : Type) [FiniteField F] (Input : TypeMap) [ProvableType Input] where
  /-- Clean witness program for this row's multiplicity. -/
  expression : Var Input F → Clean.FExpr F
  /-- Value of the private tally at the decoded input. -/
  value : Input F → ProverHint F → F
  /-- Evaluation reads only the input and the prover hint. -/
  eval_eq : ∀ (input : Var Input F) (env : ProverEnvironment F),
    (expression input).eval ⟨env, #[], 0⟩ = value (Eval.eval env.toEnvironment input) env.hint

/-- Compose the original circuit, then publish the specified observation. -/
def main (provider : GeneralFormalCircuit F Input Output) (channel : Channel F Message)
    (count : CountHint F Input) (projection : Receipt.Projection F Input Message) (input : Var Input F) : Circuit F (Var Output F) :=
  fun offset => (do
    let output ← provider input
    let weight ← witnessField (count.expression input)
    channel.emit (projection.gate input offset * weight) (projection.message input offset)
    return output) offset

attribute [local circuit_norm] List.subset_append_left

/-- Offset-aware projection retains the provider’s witness prefix and adds one final scalar. -/
instance elaborated (provider : GeneralFormalCircuit F Input Output) (channel : Channel F Message)
    (count : CountHint F Input) (projection : Receipt.Projection F Input Message) :
    ElaboratedCircuit F Input Output (main provider channel count projection) where
  localLength input := provider.localLength input + 1
  localLength_eq := by
    preserve_tactic_target
    intros
    simp only [main, circuit_norm]
  output := provider.output
  output_eq := by
    preserve_tactic_target
    intros
    simp only [main, circuit_norm]
  subcircuitsConsistent := by
    preserve_tactic_target
    intros
    simp only [main, circuit_norm]
  channelsWithGuarantees := provider.channelsWithGuarantees
  channelsLawful := by
    preserve_tactic_target
    intro input offset
    simp only [main, circuit_norm]

/-- The receipt leaves the provider's local semantic and prover contracts unchanged. -/
def circuit (provider : GeneralFormalCircuit F Input Output) (channel : Channel F Message)
    (trivial : ∀ message data, channel.Guarantees message data)
    (count : CountHint F Input) (projection : Receipt.Projection F Input Message) : GeneralFormalCircuit F Input Output where
  name := provider.name
  main := main provider channel count projection
  elaborated := elaborated provider channel count projection
  Assumptions := provider.Assumptions
  Spec := provider.Spec
  ProverAssumptions := provider.ProverAssumptions
  ProverSpec := provider.ProverSpec
  channelsWithRequirements := provider.channelsWithRequirements ++ [channel.toRaw]
  computableWitnesses := by
    computable_witnesses [main, count.eval_eq]
  soundness := by
    circuit_proof_start [main]
    exact ⟨h_holds h_assumptions, Or.inr h_assumptions, fun _ => trivial _ _⟩
  completeness := by
    circuit_proof_start [main]
    exact ⟨h_assumptions, (h_env.1 h_assumptions).2⟩

variable (provider : GeneralFormalCircuit F Input Output) (channel : Channel F Message)
  (trivial : ∀ message data, channel.Guarantees message data) (count : CountHint F Input) (projection : Receipt.Projection F Input Message)

/-- The multiplicity occupies exactly one additional physical cell. -/
theorem width : (circuit provider channel trivial count projection).size =
    provider.size + 1 := by
  rw [GeneralFormalCircuit.size_eq, GeneralFormalCircuit.size_eq]
  exact (Nat.add_assoc ..).symm

/-- The complete original assertion list is retained literally. -/
theorem constraints : ((circuit provider channel trivial count projection).instantiate.operations 0).constraints =
    (provider.instantiate.operations 0).constraints := by
  simp only [circuit, main, circuit_norm, witnessAny, GeneralFormalCircuit.toSubcircuit,
    GeneralFormalCircuit.toWithHint, GeneralFormalCircuit.WithHint.toSubcircuit, Operations.toNested_toFlat, FlatOperation.constraints, List.append_nil]

/-- Every original lookup is retained literally. -/
theorem lookups : ((circuit provider channel trivial count projection).instantiate.operations 0).lookups =
    (provider.instantiate.operations 0).lookups := by
  simp only [circuit, main, circuit_norm, witnessAny, GeneralFormalCircuit.toSubcircuit,
    GeneralFormalCircuit.toWithHint, GeneralFormalCircuit.WithHint.toSubcircuit, Operations.toNested_toFlat, FlatOperation.lookups, List.append_nil]

/-- The only added interaction is the gated observation of the original cells. -/
theorem receipt_interactions (input : Var Input F) (offset : ℕ) :
    (((circuit provider channel trivial count projection).main input).operations offset).interactionsWith channel.toRaw =
      ((provider.main input).operations offset).interactionsWith channel.toRaw ++
        [(channel.emitted (projection.gate input offset * .var ⟨offset + provider.localLength input⟩)
          (projection.message input offset)).toRaw] := by
  simp only [circuit, main, circuit_norm, GeneralFormalCircuit.toSubcircuit_interactions]
  rfl

/-- All occurrences on every other channel are unchanged, including disabled occurrences. -/
theorem interactions (selected : RawChannel F) (different : selected ≠ channel.toRaw) :
    ((circuit provider channel trivial count projection).instantiate.operations 0).interactionsWith selected =
      (provider.instantiate.operations 0).interactionsWith selected := by
  simp only [circuit, main, circuit_norm, witnessAny, GeneralFormalCircuit.toSubcircuit,
    GeneralFormalCircuit.toWithHint, GeneralFormalCircuit.WithHint.toSubcircuit, Operations.toNested_toFlat,
    FlatOperation.interactions, List.filter_append, List.filter_cons, List.filter_nil,
    ChannelInteraction.toRaw, Ne.symm different, ↓reduceIte, List.append_nil]

/-- A fresh channel receives exactly the observation evaluated in the original physical row. -/
theorem row_receipt (silent : channel.toRaw ∉ provider.channels) (env : Environment F) :
    ((circuit provider channel trivial count projection).instantiate.operations 0).interactionValuesWith
      channel.toRaw env =
        [channel.emittedValue (env (projection.gate (varFromOffset Input 0) (size Input)) * env.get provider.size)
          (Eval.eval env (projection.message (varFromOffset Input 0) (size Input)))] := by
  have instantiated : ((circuit provider channel trivial count projection).instantiate.operations 0).interactions =
      (((circuit provider channel trivial count projection).main (varFromOffset Input 0)).operations
        (size Input)).interactions := by
    simp only [circuit_norm, witnessAny, GeneralFormalCircuit.toSubcircuit,
      GeneralFormalCircuit.toWithHint, GeneralFormalCircuit.WithHint.toSubcircuit, Operations.toNested_toFlat]
  simp only [Operations.interactionValuesWith, Operations.interactionsWith, instantiated]
  change ((((circuit provider channel trivial count projection).main (varFromOffset Input 0)).operations
    (size Input)).interactionsWith channel.toRaw).map (AbstractInteraction.eval env) = _
  rw [receipt_interactions, InteractionRecovery.interactionsWith_main_eq_nil provider.base _ _ _ silent]
  simp only [List.nil_append, List.map_cons, List.map_nil, Channel.eval_emitted]
  rw [GeneralFormalCircuit.size_eq]
  rfl

end Clean.Circuit.CountedReceipt
