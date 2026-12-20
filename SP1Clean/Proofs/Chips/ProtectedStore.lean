module

public import SP1Clean.Proofs.Chips.StoreByteChip.Formal
public import SP1Clean.Proofs.Chips.StoreHalfChip.Formal
public import SP1Clean.Proofs.Chips.StoreWordChip.Formal
public import SP1Clean.Proofs.Chips.StoreDoubleChip.Formal
public import SP1Clean.FormalModel.Contracts.WritePermission
public import Clean.Circuit.Loops
public import Clean.Air.FlatComponent
import ToClean.Circuit.SubcircuitProjection

/-! # Native store rows with byte-permission requests

Each wrapper composes the original chip and requests permission for its actual byte footprint.
Output, witnesses, arithmetic and existing channels are retained. Permission follows from the
fixed provider and balance. Rust instruction comparisons cover the underlying chip; separate
permission-provider comparisons test the added native boundary.
-/

public section

open Clean

namespace SP1Clean.ProtectedStore

open Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

@[expose] def byte : GeneralFormalCircuit (ZMod p) StoreByteChip.Inputs StoreByteChip.Columns where
  name := (StoreByteChip.circuit (p := p)).name
  main input := do
    let output ← StoreByteChip.circuit input
    WritePermissionProvider.channel.pullIf input.is_real output.address_operation.addr_operation.value
    return output
  Assumptions := StoreByteChip.Assumptions
  Spec := StoreByteChip.Spec
  ProverAssumptions := StoreByteChip.ProverAssumptions
  channelsWithRequirements := WritePermissionProvider.channel.toRaw ::
    StoreByteChip.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [WritePermissionProvider.channel, StoreByteChip.circuit]
    have spec := h_holds h_assumptions
    refine ⟨?_, h_assumptions, spec.2.2.2.2.2.2.2⟩
    simpa only [FormalCircuitBase.output, circuit_norm, h_input] using spec
  completeness := by
    circuit_proof_start [WritePermissionProvider.channel, StoreByteChip.circuit]
    exact h_assumptions

@[expose] def half : GeneralFormalCircuit (ZMod p) StoreHalfChip.Inputs StoreHalfChip.Columns where
  name := (StoreHalfChip.circuit (p := p)).name
  main input := do
    let output ← StoreHalfChip.circuit input
    Circuit.forEach (Vector.range 2) fun index => do
      WritePermissionProvider.channel.pullIf input.is_real
        (Address.offset output.address_operation.addr_operation.value (.const (index : ZMod p)))
    return output
  Assumptions := StoreHalfChip.Assumptions
  Spec := StoreHalfChip.Spec
  ProverAssumptions := StoreHalfChip.ProverAssumptions
  channelsWithRequirements := WritePermissionProvider.channel.toRaw ::
    StoreHalfChip.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [WritePermissionProvider.channel, StoreHalfChip.circuit]
    have spec := h_holds h_assumptions
    refine ⟨?_, h_assumptions, spec.2.2.2.2⟩
    simpa only [FormalCircuitBase.output, circuit_norm, h_input] using spec
  completeness := by
    circuit_proof_start [WritePermissionProvider.channel, StoreHalfChip.circuit]
    exact h_assumptions

@[expose] def word : GeneralFormalCircuit (ZMod p) StoreWordChip.Inputs StoreWordChip.Columns where
  name := (StoreWordChip.circuit (p := p)).name
  main input := do
    let output ← StoreWordChip.circuit input
    Circuit.forEach (Vector.range 4) fun index => do
      WritePermissionProvider.channel.pullIf input.is_real
        (Address.offset output.address_operation.addr_operation.value (.const (index : ZMod p)))
    return output
  Assumptions := StoreWordChip.Assumptions
  Spec := StoreWordChip.Spec
  ProverAssumptions := StoreWordChip.ProverAssumptions
  channelsWithRequirements := WritePermissionProvider.channel.toRaw ::
    StoreWordChip.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [WritePermissionProvider.channel, StoreWordChip.circuit]
    have spec := h_holds h_assumptions
    refine ⟨?_, h_assumptions, spec.2.2.2.2⟩
    simpa only [FormalCircuitBase.output, circuit_norm, h_input] using spec
  completeness := by
    circuit_proof_start [WritePermissionProvider.channel, StoreWordChip.circuit]
    exact h_assumptions

@[expose] def double : GeneralFormalCircuit (ZMod p) StoreDoubleChip.Inputs StoreDoubleChip.Columns where
  name := (StoreDoubleChip.circuit (p := p)).name
  main input := do
    let output ← StoreDoubleChip.circuit input
    Circuit.forEach (Vector.range 8) fun index => do
      WritePermissionProvider.channel.pullIf input.is_real
        (Address.offset output.address_operation.addr_operation.value (.const (index : ZMod p)))
    return output
  Assumptions := StoreDoubleChip.Assumptions
  Spec := StoreDoubleChip.Spec
  ProverAssumptions := StoreDoubleChip.ProverAssumptions
  channelsWithRequirements := WritePermissionProvider.channel.toRaw ::
    StoreDoubleChip.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [WritePermissionProvider.channel, StoreDoubleChip.circuit]
    have spec := h_holds h_assumptions
    refine ⟨?_, h_assumptions, spec.2.2.2⟩
    simpa only [FormalCircuitBase.output, circuit_norm, h_input] using spec
  completeness := by
    circuit_proof_start [WritePermissionProvider.channel, StoreDoubleChip.circuit]
    exact h_assumptions

/-- Install the protected byte store with the original witness generator. -/
@[expose] def byteComponent : Air.Flat.Component (ZMod p) where
  circuit := byte
  Assumptions := byte.Assumptions
  generation := StoreByteChip.generation

/-- Install the protected half store with the original witness generator. -/
@[expose] def halfComponent : Air.Flat.Component (ZMod p) where
  circuit := half
  Assumptions := half.Assumptions
  generation := StoreHalfChip.generation

/-- Install the protected word store with the original witness generator. -/
@[expose] def wordComponent : Air.Flat.Component (ZMod p) where
  circuit := word
  Assumptions := word.Assumptions
  generation := StoreWordChip.generation

/-- Install the protected double store with the original witness generator. -/
@[expose] def doubleComponent : Air.Flat.Component (ZMod p) where
  circuit := double
  Assumptions := double.Assumptions
  generation := StoreDoubleChip.generation

/-- The permission requests preserve the original physical row width. -/
theorem byte_width
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreByteChip.Inputs} :
    ({ circuit := byte (p := p), Assumptions := (byte (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).width =
      ({ circuit := StoreByteChip.circuit, Assumptions := (StoreByteChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).width := rfl

/-- All original assertions remain byte-for-byte unchanged. -/
theorem byte_constraints
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreByteChip.Inputs} :
    ({ circuit := byte (p := p), Assumptions := (byte (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.constraints =
      ({ circuit := StoreByteChip.circuit, Assumptions := (StoreByteChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.constraints := by
  simp only [Air.Flat.Component.constraints_eq, Air.Flat.Component.rowOperations, byte, circuit_norm]

/-- The extension introduces no additional fixed lookup. -/
theorem byte_lookups
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreByteChip.Inputs} :
    ({ circuit := byte (p := p), Assumptions := (byte (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.lookups =
      ({ circuit := StoreByteChip.circuit, Assumptions := (StoreByteChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.lookups := by
  simp only [Air.Flat.Component.lookups_eq, Air.Flat.Component.rowOperations, byte, circuit_norm]

/-- Every pre-existing interaction ledger is preserved by the store extension. -/
theorem byte_interactions
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreByteChip.Inputs} (selected : RawChannel (ZMod p))
    (different : selected ≠ WritePermissionProvider.channel.toRaw) :
    ({ circuit := byte (p := p), Assumptions := (byte (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.interactionsWith selected =
      ({ circuit := StoreByteChip.circuit, Assumptions := (StoreByteChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.interactionsWith selected := by
  simp only [Air.Flat.Component.interactionsWith_eq, Air.Flat.Component.rowOperations, byte, circuit_norm,
    GeneralFormalCircuit.toSubcircuit_interactions]
  simp only [Ne.symm different, ↓reduceIte, List.append_nil]
  rfl

/-- The permission requests preserve the original physical row width. -/
theorem half_width
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreHalfChip.Inputs} :
    ({ circuit := half (p := p), Assumptions := (half (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).width =
      ({ circuit := StoreHalfChip.circuit, Assumptions := (StoreHalfChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).width := rfl

/-- All original assertions remain byte-for-byte unchanged. -/
theorem half_constraints
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreHalfChip.Inputs} :
    ({ circuit := half (p := p), Assumptions := (half (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.constraints =
      ({ circuit := StoreHalfChip.circuit, Assumptions := (StoreHalfChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.constraints := by
  simp only [Air.Flat.Component.constraints_eq, Air.Flat.Component.rowOperations, half, circuit_norm,
    Circuit.forEach.operations_eq,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- The extension introduces no additional fixed lookup. -/
theorem half_lookups
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreHalfChip.Inputs} :
    ({ circuit := half (p := p), Assumptions := (half (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.lookups =
      ({ circuit := StoreHalfChip.circuit, Assumptions := (StoreHalfChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.lookups := by
  simp only [Air.Flat.Component.lookups_eq, Air.Flat.Component.rowOperations, half, circuit_norm,
    Circuit.forEach.operations_eq,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- Every pre-existing interaction ledger is preserved by the store extension. -/
theorem half_interactions
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreHalfChip.Inputs} (selected : RawChannel (ZMod p))
    (different : selected ≠ WritePermissionProvider.channel.toRaw) :
    ({ circuit := half (p := p), Assumptions := (half (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.interactionsWith selected =
      ({ circuit := StoreHalfChip.circuit, Assumptions := (StoreHalfChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.interactionsWith selected := by
  simp only [Air.Flat.Component.interactionsWith_eq, Air.Flat.Component.rowOperations, half, circuit_norm,
    GeneralFormalCircuit.toSubcircuit_interactions, Circuit.forEach.operations_eq,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  simp only [Ne.symm different, ↓reduceIte, List.append_nil]
  rfl

/-- The permission requests preserve the original physical row width. -/
theorem word_width
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreWordChip.Inputs} :
    ({ circuit := word (p := p), Assumptions := (word (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).width =
      ({ circuit := StoreWordChip.circuit, Assumptions := (StoreWordChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).width := rfl

/-- All original assertions remain byte-for-byte unchanged. -/
theorem word_constraints
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreWordChip.Inputs} :
    ({ circuit := word (p := p), Assumptions := (word (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.constraints =
      ({ circuit := StoreWordChip.circuit, Assumptions := (StoreWordChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.constraints := by
  simp only [Air.Flat.Component.constraints_eq, Air.Flat.Component.rowOperations, word, circuit_norm,
    Circuit.forEach.operations_eq,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- The extension introduces no additional fixed lookup. -/
theorem word_lookups
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreWordChip.Inputs} :
    ({ circuit := word (p := p), Assumptions := (word (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.lookups =
      ({ circuit := StoreWordChip.circuit, Assumptions := (StoreWordChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.lookups := by
  simp only [Air.Flat.Component.lookups_eq, Air.Flat.Component.rowOperations, word, circuit_norm,
    Circuit.forEach.operations_eq,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- Every pre-existing interaction ledger is preserved by the store extension. -/
theorem word_interactions
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreWordChip.Inputs} (selected : RawChannel (ZMod p))
    (different : selected ≠ WritePermissionProvider.channel.toRaw) :
    ({ circuit := word (p := p), Assumptions := (word (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.interactionsWith selected =
      ({ circuit := StoreWordChip.circuit, Assumptions := (StoreWordChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.interactionsWith selected := by
  simp only [Air.Flat.Component.interactionsWith_eq, Air.Flat.Component.rowOperations, word, circuit_norm,
    GeneralFormalCircuit.toSubcircuit_interactions, Circuit.forEach.operations_eq,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  simp only [Ne.symm different, ↓reduceIte, List.append_nil]
  rfl

/-- The permission requests preserve the original physical row width. -/
theorem double_width
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreDoubleChip.Inputs} :
    ({ circuit := double (p := p), Assumptions := (double (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).width =
      ({ circuit := StoreDoubleChip.circuit, Assumptions := (StoreDoubleChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).width := rfl

/-- All original assertions remain byte-for-byte unchanged. -/
theorem double_constraints
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreDoubleChip.Inputs} :
    ({ circuit := double (p := p), Assumptions := (double (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.constraints =
      ({ circuit := StoreDoubleChip.circuit, Assumptions := (StoreDoubleChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.constraints := by
  simp only [Air.Flat.Component.constraints_eq, Air.Flat.Component.rowOperations, double, circuit_norm,
    Circuit.forEach.operations_eq,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- The extension introduces no additional fixed lookup. -/
theorem double_lookups
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreDoubleChip.Inputs} :
    ({ circuit := double (p := p), Assumptions := (double (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.lookups =
      ({ circuit := StoreDoubleChip.circuit, Assumptions := (StoreDoubleChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.lookups := by
  simp only [Air.Flat.Component.lookups_eq, Air.Flat.Component.rowOperations, double, circuit_norm,
    Circuit.forEach.operations_eq,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- Every pre-existing interaction ledger is preserved by the store extension. -/
theorem double_interactions
    {generation : Air.Flat.WitnessGeneration.Generation (ZMod p) StoreDoubleChip.Inputs} (selected : RawChannel (ZMod p))
    (different : selected ≠ WritePermissionProvider.channel.toRaw) :
    ({ circuit := double (p := p), Assumptions := (double (p := p)).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.interactionsWith selected =
      ({ circuit := StoreDoubleChip.circuit, Assumptions := (StoreDoubleChip.circuit).Assumptions, generation } : Air.Flat.Component (ZMod p)).operations.interactionsWith selected := by
  simp only [Air.Flat.Component.interactionsWith_eq, Air.Flat.Component.rowOperations, double, circuit_norm,
    GeneralFormalCircuit.toSubcircuit_interactions, Circuit.forEach.operations_eq,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  simp only [Ne.symm different, ↓reduceIte, List.append_nil]
  rfl

end SP1Clean.ProtectedStore
