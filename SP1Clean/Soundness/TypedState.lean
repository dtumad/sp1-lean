module

public import ToClean.Air.PairedInteractions
public import SP1Clean.Soundness.SP1Ensemble
public import SP1Clean.Soundness.SystemDecode
public import SP1ToMathlib.RankedGrounding
public import ToClean.Circuit.Receipt
import SP1Clean.Soundness.TypedSelectors
public import SP1Clean.Semantics.Transition.MicroTime

/-! # Typed State transitions emitted by instruction rows

The State edge of a row is read from the actual Clean interaction pair.  `RowView` remains only the
semantic projection consumed by the existing Sail bridge; the lemmas in this module identify that
projection with the emitted messages.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness

open Air.Flat Circuit
open SP1Clean.Channels

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

open Readers.CPUState (stateMsgOf nextStateMsgOf)

/-- Current-state message denoted by a semantic row view. -/
@[expose] def statePullOfView (view : Trace.RowView (ZMod p)) : StateMsg (ZMod p) :=
  let access := stateAccess view
  ⟨access.clk_high, access.clk_low, access.pc[0], access.pc[1], access.pc[2]⟩

/-- Successor-state message denoted by a semantic row view. -/
@[expose] def statePushOfView (view : Trace.RowView (ZMod p)) : StateMsg (ZMod p) :=
  let access := stateAccess view
  ⟨access.clk_high, access.clk_low + access.clk_inc,
    access.next_pc[0], access.next_pc[1], access.next_pc[2]⟩

/-- Current-state message denoted by the existing semantic row view. -/
@[expose] def statePullMessage (row : ChipRow p) : StateMsg (ZMod p) := statePullOfView row.view

/-- Successor-state message denoted by the existing semantic row view. -/
@[expose] def statePushMessage (row : ChipRow p) : StateMsg (ZMod p) := statePushOfView row.view

/-- Public initial State message emitted by the boundary verifier. -/
@[expose] def initialBoundaryStateMessage (publicInput : SP1PublicIO (ZMod p)) : StateMsg (ZMod p) :=
  ⟨publicInput.init_clk_high, publicInput.init_clk_low, publicInput.init_pc0,
    publicInput.init_pc1, publicInput.init_pc2⟩

/-- Public final State message consumed by the boundary verifier. -/
@[expose] def finalBoundaryStateMessage (publicInput : SP1PublicIO (ZMod p)) : StateMsg (ZMod p) :=
  ⟨publicInput.final_clk_high, publicInput.final_clk_low, publicInput.final_pc0,
    publicInput.final_pc1, publicInput.final_pc2⟩

@[simp] theorem statePullMessage_pcBits (row : ChipRow p) :
    Semantics.StateMsg.pcBits (statePullMessage row) =
      Soundness.rcvPcOf (stateAccess row.view) := by
  simp only [Semantics.StateMsg.pcBits, Semantics.pcBits, statePullMessage, statePullOfView,
    Soundness.rcvPcOf, Semantics.pcBitsOfVals, stateAccess]

@[simp] theorem statePushMessage_pcBits (row : ChipRow p) :
    Semantics.StateMsg.pcBits (statePushMessage row) =
      Soundness.sndPcOf (stateAccess row.view) := by
  simp [Semantics.StateMsg.pcBits, Semantics.pcBits, statePushMessage, statePushOfView,
    Soundness.sndPcOf, Semantics.pcBitsOfVals, stateAccess]

/-- Exact State emissions for a typed circuit and its semantic row view.  This circuit-level form is
the chip-local audit surface: it avoids dependent projections through `SupportedChip`, while the
descriptor-level `StateEmissionShape` below remains the statement consumed by witness decoding. -/
@[expose] def CircuitStateEmissionShape {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p)) : Prop :=
  ∀ generation data physical,
    let component : Component (ZMod p) := { circuit := circuit, Assumptions := (circuit).Assumptions, generation }
    let env := Environment.fromArray physical data
    let rowView := view (component.rowInput env) (component.rowOutput env)
    component.operations.interactionValuesWith stateChannel.toRaw env =
      [stateChannel.pulledIfValue rowView.is_real (statePullOfView rowView),
       stateChannel.pushedIfValue rowView.is_real (statePushOfView rowView)]

/-- The raw State emission shape expected of one supported instruction row. -/
@[expose] def StateEmissionShape (chip : SupportedChip p) : Prop :=
  ∀ data physical,
    let row := chip.decodeRow data physical
    chip.table.operations.interactionValuesWith stateChannel.toRaw
        (Environment.fromArray physical data) =
      [stateChannel.pulledIfValue row.is_real (statePullMessage row),
       stateChannel.pushedIfValue row.is_real (statePushMessage row)]

/-- The current message and gated successor of one symbolic instruction row.
The current state uses the input columns alone. A jump or branch can read its
successor from witness columns relative to the circuit offset. -/
structure StateWiring (F : Type) (Input : TypeMap) where
  /-- The starting message is read directly from the chip input. -/
  incoming : Input (Expression F) → StateMsg (Expression F)
  /-- The gate and next message can also use cells at the circuit offset. -/
  successor : Receipt.Projection F Input StateMsg

/-- Straight-line instructions advance the PC by four and the clock by eight. -/
@[expose] def StateWiring.ordinary {Input : TypeMap}
    (state : Input (Expression (ZMod p)) → Circuits.Types.CPUState (Expression (ZMod p)))
    (active : Input (Expression (ZMod p)) → Expression (ZMod p)) :
    StateWiring (ZMod p) Input :=
  ⟨fun x => stateMsgOf (state x),
   ⟨fun x _ => active x, fun x _ => Readers.CPUState.nextMsg (Readers.CPUState.sequential (state x) (active x))⟩⟩

/-- Symbolic State wiring for the same instruction registry used by the decoder. -/
@[expose] def stateWiring : (id : InstructionChipId) →
    StateWiring (ZMod p) (supportedChipFor (p := p) id).kind.Inputs
  | .add => .ordinary (·.state) (·.is_real)
  | .addi => .ordinary (·.state) (·.is_real)
  | .addw => .ordinary (·.state) (·.is_real)
  | .sub => .ordinary (·.state) (·.is_real)
  | .subw => .ordinary (·.state) (·.is_real)
  | .bitwise => .ordinary (·.state) (·.is_real)
  | .lt => .ordinary (·.state) (·.is_real)
  | .shiftLeft => .ordinary (·.state) (·.is_real)
  | .shiftRight => .ordinary (·.state) (·.is_real)
  | .jal => ⟨fun x => stateMsgOf x.state, ⟨fun x _ => x.is_real,
      fun x offset => nextStateMsgOf x.state (JalChip.exposedNextPc offset) 8⟩⟩
  | .jalr => ⟨fun x => stateMsgOf x.state, ⟨fun x _ => x.is_real,
      fun x offset => nextStateMsgOf x.state (JalrChip.exposedNextPc offset) 8⟩⟩
  | .branch => ⟨fun x => stateMsgOf x.state, ⟨fun x _ => x.is_real,
      fun x offset => nextStateMsgOf x.state (BranchChip.exposedNextPc offset) 8⟩⟩
  | .uType => .ordinary (·.state) (·.is_real)
  | .loadByte => .ordinary (·.state) LoadByteChip.isReal
  | .loadHalf => .ordinary (·.state) LoadHalfChip.isReal
  | .loadWord => .ordinary (·.state) LoadWordChip.isReal
  | .loadDouble => .ordinary (·.state) (·.is_real)
  | .loadX0 => .ordinary (·.state) LoadX0Chip.isReal
  | .storeByte => .ordinary (·.state) (·.is_real)
  | .storeHalf => .ordinary (·.state) (·.is_real)
  | .storeWord => .ordinary (·.state) (·.is_real)
  | .storeDouble => .ordinary (·.state) (·.is_real)
  | .mul => .ordinary (·.state) (·.is_real)
  | .divRem => .ordinary (·.state) (·.is_real)
  | .aluX0 => .ordinary (·.state) (·.is_real)

/-- The exact symbolic State pair exposed by the original circuit, with its
meaning at every input and offset. This also covers the successor receipt
when the instruction is embedded inside another circuit. -/
structure CircuitStateExposureContract {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (wires : StateWiring (ZMod p) Input) : Prop where
  /-- The circuit exposes both messages, in order, with the same gate. -/
  exposed : ∀ input offset,
    ⟨stateChannel.toRaw,
      [stateChannel.pulledIf (wires.successor.gate input offset) (wires.incoming input),
       stateChannel.pushedIf (wires.successor.gate input offset) (wires.successor.message input offset)].map
        ChannelInteraction.toRaw⟩ ∈ circuit.exposedChannels input offset
  /-- The gate selects exactly the rows marked real by the decoder. -/
  gate : ∀ input offset (env : Environment (ZMod p)),
    Eval.eval env (wires.successor.gate input offset) =
      (view (Eval.eval env input) (Eval.eval env (circuit.output input offset))).is_real
  /-- The incoming message agrees with the decoded row before execution. -/
  pull : ∀ input offset (env : Environment (ZMod p)),
    Eval.eval env (wires.incoming input) =
      statePullOfView (view (Eval.eval env input) (Eval.eval env (circuit.output input offset)))
  /-- The successor agrees with the decoded row after execution. -/
  push : ∀ input offset (env : Environment (ZMod p)),
    Eval.eval env (wires.successor.message input offset) =
      statePushOfView (view (Eval.eval env input) (Eval.eval env (circuit.output input offset)))

/-- Transport a circuit-local emission theorem to the corresponding supported-chip descriptor without
unfolding that descriptor.  This matters for large chips: definitional `change` through a dependent
`SupportedChip` can otherwise normalize the entire circuit before discovering the same equality. -/
theorem stateEmissionShape_of_circuit (kind : ChipKind p)
    (circuit : @GeneralFormalCircuit (ZMod p) kind.Inputs kind.Cols inferInstance
      kind.provableInputs kind.provableCols)
    (generation : @WitnessGeneration.Generation (ZMod p) inferInstance kind.Inputs kind.provableInputs)
    (spec_eq : @GeneralFormalCircuit.Spec (ZMod p) kind.Inputs kind.Cols inferInstance
      kind.provableInputs kind.provableCols circuit = kind.chipSpec)
    (id : InstructionChipId)
    (shape : @CircuitStateEmissionShape p _ kind.Inputs kind.Cols kind.provableInputs
      kind.provableCols circuit kind.view) :
    StateEmissionShape ⟨id, kind, circuit, generation, spec_eq⟩ := by
  exact shape generation

omit [Fact (2 ^ 24 < p)] in
/-- Reduce a chip's State-emission contract to its public Clean exposed-channel interface and three
evaluation facts.  This is the reusable boundary between circuit construction and the semantic row
view: callers never unfold the chip's subcircuit tree, and the theorem still talks about the exact
`Operations.interactionValuesWith` list evaluated by Clean. -/
theorem circuitStateEmissionShape_of_exposure {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    {wires : StateWiring (ZMod p) Input} (contract : CircuitStateExposureContract circuit view wires) :
    CircuitStateEmissionShape circuit view := by
  intro generation data physical
  let component : Component (ZMod p) := { circuit := circuit, Assumptions := (circuit).Assumptions, generation }
  let env := Environment.fromArray physical data
  let inputVar : Var Input (ZMod p) := varFromOffset Input 0
  let offset := size Input
  let rowView := view (component.rowInput env) (component.rowOutput env)
  change component.operations.interactionValuesWith stateChannel.toRaw env =
    [stateChannel.pulledIfValue rowView.is_real (statePullOfView rowView),
     stateChannel.pushedIfValue rowView.is_real (statePushOfView rowView)]
  rw [Operations.interactionValuesWith_eq_map, Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval env)
      (((circuit.main inputVar).operations offset).interactionsWith stateChannel.toRaw) = _
  rw [circuit.interactionsWith_eq_of_mem_exposedChannels inputVar offset _
    (contract.exposed inputVar offset)]
  simp only [List.map_cons, List.map_nil, Channel.eval_pulledIf, Channel.eval_pushedIf]
  rw [contract.gate inputVar offset env, contract.pull inputVar offset env, contract.push inputVar offset env]
  have inputEq : Eval.eval env inputVar = component.rowInput env := by
    exact eval_varFromOffset_valueFromOffset Input 0 env
  have outputEq : Eval.eval env (circuit.output inputVar offset) = component.rowOutput env := by
    simp only [component, Component.rowOutput, circuit_norm]
    rfl
  rw [inputEq, outputEq]

/-- Lift a chip's raw emission contract to the proof-carrying typed decoder. -/
theorem DecodedInstructionRow.stateInteractions_eq
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (contract : StateEmissionShape decoded.chip) :
    decoded.interactionsWith data stateChannel =
      [TypedInteraction.pulledIfValue stateChannel (decoded.toChipRow data).is_real
        (statePullMessage (decoded.toChipRow data)),
       TypedInteraction.pushedIfValue stateChannel (decoded.toChipRow data).is_real
        (statePushMessage (decoded.toChipRow data))] := by
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [DecodedInstructionRow.interactionsWith_raw]
  simpa only [List.map_cons, List.map_nil, TypedInteraction.pulledIfValue_raw,
    TypedInteraction.pushedIfValue_raw, DecodedInstructionRow.environment,
    DecodedInstructionRow.toChipRow] using contract data decoded.physical

/-- One State transition, including its exact physical selector. -/
@[expose] def statePairInteractions (gate : ZMod p) (edge : StateMsg (ZMod p) × StateMsg (ZMod p)) :
    List (TypedInteraction (stateChannel (p := p))) :=
  [TypedInteraction.pulledIfValue stateChannel gate edge.1,
   TypedInteraction.pushedIfValue stateChannel gate edge.2]

omit [Fact (2 ^ 24 < p)] in
/-- Removing disabled State pairs preserves the produced and consumed lists with multiplicity. -/
theorem statePairs_projection {α : Type*} (rows : List α) (gate : α → ZMod p)
    (edge : α → StateMsg (ZMod p) × StateMsg (ZMod p))
    (binary : ∀ row ∈ rows, gate row = 0 ∨ gate row = 1) :
    PairProjection (rows.flatMap fun row => statePairInteractions (gate row) (edge row))
      ((rows.filter fun row => gate row = 1).map edge) := by
  rw [List.map_eq_flatMap]
  apply PairProjection.rows rows gate
  intro row member
  exact PairProjection.gated stateChannel _ (binary row member) (edge row).1 (edge row).2

/-- An active decoded row contributes exactly its semantic successor State message. -/
theorem DecodedInstructionRow.producedStateMessages_of_real
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (contract : StateEmissionShape decoded.chip)
    (real : (decoded.toChipRow data).is_real = 1) :
    producedMessages (decoded.interactionsWith data stateChannel) =
      [statePushMessage (decoded.toChipRow data)] := by
  rw [decoded.stateInteractions_eq data contract, real]
  exact (PairProjection.one stateChannel _ _).produced

/-- An active decoded row consumes exactly its semantic current State message. -/
theorem DecodedInstructionRow.consumedStateMessages_of_real
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (contract : StateEmissionShape decoded.chip)
    (real : (decoded.toChipRow data).is_real = 1) :
    consumedMessages (decoded.interactionsWith data stateChannel) =
      [statePullMessage (decoded.toChipRow data)] := by
  rw [decoded.stateInteractions_eq data contract, real]
  exact (PairProjection.one stateChannel _ _).consumed

/-- The typed State interactions of a decoded row inherit binary multiplicities from its selector. -/
theorem DecodedInstructionRow.stateInteractions_binary
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (contract : StateEmissionShape decoded.chip)
    (binary : (decoded.toChipRow data).is_real = 0 ∨
      (decoded.toChipRow data).is_real = 1) :
    ∀ interaction ∈ decoded.interactionsWith data stateChannel,
      IsBool interaction.mult := by
  rw [decoded.stateInteractions_eq data contract]
  exact (PairProjection.gated stateChannel _ binary _ _).binary

private theorem addChip_stateExposure :
    CircuitStateExposureContract (AddChip.circuit (p := p)) AddChip.rowView (stateWiring .add) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [AddChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, AddChip.rowView, circuit_norm]

private theorem addiChip_stateExposure :
    CircuitStateExposureContract (AddiChip.circuit (p := p)) AddiChip.rowView (stateWiring .addi) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [AddiChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, AddiChip.rowView, circuit_norm]

private theorem addwChip_stateExposure :
    CircuitStateExposureContract (AddwChip.circuit (p := p)) AddwChip.rowView (stateWiring .addw) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [AddwChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, AddwChip.rowView, circuit_norm]

private theorem subChip_stateExposure :
    CircuitStateExposureContract (SubChip.circuit (p := p)) SubChip.rowView (stateWiring .sub) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [SubChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, SubChip.rowView, circuit_norm]

private theorem subwChip_stateExposure :
    CircuitStateExposureContract (SubwChip.circuit (p := p)) SubwChip.rowView (stateWiring .subw) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [SubwChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, SubwChip.rowView, circuit_norm]

private theorem bitwiseChip_stateExposure :
    CircuitStateExposureContract (BitwiseChip.circuit (p := p)) BitwiseChip.rowView (stateWiring .bitwise) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  · intros
    simp [BitwiseChip.circuit, expose, BitwiseChip.exposedStateInteractions,
      Readers.CPUState.stateInteractions, Readers.CPUState.currentMsg, Readers.CPUState.sequential]
  all_goals
    intros
    simp only [BitwiseChip.circuit, statePullOfView, statePushOfView,
      stateAccess,
      stateMsgOf, nextStateMsgOf, BitwiseChip.rowView, circuit_norm]

private theorem ltChip_stateExposure :
    CircuitStateExposureContract (LtChip.circuit (p := p)) LtChip.rowView (stateWiring .lt) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  · intros
    simp [LtChip.circuit, expose, LtChip.exposedStateInteractions,
      Readers.CPUState.stateInteractions, Readers.CPUState.currentMsg, Readers.CPUState.sequential]
  all_goals
    intros
    simp only [LtChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, LtChip.rowView, circuit_norm]

private theorem shiftLeftChip_stateExposure :
    CircuitStateExposureContract (ShiftLeftChip.circuit (p := p)) ShiftLeftChip.rowView (stateWiring .shiftLeft) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp [ShiftLeftChip.circuit, ShiftLeftChip.stateExposure, Readers.CPUState.exposedState,
      Readers.CPUState.stateInteractions, Readers.CPUState.currentMsg, Readers.CPUState.nextMsg,
      statePullOfView, statePushOfView, stateAccess, stateMsgOf, nextStateMsgOf,
      ShiftLeftChip.rowView, circuit_norm]

private theorem shiftRightChip_stateExposure :
    CircuitStateExposureContract (ShiftRightChip.circuit (p := p)) ShiftRightChip.rowView
      (stateWiring .shiftRight) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp [ShiftRightChip.circuit, ShiftRightChip.stateExposure, Readers.CPUState.exposedState,
      Readers.CPUState.stateInteractions, Readers.CPUState.currentMsg, Readers.CPUState.nextMsg,
      statePullOfView, statePushOfView, stateAccess, stateMsgOf, nextStateMsgOf,
      ShiftRightChip.rowView, circuit_norm]

private theorem jalChip_stateExposure :
    CircuitStateExposureContract (JalChip.circuit (p := p)) JalChip.rowView (stateWiring .jal) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  · intros
    simp [JalChip.circuit, expose, JalChip.exposedStateInteractions,
      Readers.CPUState.stateInteractions, Readers.CPUState.currentMsg, Readers.CPUState.nextMsg]
  all_goals
    intros
    simp [JalChip.circuit, statePullOfView,
      statePushOfView, stateAccess, stateMsgOf, nextStateMsgOf,
      JalChip.rowView, circuit_norm]

private theorem jalrChip_stateExposure :
    CircuitStateExposureContract (JalrChip.circuit (p := p)) JalrChip.rowView (stateWiring .jalr) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  · intros
    simp [JalrChip.circuit, expose, JalrChip.exposedStateInteractions,
      Readers.CPUState.stateInteractions, Readers.CPUState.currentMsg, Readers.CPUState.nextMsg]
  all_goals
    intros
    simp [JalrChip.circuit, statePullOfView,
      statePushOfView, stateAccess, stateMsgOf, nextStateMsgOf,
      JalrChip.rowView, circuit_norm]

private theorem branchChip_stateExposure :
    CircuitStateExposureContract (BranchChip.circuit (p := p)) BranchChip.rowView (stateWiring .branch) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp [BranchChip.circuit,
      BranchChip.stateExposure, Readers.CPUState.exposedState,
      Readers.CPUState.stateInteractions, Readers.CPUState.currentMsg,
      Readers.CPUState.nextMsg, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, BranchChip.rowView,
      circuit_norm]

private theorem uTypeChip_stateExposure :
    CircuitStateExposureContract (UTypeChip.circuit (p := p)) UTypeChip.rowView (stateWiring .uType) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  · intros
    simp [UTypeChip.circuit, expose, UTypeChip.exposedStateInteractions,
      Readers.CPUState.stateInteractions, Readers.CPUState.currentMsg, Readers.CPUState.sequential]
  all_goals
    intros
    simp [UTypeChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, UTypeChip.rowView, circuit_norm]

private theorem loadDoubleChip_stateExposure :
    CircuitStateExposureContract (LoadDoubleChip.circuit (p := p)) LoadDoubleChip.rowView
      (stateWiring .loadDouble) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [LoadDoubleChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, LoadDoubleChip.rowView, circuit_norm]

private theorem loadByteChip_stateExposure :
    CircuitStateExposureContract (LoadByteChip.circuit (p := p)) LoadByteChip.rowView (stateWiring .loadByte) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [LoadByteChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, LoadByteChip.rowView, LoadByteChip.isReal,
      circuit_norm]

private theorem loadHalfChip_stateExposure :
    CircuitStateExposureContract (LoadHalfChip.circuit (p := p)) LoadHalfChip.rowView (stateWiring .loadHalf) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [LoadHalfChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, LoadHalfChip.rowView, LoadHalfChip.isReal,
      circuit_norm]

private theorem loadWordChip_stateExposure :
    CircuitStateExposureContract (LoadWordChip.circuit (p := p)) LoadWordChip.rowView (stateWiring .loadWord) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [LoadWordChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, LoadWordChip.rowView, LoadWordChip.isReal,
      circuit_norm]

private theorem loadX0Chip_stateExposure :
    CircuitStateExposureContract (LoadX0Chip.circuit (p := p)) LoadX0Chip.rowView (stateWiring .loadX0) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [LoadX0Chip.circuit, statePullOfView, statePushOfView,
      stateAccess,
      stateMsgOf, nextStateMsgOf, LoadX0Chip.rowView, LoadX0Chip.isReal,
      circuit_norm]

private theorem storeByteChip_stateExposure :
    CircuitStateExposureContract (StoreByteChip.circuit (p := p)) StoreByteChip.rowView (stateWiring .storeByte) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [StoreByteChip.circuit, statePullOfView,
      statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, StoreByteChip.rowView, circuit_norm]

private theorem storeHalfChip_stateExposure :
    CircuitStateExposureContract (StoreHalfChip.circuit (p := p)) StoreHalfChip.rowView (stateWiring .storeHalf) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [StoreHalfChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, StoreHalfChip.rowView, circuit_norm]

private theorem storeWordChip_stateExposure :
    CircuitStateExposureContract (StoreWordChip.circuit (p := p)) StoreWordChip.rowView (stateWiring .storeWord) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [StoreWordChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, StoreWordChip.rowView, circuit_norm]

private theorem storeDoubleChip_stateExposure :
    CircuitStateExposureContract (StoreDoubleChip.circuit (p := p)) StoreDoubleChip.rowView
      (stateWiring .storeDouble) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [StoreDoubleChip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, StoreDoubleChip.rowView, circuit_norm]

private theorem mulChip_stateExposure :
    CircuitStateExposureContract (MulChip.circuit (p := p)) MulChip.rowView (stateWiring .mul) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp [MulChip.circuit, MulChip.exposedStateInteractions,
      MulChip.exposedMemoryInteractions, MulChip.exposedProgramInteractions,
      expose, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, MulChip.rowView, circuit_norm]

private theorem divRemChip_stateExposure :
    CircuitStateExposureContract (DivRemChip.circuit (p := p)) DivRemChip.rowView (stateWiring .divRem) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp [DivRemChip.circuit, DivRemChip.exposedChannels, DivRemChip.stateExposure,
      Readers.CPUState.exposedState,
      Readers.CPUState.stateInteractions, Readers.CPUState.currentMsg, Readers.CPUState.nextMsg,
      statePullOfView, statePushOfView, stateAccess, stateMsgOf, nextStateMsgOf,
      DivRemChip.rowView, circuit_norm]
    all_goals simp only [DivRemChip.Columns.eval_state, DivRemChip.populatedRowAt_state_eq, circuit_norm]

private theorem aluX0Chip_stateExposure :
    CircuitStateExposureContract (AluX0Chip.circuit (p := p)) AluX0Chip.rowView (stateWiring .aluX0) := by
  constructor <;> dsimp only [stateWiring, StateWiring.ordinary]
  all_goals
    intros
    simp only [AluX0Chip.circuit, statePullOfView, statePushOfView, stateAccess,
      stateMsgOf, nextStateMsgOf, AluX0Chip.rowView,
      AluX0Chip.exposedStateInteractions, expose, List.mem_singleton,
      true_or, circuit_norm]

/-- Every instruction uses the same gate and messages in its exposed State
interactions, the decoder and the receipt layer. -/
theorem registeredStateExposure (id : InstructionChipId) :
    let chip := supportedChipFor (p := p) id
    letI := chip.kind.provableInputs
    letI := chip.kind.provableCols
    CircuitStateExposureContract chip.circuit chip.kind.view (stateWiring id) := by
  cases id with
  | add => exact addChip_stateExposure
  | addi => exact addiChip_stateExposure
  | addw => exact addwChip_stateExposure
  | sub => exact subChip_stateExposure
  | subw => exact subwChip_stateExposure
  | bitwise => exact bitwiseChip_stateExposure
  | lt => exact ltChip_stateExposure
  | shiftLeft => exact shiftLeftChip_stateExposure
  | shiftRight => exact shiftRightChip_stateExposure
  | jal => exact jalChip_stateExposure
  | jalr => exact jalrChip_stateExposure
  | branch => exact branchChip_stateExposure
  | uType => exact uTypeChip_stateExposure
  | loadByte => exact loadByteChip_stateExposure
  | loadHalf => exact loadHalfChip_stateExposure
  | loadWord => exact loadWordChip_stateExposure
  | loadDouble => exact loadDoubleChip_stateExposure
  | loadX0 => exact loadX0Chip_stateExposure
  | storeByte => exact storeByteChip_stateExposure
  | storeHalf => exact storeHalfChip_stateExposure
  | storeWord => exact storeWordChip_stateExposure
  | storeDouble => exact storeDoubleChip_stateExposure
  | mul => exact mulChip_stateExposure
  | divRem => exact divRemChip_stateExposure
  | aluX0 => exact aluX0Chip_stateExposure

/-- Every descriptor in the single supported-machine registry emits exactly one gated State pull and
one gated State push, with payloads equal to its semantic `RowView`.  This is the registry-level
contract consumed by deterministic witness decoding. -/
theorem supportedChip_stateEmissionShape (chip : SupportedChip p)
    (chipMem : chip ∈ supportedChips (p := p)) : StateEmissionShape chip := by
  rw [supportedChips_eq_map] at chipMem
  obtain ⟨id, _, rfl⟩ := List.mem_map.mp chipMem
  let chip := supportedChipFor (p := p) id
  let := chip.kind.provableInputs
  let := chip.kind.provableCols
  exact stateEmissionShape_of_circuit chip.kind chip.circuit chip.generation chip.spec_eq chip.id
    (circuitStateEmissionShape_of_exposure chip.circuit chip.kind.view (registeredStateExposure id))

/-- Every row produced by the canonical typed decoder inherits the exact State-emission contract from
its retained supported-chip descriptor. -/
theorem DecodedInstructionRow.stateEmissionShape_of_mem
    (decoded : DecodedInstructionRow p) (tables : List (Table (ZMod p)))
    (decodedMem : decoded ∈ decodedInstructionRows (p := p) tables) :
    StateEmissionShape decoded.chip :=
  supportedChip_stateEmissionShape decoded.chip
    (decodedInstructionRows_chip_mem tables decodedMem)

/-- Canonically decoded rows expose their actual Clean State interactions as the semantic pull/push
pair, without an existential trace or a hand-written interaction shadow. -/
theorem DecodedInstructionRow.stateInteractions_eq_of_mem
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (tables : List (Table (ZMod p)))
    (decodedMem : decoded ∈ decodedInstructionRows (p := p) tables) :
    decoded.interactionsWith data stateChannel =
      [TypedInteraction.pulledIfValue stateChannel (decoded.toChipRow data).is_real
        (statePullMessage (decoded.toChipRow data)),
       TypedInteraction.pushedIfValue stateChannel (decoded.toChipRow data).is_real
        (statePushMessage (decoded.toChipRow data))] :=
  decoded.stateInteractions_eq data (decoded.stateEmissionShape_of_mem tables decodedMem)

omit [Fact (2 ^ 24 < p)] in
/-- Evaluation commutes with the final-boundary State projection. -/
private theorem eval_finalBoundaryStateMessage (env : Environment (ZMod p))
    (input : Var SP1PublicIO (ZMod p)) :
    Eval.eval env
      (⟨input.final_clk_high, input.final_clk_low, input.final_pc0, input.final_pc1,
        input.final_pc2⟩ : StateMsg (Expression (ZMod p))) =
      ⟨(Eval.eval env input).final_clk_high, (Eval.eval env input).final_clk_low,
        (Eval.eval env input).final_pc0, (Eval.eval env input).final_pc1,
        (Eval.eval env input).final_pc2⟩ := by
  simp only [circuit_norm]

omit [Fact (2 ^ 24 < p)] in
/-- Evaluation commutes with the initial-boundary State projection. -/
private theorem eval_initialBoundaryStateMessage (env : Environment (ZMod p))
    (input : Var SP1PublicIO (ZMod p)) :
    Eval.eval env
      (⟨input.init_clk_high, input.init_clk_low, input.init_pc0, input.init_pc1,
        input.init_pc2⟩ : StateMsg (Expression (ZMod p))) =
      ⟨(Eval.eval env input).init_clk_high, (Eval.eval env input).init_clk_low,
        (Eval.eval env input).init_pc0, (Eval.eval env input).init_pc1,
        (Eval.eval env input).init_pc2⟩ := by
  simp only [circuit_norm]

/-- The public verifier contributes exactly the public final pull followed by the public initial push. -/
theorem stateVerifier_stateInteractions
    (input : SP1PublicIO (ZMod p)) (data : ProverData (ZMod p)) :
    typedInteractionValuesWith (sp1StateVerifierProgram (p := p)).circuitOperations stateChannel
      (Environment.fromInput input data) =
      [TypedInteraction.pulledIfValue stateChannel 1
        ⟨input.final_clk_high, input.final_clk_low,
          input.final_pc0, input.final_pc1,
          input.final_pc2⟩,
       TypedInteraction.pushedIfValue stateChannel 1
        ⟨input.init_clk_high, input.init_clk_low,
          input.init_pc0, input.init_pc1,
          input.init_pc2⟩] := by
  have inputEval : Eval.eval (Environment.fromInput input data)
      (varFromOffset SP1PublicIO 0 : Var SP1PublicIO (ZMod p)) = input :=
    ProvableType.Clean.eval_fromInput_varFromOffset_zero input data
  have finalEval : Eval.eval (Environment.fromInput input data)
      (⟨(varFromOffset SP1PublicIO 0 : Var SP1PublicIO (ZMod p)).final_clk_high,
        (varFromOffset SP1PublicIO 0 : Var SP1PublicIO (ZMod p)).final_clk_low,
        (varFromOffset SP1PublicIO 0 : Var SP1PublicIO (ZMod p)).final_pc0,
        (varFromOffset SP1PublicIO 0 : Var SP1PublicIO (ZMod p)).final_pc1,
        (varFromOffset SP1PublicIO 0 : Var SP1PublicIO (ZMod p)).final_pc2⟩ :
        StateMsg (Expression (ZMod p))) =
      (⟨input.final_clk_high, input.final_clk_low,
        input.final_pc0, input.final_pc1,
        input.final_pc2⟩ : StateMsg (ZMod p)) := by
    rw [eval_finalBoundaryStateMessage, inputEval]
  have initialEval : Eval.eval (Environment.fromInput input data)
      (⟨(varFromOffset SP1PublicIO 0 : Var SP1PublicIO (ZMod p)).init_clk_high,
        (varFromOffset SP1PublicIO 0 : Var SP1PublicIO (ZMod p)).init_clk_low,
        (varFromOffset SP1PublicIO 0 : Var SP1PublicIO (ZMod p)).init_pc0,
        (varFromOffset SP1PublicIO 0 : Var SP1PublicIO (ZMod p)).init_pc1,
        (varFromOffset SP1PublicIO 0 : Var SP1PublicIO (ZMod p)).init_pc2⟩ :
        StateMsg (Expression (ZMod p))) =
      (⟨input.init_clk_high, input.init_clk_low,
        input.init_pc0, input.init_pc1,
        input.init_pc2⟩ : StateMsg (ZMod p)) := by
    rw [eval_initialBoundaryStateMessage, inputEval]
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [typedInteractionValuesWith_raw, Operations.interactionValuesWith_eq_map]
  simp only [Operations.interactionsWith, sp1StateVerifierProgram]
  change List.map (AbstractInteraction.eval (Environment.fromInput input data))
      (((sp1StateVerifierMain
        (varFromOffset SP1PublicIO 0 : Var SP1PublicIO (ZMod p))).operations
          (size SP1PublicIO)).interactionsWith stateChannel.toRaw) = _
  rw [sp1StateVerifierMain_stateInteractions]
  simp only [List.map_cons, List.map_nil]
  rw [Channel.eval_pulled, Channel.eval_pushed, finalEval, initialEval]
  rfl

/-- The decoded instruction prefix's State interactions are exactly the flattened semantic row pairs. -/
theorem decodedWitnessStateInteractions_eq
    (data : ProverData (ZMod p)) (tables : List (Table (ZMod p))) :
    decodedWitnessInstructionInteractionsWith data tables stateChannel =
      (decodedInstructionRows (p := p) tables).flatMap fun decoded =>
        [TypedInteraction.pulledIfValue stateChannel (decoded.toChipRow data).is_real
          (statePullMessage (decoded.toChipRow data)),
         TypedInteraction.pushedIfValue stateChannel (decoded.toChipRow data).is_real
          (statePushMessage (decoded.toChipRow data))] := by
  unfold decodedWitnessInstructionInteractionsWith decodedInstructionInteractionsWith
  apply List.flatMap_congr
  intro decoded decodedMem
  exact decoded.stateInteractions_eq_of_mem data tables decodedMem

/-- Exact State-channel decomposition of the whole ensemble witness: public boundary pair, the
deterministic decoder's instruction pairs, StateBump canonicalization pairs, and the
HALT and syscall transition pairs. -/
theorem typedEnsembleStateInteractions_eq
    (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    typedEnsembleInteractionsWith witness stateChannel =
      [TypedInteraction.pulledIfValue stateChannel 1
        ⟨witness.publicInput.final_clk_high, witness.publicInput.final_clk_low,
          witness.publicInput.final_pc0, witness.publicInput.final_pc1,
          witness.publicInput.final_pc2⟩,
       TypedInteraction.pushedIfValue stateChannel 1
        ⟨witness.publicInput.init_clk_high, witness.publicInput.init_clk_low,
          witness.publicInput.init_pc0, witness.publicInput.init_pc1,
          witness.publicInput.init_pc2⟩] ++
        ((decodedInstructionRows (p := p) witness.tables).flatMap fun decoded =>
          [TypedInteraction.pulledIfValue stateChannel
            (decoded.toChipRow witness.data).is_real
            (statePullMessage (decoded.toChipRow witness.data)),
           TypedInteraction.pushedIfValue stateChannel
            (decoded.toChipRow witness.data).is_real
            (statePushMessage (decoded.toChipRow witness.data))]) ++
        (((stateBumpTable witness).table.flatMap fun row =>
          [TypedInteraction.pulledIfValue stateChannel
            (stateBumpRow witness.data row).is_real
            (StateBumpChip.pulledMessage (stateBumpRow witness.data row)),
           TypedInteraction.pushedIfValue stateChannel
            (stateBumpRow witness.data row).is_real
            (StateBumpChip.pushedMessage (stateBumpRow witness.data row))]) ++
        (((haltTable witness).table.flatMap fun row =>
          [TypedInteraction.pulledIfValue stateChannel
            (haltRow witness.data row).is_real
            (HaltChip.statePulledMessage (haltRow witness.data row)),
           TypedInteraction.pushedIfValue stateChannel
            (haltRow witness.data row).is_real
            (HaltChip.statePushedMessage (haltRow witness.data row))]) ++
        ((syscallInstrsTable witness).table.flatMap fun row =>
          [TypedInteraction.pulledIfValue stateChannel
            (syscallInstrsRow witness.data row).is_real
            (SyscallInstrsChip.statePulledMessage
              (syscallInstrsRow witness.data row)),
           TypedInteraction.pushedIfValue stateChannel
            (syscallInstrsRow witness.data row).is_real
            (SyscallInstrsChip.statePushedMessage
              (syscallInstrsRow witness.data row))]))) := by
  have verifier := stateVerifier_stateInteractions witness.publicInput witness.data
  change typedInteractionValuesWith (sp1Ensemble (p := p)).verifierOperations stateChannel
    witness.data.publicEnvironment = _ at verifier
  rw [typedEnsembleInteractionsWith_partition, verifier,
    decodedWitnessStateInteractions_eq]
  rw [providerInteractions_eq_suffix witness stateChannel _ sp1ProviderTables_stateChannel_not_mem,
    ← show stateBumpIndex = instructionTableCount + stateSilentProviderTableCount from rfl,
    tables_drop_stateBumpIndex, List.flatMap_cons,
    List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    stateBumpTable_typedState, haltTable_typedState, syscallInstrsTable_typedState]

/-- Halt rows' selector booleanity from witness constraints alone (the shallow inline gate; the
full `haltTable_spec` would need memory grounding, which the State layer must not assume). -/
theorem witness_haltRows_selectorBinary
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) :
    ∀ row ∈ (haltTable witness).table,
      (haltRow witness.data row).is_real = 0 ∨
        (haltRow witness.data row).is_real = 1 := by
  have tableMem : haltTable witness ∈ witness.tables :=
    haltTableSlot.table_mem witness
  have tableConstraints : (haltTable witness).Constraints :=
    constraints _ tableMem
  intro row rowMem
  have rowConstraints := tableConstraints row rowMem
  rw [Table.environment, haltTable_data, haltTable_component] at rowConstraints
  have shallow := shallowConstraints_of_componentConstraints (HaltChip.circuit (p := p))
    (Environment.fromArray row witness.data) rowConstraints
  have binary := HaltChip.selectorBinary_of_shallow (varFromOffset HaltChip.Inputs 0)
    (size HaltChip.Inputs) _ shallow
  have crossing : (haltRow witness.data row).is_real =
      Expression.eval (Environment.fromArray row witness.data)
        (varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs (ZMod p)).is_real := by
    rw [haltRow_eq]
    simp only [circuit_norm]
  rw [crossing]
  exact binary

/-- Physical constraints force every syscall row's selector binary. -/
theorem witness_syscallInstrsRows_selectorBinary
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) :
    ∀ row ∈ (syscallInstrsTable witness).table,
      (syscallInstrsRow witness.data row).is_real = 0 ∨
        (syscallInstrsRow witness.data row).is_real = 1 := by
  have tableMem : syscallInstrsTable witness ∈ witness.tables :=
    syscallInstrsTableSlot.table_mem witness
  have tableConstraints : (syscallInstrsTable witness).Constraints :=
    constraints _ tableMem
  intro row rowMem
  have rowConstraints := tableConstraints row rowMem
  rw [Table.environment, syscallInstrsTable_data, syscallInstrsTable_component] at rowConstraints
  have shallow := shallowConstraints_of_componentConstraints (SyscallInstrsChip.circuit (p := p))
    (Environment.fromArray row witness.data) rowConstraints
  have binary := SyscallInstrsChip.selectorBinary_of_shallow
    (varFromOffset SyscallInstrsChip.Inputs 0) (size SyscallInstrsChip.Inputs) _ shallow
  have crossing : (syscallInstrsRow witness.data row).is_real =
      Expression.eval (Environment.fromArray row witness.data)
        (varFromOffset SyscallInstrsChip.Inputs 0 :
          Var SyscallInstrsChip.Inputs (ZMod p)).is_real := by
    rw [syscallInstrsRow_eq]
    simp only [circuit_norm]
  rw [crossing]
  exact binary

/-- Physical constraints force every syscall row's `is_halt` selector binary. -/
theorem witness_syscallInstrsRows_haltSelectorBinary
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) :
    ∀ row ∈ (syscallInstrsTable witness).table,
      (syscallInstrsRow witness.data row).is_halt = 0 ∨
        (syscallInstrsRow witness.data row).is_halt = 1 := by
  have tableMem : syscallInstrsTable witness ∈ witness.tables :=
    syscallInstrsTableSlot.table_mem witness
  have tableConstraints : (syscallInstrsTable witness).Constraints :=
    constraints _ tableMem
  intro row rowMem
  have rowConstraints := tableConstraints row rowMem
  rw [Table.environment, syscallInstrsTable_data, syscallInstrsTable_component] at rowConstraints
  have shallow := shallowConstraints_of_componentConstraints (SyscallInstrsChip.circuit (p := p))
    (Environment.fromArray row witness.data) rowConstraints
  have binary := SyscallInstrsChip.haltSelectorBinary_of_shallow
    (varFromOffset SyscallInstrsChip.Inputs 0) (size SyscallInstrsChip.Inputs) _ shallow
  have crossing : (syscallInstrsRow witness.data row).is_halt =
      Expression.eval (Environment.fromArray row witness.data)
        (varFromOffset SyscallInstrsChip.Inputs 0 :
          Var SyscallInstrsChip.Inputs (ZMod p)).is_halt := by
    rw [syscallInstrsRow_eq]
    simp only [circuit_norm]
  rw [crossing]
  exact binary

/-- The semantic State edge carried by one deterministically decoded instruction row. -/
@[expose] noncomputable def decodedStateEdge (data : ProverData (ZMod p))
    (decoded : DecodedInstructionRow p) : StateMsg (ZMod p) × StateMsg (ZMod p) :=
  (statePullMessage (decoded.toChipRow data), statePushMessage (decoded.toChipRow data))

/-- The full witness projects to its public boundary and all four families of active edges.
The projection includes the multiplicity bound for the entire physical ledger. -/
theorem typedEnsembleState_projection
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (binary : ∀ decoded ∈ decodedInstructionRows (p := p) witness.tables,
      (decoded.toChipRow witness.data).is_real = 0 ∨
        (decoded.toChipRow witness.data).is_real = 1)
    (bumpBinary : ∀ row ∈ (stateBumpTable witness).table,
      (stateBumpRow witness.data row).is_real = 0 ∨
        (stateBumpRow witness.data row).is_real = 1)
    (haltBinary : ∀ row ∈ (haltTable witness).table,
      (haltRow witness.data row).is_real = 0 ∨
        (haltRow witness.data row).is_real = 1)
    (syscallBinary : ∀ row ∈ (syscallInstrsTable witness).table,
      (syscallInstrsRow witness.data row).is_real = 0 ∨
        (syscallInstrsRow witness.data row).is_real = 1) :
    PairProjection (typedEnsembleInteractionsWith witness stateChannel)
      ((finalBoundaryStateMessage witness.publicInput, initialBoundaryStateMessage witness.publicInput) ::
      ((realDecodedInstructionRows witness.data witness.tables).map
          (decodedStateEdge witness.data) ++
        ((realStateBumpRows witness).map
          (fun row =>
            (StateBumpChip.pulledMessage (stateBumpRow witness.data row),
             StateBumpChip.pushedMessage (stateBumpRow witness.data row))) ++
         ((realHaltRows witness).map
          (fun row =>
            (HaltChip.statePulledMessage (haltRow witness.data row),
             HaltChip.statePushedMessage (haltRow witness.data row))) ++
          (realSyscallInstrsRows witness).map
          (fun row =>
            (SyscallInstrsChip.statePulledMessage
              (syscallInstrsRow witness.data row),
             SyscallInstrsChip.statePushedMessage
              (syscallInstrsRow witness.data row))))))) := by
  rw [typedEnsembleStateInteractions_eq]
  have boundary := PairProjection.one stateChannel (finalBoundaryStateMessage witness.publicInput)
    (initialBoundaryStateMessage witness.publicInput)
  have ordinary := statePairs_projection _ _ (decodedStateEdge witness.data) binary
  have bump := statePairs_projection _ _ (fun physical =>
    let row := stateBumpRow witness.data physical
    (StateBumpChip.pulledMessage row, StateBumpChip.pushedMessage row)) bumpBinary
  have halt := statePairs_projection _ _ (fun physical =>
    let row := haltRow witness.data physical
    (HaltChip.statePulledMessage row, HaltChip.statePushedMessage row)) haltBinary
  have syscall := statePairs_projection _ _ (fun physical =>
    let row := syscallInstrsRow witness.data physical
    (SyscallInstrsChip.statePulledMessage row, SyscallInstrsChip.statePushedMessage row)) syscallBinary
  exact (boundary.append ordinary).append (bump.append (halt.append syscall))

/-- Clean State balance permutes the endpoints of the decoded instruction, StateBump,
HALT and syscall edges together with the public boundary. -/
theorem realDecodedStateMessages_perm
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (balanced : witness.BalancedChannels)
    (binary : ∀ decoded ∈ decodedInstructionRows (p := p) witness.tables,
      (decoded.toChipRow witness.data).is_real = 0 ∨
        (decoded.toChipRow witness.data).is_real = 1)
    (bumpBinary : ∀ row ∈ (stateBumpTable witness).table,
      (stateBumpRow witness.data row).is_real = 0 ∨
        (stateBumpRow witness.data row).is_real = 1)
    (haltBinary : ∀ row ∈ (haltTable witness).table,
      (haltRow witness.data row).is_real = 0 ∨
        (haltRow witness.data row).is_real = 1)
    (syscallBinary : ∀ row ∈ (syscallInstrsTable witness).table,
      (syscallInstrsRow witness.data row).is_real = 0 ∨
        (syscallInstrsRow witness.data row).is_real = 1) :
    (initialBoundaryStateMessage witness.publicInput ::
      ((realDecodedInstructionRows witness.data witness.tables).map
        (fun decoded => statePushMessage (decoded.toChipRow witness.data)) ++
       ((realStateBumpRows witness).map
        (fun row => StateBumpChip.pushedMessage (stateBumpRow witness.data row)) ++
        ((realHaltRows witness).map
        (fun row => HaltChip.statePushedMessage (haltRow witness.data row)) ++
        (realSyscallInstrsRows witness).map
        (fun row => SyscallInstrsChip.statePushedMessage
          (syscallInstrsRow witness.data row)))))).Perm
    (finalBoundaryStateMessage witness.publicInput ::
      ((realDecodedInstructionRows witness.data witness.tables).map
        (fun decoded => statePullMessage (decoded.toChipRow witness.data)) ++
       ((realStateBumpRows witness).map
        (fun row => StateBumpChip.pulledMessage (stateBumpRow witness.data row)) ++
        ((realHaltRows witness).map
        (fun row => HaltChip.statePulledMessage (haltRow witness.data row)) ++
        (realSyscallInstrsRows witness).map
        (fun row => SyscallInstrsChip.statePulledMessage
          (syscallInstrsRow witness.data row)))))) := by
  classical
  have channelBalanced := typedInteractions_balanced witness balanced stateChannel
    (by simp [sp1Ensemble_channels])
  have projected := typedEnsembleState_projection witness binary bumpBinary haltBinary syscallBinary
  simpa only [List.map_append, List.map_map, List.map_cons, Function.comp_def, decodedStateEdge]
    using projected.balanced_iff.mp channelBalanced

/-- The exact typed State-channel permutation in the endpoint pair-multiset form the goodness
filter consumes: the edge multiset is the active instruction rows' semantic edges together with the
active StateBump rows' canonicalization edges and the active halt row's terminal edge, and the edge
map is the identity on message pairs. -/
theorem realState_endpointBalanced_withBump
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (balanced : witness.BalancedChannels)
    (binary : ∀ decoded ∈ decodedInstructionRows (p := p) witness.tables,
      (decoded.toChipRow witness.data).is_real = 0 ∨
        (decoded.toChipRow witness.data).is_real = 1)
    (bumpBinary : ∀ row ∈ (stateBumpTable witness).table,
      (stateBumpRow witness.data row).is_real = 0 ∨
        (stateBumpRow witness.data row).is_real = 1)
    (haltBinary : ∀ row ∈ (haltTable witness).table,
      (haltRow witness.data row).is_real = 0 ∨
        (haltRow witness.data row).is_real = 1)
    (syscallBinary : ∀ row ∈ (syscallInstrsTable witness).table,
      (syscallInstrsRow witness.data row).is_real = 0 ∨
        (syscallInstrsRow witness.data row).is_real = 1) :
    Multiset.RankedGrounding.EndpointBalanced
      ((↑((realDecodedInstructionRows witness.data witness.tables).map
          (decodedStateEdge witness.data)) +
        (↑((realStateBumpRows witness).map
          (fun row =>
            (StateBumpChip.pulledMessage (stateBumpRow witness.data row),
             StateBumpChip.pushedMessage (stateBumpRow witness.data row)))) +
         (↑((realHaltRows witness).map
          (fun row =>
            (HaltChip.statePulledMessage (haltRow witness.data row),
             HaltChip.statePushedMessage (haltRow witness.data row)))) +
          ↑((realSyscallInstrsRows witness).map
          (fun row =>
            (SyscallInstrsChip.statePulledMessage
              (syscallInstrsRow witness.data row),
             SyscallInstrsChip.statePushedMessage
              (syscallInstrsRow witness.data row))))))) :
        Multiset (StateMsg (ZMod p) × StateMsg (ZMod p)))
      (fun e => e)
      (initialBoundaryStateMessage witness.publicInput)
      (finalBoundaryStateMessage witness.publicInput) := by
  have channelBalanced := typedInteractions_balanced witness balanced stateChannel
    (by simp [sp1Ensemble_channels])
  exact (typedEnsembleState_projection witness binary bumpBinary haltBinary syscallBinary).endpointBalanced
    channelBalanced

/-- Physical witness constraints and Clean balance discharge both selector premises of the
with-bump State endpoint balance.  This is the capstone-facing form: instruction and StateBump
selector booleanity are AIR facts, not extra machine-level assumptions. -/
theorem realState_endpointBalanced_withBump_of_constraints
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints)
    (balanced : witness.BalancedChannels) :
    Multiset.RankedGrounding.EndpointBalanced
      ((↑((realDecodedInstructionRows witness.data witness.tables).map
          (decodedStateEdge witness.data)) +
        (↑((realStateBumpRows witness).map
          (fun row =>
            (StateBumpChip.pulledMessage (stateBumpRow witness.data row),
             StateBumpChip.pushedMessage (stateBumpRow witness.data row)))) +
         (↑((realHaltRows witness).map
          (fun row =>
            (HaltChip.statePulledMessage (haltRow witness.data row),
             HaltChip.statePushedMessage (haltRow witness.data row)))) +
          ↑((realSyscallInstrsRows witness).map
          (fun row =>
            (SyscallInstrsChip.statePulledMessage
              (syscallInstrsRow witness.data row),
             SyscallInstrsChip.statePushedMessage
              (syscallInstrsRow witness.data row))))))) :
        Multiset (StateMsg (ZMod p) × StateMsg (ZMod p)))
      (fun e => e)
      (initialBoundaryStateMessage witness.publicInput)
      (finalBoundaryStateMessage witness.publicInput) :=
  realState_endpointBalanced_withBump witness balanced
    (witness_decodedInstructionRows_selectorBinary witness constraints)
    (witness_stateBumpRows_selectorBinary witness constraints balanced)
    (witness_haltRows_selectorBinary witness constraints)
    (witness_syscallInstrsRows_selectorBinary witness constraints)

end SP1Clean.Soundness
