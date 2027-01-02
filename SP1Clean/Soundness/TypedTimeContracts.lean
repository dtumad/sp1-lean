module

public import SP1Clean.Soundness.SystemTimestamps
import SP1Clean.Soundness.StatePcClass
public import SP1Clean.Soundness.StateChronology
import SP1Clean.Proofs.Chips.SyscallInstrsChip.Ledger
import SP1Clean.Soundness.TypedSelectors
import ToClean.Circuit.SubcircuitProjection

/-! # CPUState clock contracts for the supported instruction chips

Each theorem below pins the actual `Readers.CPUState.circuit` composed by one chip.  The contracts
are deliberately chip-level and syntactic: arithmetic gadgets may be reorganized freely as long as
the chip retains a CPU reader fed by the State columns and active-row selector exposed in its
`RowView`.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness

open Air.Flat Circuit
open SP1Clean.Channels (StateMsg)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

/-- Common proof for chips whose first top-level subcircuit is the ordinary straight-line CPU
reader.  This macro only removes declaration boilerplate; every expansion still proves membership
in that concrete chip's `main` operation list. -/
local macro "firstStraightCPUTimeContract" inputs:term "," circuit:term "," main:term ","
    rowView:term : tactic =>
  `(tactic| (
    unfold CircuitCPUStateTimeContract
    dsimp only
    let input : Var $inputs (ZMod p) := varFromOffset $inputs 0
    let offset := size $inputs
    refine ⟨offset,
      ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]], 8,
        input.is_real⟩, ?_, ?_⟩
    · simp only [input, offset, $circuit:term, $main:term, circuit_norm]
    · intro env
      constructor <;> simp only [input, $circuit:term, $rowView:term, circuit_norm]))

/-- As `firstStraightCPUTimeContract`, for the load chips whose row selector is a named sum of
width flags rather than a single `is_real` column. -/
local macro "widthGatedStraightCPUTimeContract" inputs:term "," circuit:term "," main:term ","
    rowView:term "," isReal:term "," gate:term : tactic =>
  `(tactic| (
    unfold CircuitCPUStateTimeContract
    dsimp only
    let input : Var $inputs (ZMod p) := varFromOffset $inputs 0
    let offset := size $inputs
    refine ⟨offset,
      ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]], 8,
        $gate input⟩, ?_, ?_⟩
    · simp only [input, offset, $circuit:term, $main:term, circuit_norm]
    · intro env
      constructor <;> simp only [input, $rowView:term, $isReal:term, circuit_norm]))

theorem AddChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (AddChip.circuit (p := p)) AddChip.rowView := by
  firstStraightCPUTimeContract AddChip.Inputs, AddChip.circuit, AddChip.main, AddChip.rowView

theorem AddiChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (AddiChip.circuit (p := p)) AddiChip.rowView := by
  firstStraightCPUTimeContract AddiChip.Inputs, AddiChip.circuit, AddiChip.main, AddiChip.rowView

theorem AddwChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (AddwChip.circuit (p := p)) AddwChip.rowView := by
  firstStraightCPUTimeContract AddwChip.Inputs, AddwChip.circuit, AddwChip.main, AddwChip.rowView

theorem SubChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (SubChip.circuit (p := p)) SubChip.rowView := by
  firstStraightCPUTimeContract SubChip.Inputs, SubChip.circuit, SubChip.main, SubChip.rowView

theorem SubwChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (SubwChip.circuit (p := p)) SubwChip.rowView := by
  firstStraightCPUTimeContract SubwChip.Inputs, SubwChip.circuit, SubwChip.main, SubwChip.rowView

theorem BitwiseChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (BitwiseChip.circuit (p := p)) BitwiseChip.rowView := by
  firstStraightCPUTimeContract BitwiseChip.Inputs, BitwiseChip.circuit, BitwiseChip.main,
    BitwiseChip.rowView

theorem LtChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (LtChip.circuit (p := p)) LtChip.rowView := by
  firstStraightCPUTimeContract LtChip.Inputs, LtChip.circuit, LtChip.main, LtChip.rowView

theorem ShiftLeftChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (ShiftLeftChip.circuit (p := p)) ShiftLeftChip.rowView := by
  firstStraightCPUTimeContract ShiftLeftChip.Inputs, ShiftLeftChip.circuit, ShiftLeftChip.main,
    ShiftLeftChip.rowView

-- `ShiftRightChip.main` is the longest operation list in the registry, so this entry recurses deepest
-- when `simp` unfolds that list — but it still runs at the plain default like its ~20 siblings.
-- Measured bracket (128, 256], i.e. 2x headroom under the 512 default; the former 4000 ceiling was a
-- never-measured budget, ~16x over.
theorem ShiftRightChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (ShiftRightChip.circuit (p := p))
      ShiftRightChip.rowView := by
  firstStraightCPUTimeContract ShiftRightChip.Inputs, ShiftRightChip.circuit, ShiftRightChip.main,
    ShiftRightChip.rowView

theorem UTypeChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (UTypeChip.circuit (p := p)) UTypeChip.rowView := by
  unfold CircuitCPUStateTimeContract
  dsimp only
  let input : Var UTypeChip.Inputs (ZMod p) := varFromOffset UTypeChip.Inputs 0
  let offset := size UTypeChip.Inputs
  refine ⟨offset + 7,
    ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]], 8,
      input.is_real⟩, ?_, ?_⟩
  · simp only [input, offset, UTypeChip.circuit, UTypeChip.main, circuit_norm]
  · intro env
    constructor <;> simp only [input, UTypeChip.circuit, UTypeChip.rowView, circuit_norm]

theorem JalChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (JalChip.circuit (p := p)) JalChip.rowView := by
  unfold CircuitCPUStateTimeContract
  dsimp only
  let input : Var JalChip.Inputs (ZMod p) := varFromOffset JalChip.Inputs 0
  let offset := size JalChip.Inputs
  refine ⟨offset + 8,
    ⟨input.state,
      #v[var { index := offset }, var { index := offset + 1 }, var { index := offset + 2 }],
      8, input.is_real⟩, ?_, ?_⟩
  · simp only [input, offset, JalChip.circuit, JalChip.main, circuit_norm]
  · intro env
    constructor <;> simp only [input, JalChip.circuit, JalChip.rowView, circuit_norm]

theorem JalrChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (JalrChip.circuit (p := p)) JalrChip.rowView := by
  unfold CircuitCPUStateTimeContract
  dsimp only
  let input : Var JalrChip.Inputs (ZMod p) := varFromOffset JalrChip.Inputs 0
  let offset := size JalrChip.Inputs
  refine ⟨offset + 9,
    ⟨input.state,
      #v[var { index := offset } - var { index := offset + 8 }, var { index := offset + 1 },
        var { index := offset + 2 }], 8, input.is_real⟩, ?_, ?_⟩
  · simp only [input, offset, JalrChip.circuit, JalrChip.main, circuit_norm]
  · intro env
    constructor <;> simp only [input, JalrChip.circuit, JalrChip.rowView, circuit_norm]

theorem BranchChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (BranchChip.circuit (p := p)) BranchChip.rowView := by
  unfold CircuitCPUStateTimeContract
  dsimp only
  let input : Var BranchChip.Inputs (ZMod p) := varFromOffset BranchChip.Inputs 0
  let offset := size BranchChip.Inputs
  refine ⟨offset + 14,
    ⟨input.state,
      #v[var { index := offset + 11 }, var { index := offset + 12 },
        var { index := offset + 13 }], 8, input.is_real⟩, ?_, ?_⟩
  · simp only [input, offset, BranchChip.circuit, BranchChip.main, circuit_norm]
  · intro env
    constructor <;> simp only [input, BranchChip.circuit, BranchChip.rowView, circuit_norm]

theorem LoadByteChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (LoadByteChip.circuit (p := p))
      LoadByteChip.rowView := by
  widthGatedStraightCPUTimeContract LoadByteChip.Inputs, LoadByteChip.circuit, LoadByteChip.main,
    LoadByteChip.rowView, LoadByteChip.isReal, (fun input => input.is_lb + input.is_lbu)

theorem LoadHalfChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (LoadHalfChip.circuit (p := p))
      LoadHalfChip.rowView := by
  widthGatedStraightCPUTimeContract LoadHalfChip.Inputs, LoadHalfChip.circuit, LoadHalfChip.main,
    LoadHalfChip.rowView, LoadHalfChip.isReal, (fun input => input.is_lh + input.is_lhu)

theorem LoadWordChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (LoadWordChip.circuit (p := p))
      LoadWordChip.rowView := by
  widthGatedStraightCPUTimeContract LoadWordChip.Inputs, LoadWordChip.circuit, LoadWordChip.main,
    LoadWordChip.rowView, LoadWordChip.isReal, (fun input => input.is_lw + input.is_lwu)

theorem LoadX0Chip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (LoadX0Chip.circuit (p := p)) LoadX0Chip.rowView := by
  widthGatedStraightCPUTimeContract LoadX0Chip.Inputs, LoadX0Chip.circuit, LoadX0Chip.main,
    LoadX0Chip.rowView, LoadX0Chip.isReal, (fun input => input.is_lb + input.is_lbu + input.is_lh + input.is_lhu
      + input.is_lw + input.is_lwu + input.is_ld)

theorem LoadDoubleChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (LoadDoubleChip.circuit (p := p))
      LoadDoubleChip.rowView := by
  firstStraightCPUTimeContract LoadDoubleChip.Inputs, LoadDoubleChip.circuit,
    LoadDoubleChip.main, LoadDoubleChip.rowView

theorem StoreByteChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (StoreByteChip.circuit (p := p))
      StoreByteChip.rowView := by
  firstStraightCPUTimeContract StoreByteChip.Inputs, StoreByteChip.circuit, StoreByteChip.main,
    StoreByteChip.rowView

theorem StoreHalfChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (StoreHalfChip.circuit (p := p))
      StoreHalfChip.rowView := by
  firstStraightCPUTimeContract StoreHalfChip.Inputs, StoreHalfChip.circuit, StoreHalfChip.main,
    StoreHalfChip.rowView

theorem StoreWordChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (StoreWordChip.circuit (p := p))
      StoreWordChip.rowView := by
  firstStraightCPUTimeContract StoreWordChip.Inputs, StoreWordChip.circuit, StoreWordChip.main,
    StoreWordChip.rowView

theorem StoreDoubleChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (StoreDoubleChip.circuit (p := p))
      StoreDoubleChip.rowView := by
  firstStraightCPUTimeContract StoreDoubleChip.Inputs, StoreDoubleChip.circuit,
    StoreDoubleChip.main, StoreDoubleChip.rowView

theorem MulChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (MulChip.circuit (p := p)) MulChip.rowView := by
  firstStraightCPUTimeContract MulChip.Inputs, MulChip.circuit, MulChip.main, MulChip.rowView

theorem DivRemChip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (DivRemChip.circuit (p := p)) DivRemChip.rowView := by
  unfold CircuitCPUStateTimeContract
  dsimp only
  let input : Var DivRemChip.Inputs (ZMod p) := varFromOffset DivRemChip.Inputs 0
  let offset := size DivRemChip.Inputs
  refine ⟨offset + 210,
    ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]], 8,
      input.is_real⟩, ?_, ?_⟩
  · -- The CPU reader is the first composed subcircuit of the rewired `main` (the whole witness
    -- stream precedes it, hence the `offset + 210`).
    simp only [input, offset, DivRemChip.circuit, DivRemChip.main, circuit_norm]
    right
    simp only [DivRemChip.constrainRow, circuit_norm]
  · intro env
    constructor <;>
      simp only [input, DivRemChip.circuit, DivRemChip.rowView, circuit_norm]
    all_goals simp only [DivRemChip.Columns.eval_state, DivRemChip.populatedRowAt_state_eq, circuit_norm]

theorem AluX0Chip.cpuStateTimeContract :
    CircuitCPUStateTimeContract (p := p) (AluX0Chip.circuit (p := p)) AluX0Chip.rowView := by
  firstStraightCPUTimeContract AluX0Chip.Inputs, AluX0Chip.circuit, AluX0Chip.main,
    AluX0Chip.rowView

/-! ## Registry and decoded-witness consequences -/

/-- A supported descriptor's physical Byte guarantees force its active semantic State edge to
advance by exactly eight natural-number ticks. -/
@[expose] def StateTimeConstraintShape (chip : SupportedChip p) : Prop :=
  ∀ data physical,
    let env := Environment.fromArray physical data
    let row := chip.decodeRow data physical
    chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw env →
      row.is_real = 1 →
        Semantics.StateMsg.timeNat (statePushMessage row) =
          Semantics.StateMsg.timeNat (statePullMessage row) + 8 ∧
          Semantics.activeClockPhase (Semantics.StateMsg.timeNat (statePullMessage row)) ∧
          (statePullMessage row).clk_low.val < 2 ^ 24

/-- Transport a circuit-local clock theorem to its supported descriptor without unfolding the
dependent registry record. -/
theorem stateTimeConstraintShape_of_circuit (kind : ChipKind p)
    (circuit : @GeneralFormalCircuit (ZMod p) kind.Inputs kind.Cols inferInstance
      kind.provableInputs kind.provableCols)
    (generation : @WitnessGeneration.Generation (ZMod p) inferInstance kind.Inputs kind.provableInputs)
    (spec_eq : @GeneralFormalCircuit.Spec (ZMod p) kind.Inputs kind.Cols inferInstance
      kind.provableInputs kind.provableCols circuit = kind.chipSpec)
    (id : InstructionChipId)
    (shape : @CircuitStateTimeStep p _ kind.Inputs kind.Cols kind.provableInputs
      kind.provableCols circuit kind.view) :
    StateTimeConstraintShape ⟨id, kind, circuit, generation, spec_eq⟩ := by
  let := kind.provableInputs
  let := kind.provableCols
  intro data physical
  dsimp only
  intro guarantees real
  exact shape.step _ data physical guarantees real

/-- Registry-case boilerplate: install the descriptor's retained dependent instances and turn its
concrete CPU-reader contract into the uniform physical-row clock theorem. -/
local macro "timeRegistryCase " kind:term ", " contract:term : tactic =>
  `(tactic| (
    let _inputs := ($kind:term).provableInputs
    let _cols := ($kind:term).provableCols
    apply stateTimeConstraintShape_of_circuit
    apply circuitStateTimeStep_of_cpuStateContract
    exact $contract:term))

/-- Every chip in the stable supported-machine registry derives strict clock progress from its own
physical CPU reader and the Byte channel. -/
theorem supportedChip_stateTimeConstraintShape (chip : SupportedChip p)
    (chipMem : chip ∈ supportedChips (p := p)) : StateTimeConstraintShape chip := by
  fin_cases chipMem
  · timeRegistryCase (AddChip.kind (p := p)), (AddChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (AddiChip.kind (p := p)), (AddiChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (AddwChip.kind (p := p)), (AddwChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (SubChip.kind (p := p)), (SubChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (SubwChip.kind (p := p)), (SubwChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (BitwiseChip.kind (p := p)), (BitwiseChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (LtChip.kind (p := p)), (LtChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (ShiftLeftChip.kind (p := p)),
      (ShiftLeftChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (ShiftRightChip.kind (p := p)),
      (ShiftRightChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (JalChip.kind (p := p)), (JalChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (JalrChip.kind (p := p)), (JalrChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (BranchChip.kind (p := p)), (BranchChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (UTypeChip.kind (p := p)), (UTypeChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (LoadByteChip.kind (p := p)),
      (LoadByteChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (LoadHalfChip.kind (p := p)),
      (LoadHalfChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (LoadWordChip.kind (p := p)),
      (LoadWordChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (LoadDoubleChip.kind (p := p)),
      (LoadDoubleChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (LoadX0Chip.kind (p := p)), (LoadX0Chip.cpuStateTimeContract (p := p))
  · timeRegistryCase (StoreByteChip.kind (p := p)),
      (StoreByteChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (StoreHalfChip.kind (p := p)),
      (StoreHalfChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (StoreWordChip.kind (p := p)),
      (StoreWordChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (StoreDoubleChip.kind (p := p)),
      (StoreDoubleChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (MulChip.kind (p := p)), (MulChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (DivRemChip.kind (p := p)), (DivRemChip.cpuStateTimeContract (p := p))
  · timeRegistryCase (AluX0Chip.kind (p := p)), (AluX0Chip.cpuStateTimeContract (p := p))

/-- One canonical decoded row inherits exact clock progress from its retained descriptor and the
Byte guarantees of that exact physical row. -/
theorem DecodedInstructionRow.stateTimeStep_of_byteGuarantees
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (tables : List (Table (ZMod p)))
    (decodedMem : decoded ∈ decodedInstructionRows (p := p) tables)
    (guarantees : decoded.chip.table.operations.ChannelGuarantees
      Channels.byteChannel.toRaw (decoded.environment data))
    (real : (decoded.toChipRow data).is_real = 1) :
    Semantics.StateMsg.timeNat (decodedStateEdge data decoded).2 =
      Semantics.StateMsg.timeNat (decodedStateEdge data decoded).1 + 8 ∧
      Semantics.activeClockPhase (Semantics.StateMsg.timeNat (decodedStateEdge data decoded).1) ∧
      (decodedStateEdge data decoded).1.clk_low.val < 2 ^ 24 := by
  exact supportedChip_stateTimeConstraintShape decoded.chip
    (decodedInstructionRows_chip_mem tables decodedMem) data decoded.physical guarantees real

/-- Finished Byte-channel grounding specializes to every row of the canonical typed instruction
decoder. -/
theorem decodedInstructionRow_byteGuarantees
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels)
    (decoded : DecodedInstructionRow p)
    (decodedMem : decoded ∈ decodedInstructionRows (p := p) witness.tables) :
    decoded.chip.table.operations.ChannelGuarantees Channels.byteChannel.toRaw
      (decoded.environment witness.data) := by
  apply channelGuarantees_of_mem_decodeInstructionTables witness.data Channels.byteChannel.toRaw
    (witness_instructionTables_aligned witness)
    (fun table member => witness.same_data table (List.mem_of_mem_take member))
  · intro table tableMem
    exact ((sp1_finishedChannel_guarantees witness constraints balanced).2 table
      (List.mem_of_mem_take tableMem)).1
  · exact decodedMem

/-- Every active canonical instruction row advances its decoded State time by exactly eight. -/
theorem witness_realDecodedInstructionRows_timeStep
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels) :
    ∀ decoded ∈ realDecodedInstructionRows witness.data witness.tables,
      Semantics.StateMsg.timeNat (decodedStateEdge witness.data decoded).2 =
        Semantics.StateMsg.timeNat (decodedStateEdge witness.data decoded).1 + 8 := by
  intro decoded decodedMem
  rw [realDecodedInstructionRows, List.mem_filter] at decodedMem
  simp only [decide_eq_true_eq] at decodedMem
  exact (decoded.stateTimeStep_of_byteGuarantees witness.data witness.tables decodedMem.1
    (decodedInstructionRow_byteGuarantees witness constraints balanced decoded decodedMem.1)
    decodedMem.2).1

private theorem halt_cpu_subcircuit_mem :
    (⟨size HaltChip.Inputs, (Readers.CPUState.circuit (p := p)).toSubcircuit
      (size HaltChip.Inputs)
      ⟨(varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs (ZMod p)).state, #v[1, 0, 0], 264,
        (varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs (ZMod p)).is_real⟩⟩ :
      (n : ℕ) ×' Subcircuit (ZMod p) n) ∈
    ((HaltChip.main (varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs (ZMod p))).operations
      (size HaltChip.Inputs)).subcircuits := by
  simp only [HaltChip.main, circuit_norm]

/-- The composed `CPUState` reader's two clock byte bounds at one active halt row, extracted from
the finished Byte channel (split from `witness_realHaltRows_timeStep` for the declaration
elaboration budget). -/
theorem haltRow_cpuState_bounds_of_component
    (table : Table (ZMod p)) (data : ProverData (ZMod p)) (component : table.component = HaltChip.component)
    (sameData : table.data = data)
    (byteGuarantees : table.ChannelGuarantees Channels.byteChannel.toRaw)
    {row : Array (ZMod p)} (rowMem : row ∈ table.table)
    (real : (haltRow data row).is_real = 1) :
    (((haltRow data row).state.clk_0_16 - 1) * (8 : ZMod p)⁻¹).val < 2 ^ 13 ∧
      (haltRow data row).state.clk_16_24.val < 2 ^ 8 := by
  set env := Environment.fromArray row data with envDef
  have opsGuarantees : table.component.operations.ChannelGuarantees
      Channels.byteChannel.toRaw env := by
    simpa only [env, Table.environment, sameData] using byteGuarantees row rowMem
  rw [component] at opsGuarantees
  have rowGuarantees :=
    (Component.channelGuarantees_iff env Channels.byteChannel.toRaw).mp opsGuarantees
  set inputVar : Var HaltChip.Inputs (ZMod p) := varFromOffset HaltChip.Inputs 0 with inputVarDef
  set cpuInput : Var Readers.CPUState.Inputs (ZMod p) :=
    ⟨inputVar.state, #v[1, 0, 0], 264, inputVar.is_real⟩ with cpuInputDef
  have cpuMem : (⟨size HaltChip.Inputs,
      (Readers.CPUState.circuit (p := p)).toSubcircuit (size HaltChip.Inputs) cpuInput⟩ :
        (n : ℕ) ×' Subcircuit (ZMod p) n) ∈
      (HaltChip.component (p := p)).rowOperations.subcircuits := by
    rw [Component.rowOperations, cpuInputDef, inputVarDef]
    exact halt_cpu_subcircuit_mem
  have cpuGuarantees := channelGuarantees_subcircuit_of_mem Channels.byteChannel.toRaw env
    (HaltChip.component (p := p)).rowOperations
    ((Readers.CPUState.circuit (p := p)).toSubcircuit (size HaltChip.Inputs) cpuInput) cpuMem
    rowGuarantees
  have crossing : (haltRow data row).is_real =
      Expression.eval env cpuInput.is_real := by
    rw [cpuInputDef]
    rw [haltRow_eq, inputVarDef]
    simp only [circuit_norm]
    rw [envDef]
  have realEval : Expression.eval env cpuInput.is_real = 1 := crossing ▸ real
  obtain ⟨clk0B, clk1B⟩ := Readers.CPUState.bounds_of_byteGuarantees cpuInput
    (size HaltChip.Inputs) env cpuGuarantees realEval
  have e0 : Expression.eval env cpuInput.cols.clk_0_16 =
      (haltRow data row).state.clk_0_16 := by
    rw [haltRow_eq, show cpuInput.cols = inputVar.state from rfl, inputVarDef]
    simp only [circuit_norm]
    rw [envDef]
  have e1 : Expression.eval env cpuInput.cols.clk_16_24 =
      (haltRow data row).state.clk_16_24 := by
    rw [haltRow_eq, show cpuInput.cols = inputVar.state from rfl, inputVarDef]
    simp only [circuit_norm]
    rw [envDef]
  rw [e0] at clk0B
  rw [e1] at clk1B
  exact ⟨clk0B, clk1B⟩

/-- Specialize the component-local clock bounds to the legacy assembly. -/
private theorem haltRow_cpuState_bounds
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels)
    {row : Array (ZMod p)} (rowMem : row ∈ realHaltRows witness) :
    (((haltRow witness.data row).state.clk_0_16 - 1) * (8 : ZMod p)⁻¹).val < 2 ^ 13 ∧
      (haltRow witness.data row).state.clk_16_24.val < 2 ^ 8 := by
  obtain ⟨member, real⟩ := mem_realHaltRows witness rowMem
  exact haltRow_cpuState_bounds_of_component (haltTable witness) witness.data (haltTable_component witness) (haltTable_data witness)
    ((sp1_finishedChannel_guarantees witness constraints balanced).2 _
      (haltTableSlot.table_mem witness)).1
    member real

private theorem syscall_cpu_subcircuit_mem :
    (⟨size SyscallInstrsChip.Inputs, (Readers.CPUState.circuit (p := p)).toSubcircuit
      (size SyscallInstrsChip.Inputs)
      ⟨(varFromOffset SyscallInstrsChip.Inputs 0 :
          Var SyscallInstrsChip.Inputs (ZMod p)).state,
        (varFromOffset SyscallInstrsChip.Inputs 0 :
          Var SyscallInstrsChip.Inputs (ZMod p)).next_pc, 264,
        (varFromOffset SyscallInstrsChip.Inputs 0 :
          Var SyscallInstrsChip.Inputs (ZMod p)).is_real⟩⟩ :
      (n : ℕ) ×' Subcircuit (ZMod p) n) ∈
    ((SyscallInstrsChip.main
        (varFromOffset SyscallInstrsChip.Inputs 0 : Var SyscallInstrsChip.Inputs (ZMod p))).operations
      (size SyscallInstrsChip.Inputs)).subcircuits := by
  simp only [SyscallInstrsChip.main, circuit_norm]

/-- The composed `CPUState` reader's two clock byte bounds at one active syscall row, from the
finished Byte channel alone. The halt row's twin takes the same route for the same reason: the State
layer must not assume memory grounding, so the bounds come from the byte bus rather than from the
chip's `Spec`. The one difference is the reader's `next_pc` argument — the halt table hands it the
constant `(1, 0, 0)`, while the syscall row hands it the row's own witnessed `next_pc`, which is the
whole difference between standing in for one arm and dispatching thirteen.

Public because the walk feed's row contract consumes it outside this file; the halt row's twin below
stays private because its only consumer is here. -/
theorem syscallInstrsRow_cpuState_bounds_of_component
    (table : Table (ZMod p)) (data : ProverData (ZMod p)) (component : table.component = SyscallInstrsChip.component)
    (sameData : table.data = data)
    (byteGuarantees : table.ChannelGuarantees Channels.byteChannel.toRaw)
    {row : Array (ZMod p)} (rowMem : row ∈ table.table)
    (real : (syscallInstrsRow data row).is_real = 1) :
    (((syscallInstrsRow data row).state.clk_0_16 - 1)
        * (8 : ZMod p)⁻¹).val < 2 ^ 13 ∧
      (syscallInstrsRow data row).state.clk_16_24.val < 2 ^ 8 := by
  set env := Environment.fromArray row data with envDef
  have opsGuarantees : table.component.operations.ChannelGuarantees
      Channels.byteChannel.toRaw env := by
    simpa only [env, Table.environment, sameData] using byteGuarantees row rowMem
  rw [component] at opsGuarantees
  have rowGuarantees :=
    (Component.channelGuarantees_iff env Channels.byteChannel.toRaw).mp opsGuarantees
  set inputVar : Var SyscallInstrsChip.Inputs (ZMod p) :=
    varFromOffset SyscallInstrsChip.Inputs 0 with inputVarDef
  set cpuInput : Var Readers.CPUState.Inputs (ZMod p) :=
    ⟨inputVar.state, inputVar.next_pc, 264, inputVar.is_real⟩ with cpuInputDef
  have cpuMem : (⟨size SyscallInstrsChip.Inputs,
      (Readers.CPUState.circuit (p := p)).toSubcircuit (size SyscallInstrsChip.Inputs) cpuInput⟩ :
        (n : ℕ) ×' Subcircuit (ZMod p) n) ∈
      (SyscallInstrsChip.component (p := p)).rowOperations.subcircuits := by
    rw [Component.rowOperations, cpuInputDef, inputVarDef]
    exact syscall_cpu_subcircuit_mem
  have cpuGuarantees := channelGuarantees_subcircuit_of_mem Channels.byteChannel.toRaw env
    (SyscallInstrsChip.component (p := p)).rowOperations
    ((Readers.CPUState.circuit (p := p)).toSubcircuit (size SyscallInstrsChip.Inputs) cpuInput)
    cpuMem rowGuarantees
  have crossing : (syscallInstrsRow data row).is_real =
      Expression.eval env cpuInput.is_real := by
    rw [cpuInputDef]
    rw [syscallInstrsRow_eq, inputVarDef]
    simp only [circuit_norm]
    rw [envDef]
  have realEval : Expression.eval env cpuInput.is_real = 1 := crossing ▸ real
  obtain ⟨clk0B, clk1B⟩ := Readers.CPUState.bounds_of_byteGuarantees cpuInput
    (size SyscallInstrsChip.Inputs) env cpuGuarantees realEval
  have e0 : Expression.eval env cpuInput.cols.clk_0_16 =
      (syscallInstrsRow data row).state.clk_0_16 := by
    rw [syscallInstrsRow_eq, show cpuInput.cols = inputVar.state from rfl, inputVarDef]
    simp only [circuit_norm]
    rw [envDef]
  have e1 : Expression.eval env cpuInput.cols.clk_16_24 =
      (syscallInstrsRow data row).state.clk_16_24 := by
    rw [syscallInstrsRow_eq, show cpuInput.cols = inputVar.state from rfl, inputVarDef]
    simp only [circuit_norm]
    rw [envDef]
  rw [e0] at clk0B
  rw [e1] at clk1B
  exact ⟨clk0B, clk1B⟩

/-- Specialize the component-local clock bounds to the legacy assembly. -/
theorem syscallInstrsRow_cpuState_bounds
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels)
    {row : Array (ZMod p)} (rowMem : row ∈ realSyscallInstrsRows witness) :
    (((syscallInstrsRow witness.data row).state.clk_0_16 - 1)
        * (8 : ZMod p)⁻¹).val < 2 ^ 13 ∧
      (syscallInstrsRow witness.data row).state.clk_16_24.val < 2 ^ 8 := by
  obtain ⟨member, real⟩ := mem_realSyscallInstrsRows witness rowMem
  exact syscallInstrsRow_cpuState_bounds_of_component (syscallInstrsTable witness) witness.data (syscallInstrsTable_component witness) (syscallInstrsTable_data witness)
    ((sp1_finishedChannel_guarantees witness constraints balanced).2 _
      (syscallInstrsTableSlot.table_mem witness)).1
    member real

/-- The syscall row's `PcArm` slice as a variable, named once so the crossing lemma below can be
stated over an *abstract* environment. That is the whole trick: `simp` reducing this evaluation
against a concrete `Table.environment` term is what exceeds the depth budget, while the same
reduction over a free `env` is one cheap step. -/
private def syscallPcVar : Var SyscallInstrsChip.PcArm.Inputs (ZMod p) :=
  ⟨(varFromOffset SyscallInstrsChip.Inputs 0 : Var SyscallInstrsChip.Inputs (ZMod p)).state.pc,
   (varFromOffset SyscallInstrsChip.Inputs 0 : Var SyscallInstrsChip.Inputs (ZMod p)).next_pc,
   (varFromOffset SyscallInstrsChip.Inputs 0 : Var SyscallInstrsChip.Inputs (ZMod p)).is_real,
   (varFromOffset SyscallInstrsChip.Inputs 0 : Var SyscallInstrsChip.Inputs (ZMod p)).is_halt⟩

omit [Fact (2 ^ 25 < p)] in
/-- **The eight scalar crossings**, over an abstract environment. Evaluating the `PcArm` record and
projecting is the same as projecting the row's variable and evaluating — field by field, never as a
whole record, because the `Vector` fields of the record equation force a `mapRange` unfold that no
depth budget survives. -/
private theorem syscallPcVar_eval (env : Environment (ZMod p)) :
    ((Eval.eval env (syscallPcVar (p := p))).is_real
        = Expression.eval env (varFromOffset SyscallInstrsChip.Inputs 0 :
            Var SyscallInstrsChip.Inputs (ZMod p)).is_real) ∧
      ((Eval.eval env (syscallPcVar (p := p))).is_halt
        = Expression.eval env (varFromOffset SyscallInstrsChip.Inputs 0 :
            Var SyscallInstrsChip.Inputs (ZMod p)).is_halt) ∧
      (∀ i : Fin 3, (Eval.eval env (syscallPcVar (p := p))).next_pc[i]
        = Expression.eval env ((varFromOffset SyscallInstrsChip.Inputs 0 :
            Var SyscallInstrsChip.Inputs (ZMod p)).next_pc[i])) ∧
      (∀ i : Fin 3, (Eval.eval env (syscallPcVar (p := p))).pc[i]
        = Expression.eval env ((varFromOffset SyscallInstrsChip.Inputs 0 :
            Var SyscallInstrsChip.Inputs (ZMod p)).state.pc[i])) := by
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp only [syscallPcVar, ProvableStruct.Clean.eval_eq_eval, circuit_norm]

/-- `PcArm` is retained as a subcircuit of the syscall row at the row's own offset: every arm in
`SyscallInstrsChip.main` has `localLength = 0`, so the offset never advances past the witness
block. -/
private theorem syscall_pcArm_mem_subcircuits :
    (⟨size SyscallInstrsChip.Inputs, SyscallInstrsChip.PcArm.circuit.toSubcircuit
        (size SyscallInstrsChip.Inputs) (syscallPcVar (p := p))⟩ :
      (n : ℕ) ×' Subcircuit (ZMod p) n) ∈
      ((SyscallInstrsChip.main (varFromOffset SyscallInstrsChip.Inputs 0 :
        Var SyscallInstrsChip.Inputs (ZMod p))).operations
          (size SyscallInstrsChip.Inputs)).subcircuits := by
  simp only [syscallPcVar, SyscallInstrsChip.main, circuit_norm, List.mem_cons]

omit [Fact (2 ^ 25 < p)] in
/-- The decoded syscall row's four `PcArm`-relevant fields, in the evaluated-`varFromOffset` form.
Written with the environment *inline*: a `set`- or `let`-bound environment is one simp `zeta` step
away from being unfolded against a sixty-five-column row, which is what exceeds the depth budget.
`witness_syscallInstrsRows_selectorBinary` crosses `is_real` exactly this way for the same reason. -/
private theorem syscallInstrsRow_cross (data : ProverData (ZMod p))
    (row : Array (ZMod p)) :
    ((syscallInstrsRow data row).is_real =
        Expression.eval (Environment.fromArray row data)
          (varFromOffset SyscallInstrsChip.Inputs 0 :
            Var SyscallInstrsChip.Inputs (ZMod p)).is_real) ∧
      ((syscallInstrsRow data row).is_halt =
        Expression.eval (Environment.fromArray row data)
          (varFromOffset SyscallInstrsChip.Inputs 0 :
            Var SyscallInstrsChip.Inputs (ZMod p)).is_halt) ∧
      (∀ i : Fin 3, (syscallInstrsRow data row).next_pc[i] =
        Expression.eval (Environment.fromArray row data)
          ((varFromOffset SyscallInstrsChip.Inputs 0 :
            Var SyscallInstrsChip.Inputs (ZMod p)).next_pc[i])) ∧
      (∀ i : Fin 3, (syscallInstrsRow data row).state.pc[i] =
        Expression.eval (Environment.fromArray row data)
          ((varFromOffset SyscallInstrsChip.Inputs 0 :
            Var SyscallInstrsChip.Inputs (ZMod p)).state.pc[i])) := by
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩ <;>
    · rw [syscallInstrsRow_eq]
      simp only [circuit_norm]

/-- **The pc arm's meaning at a syscall row, from the row's constraints alone** — no channel
guarantee, no memory currency, no grounding position. That is what makes it reachable at the State
layer, where the chip's full `Spec` is not: `PcArm` is a pure `assertZero` block whose
`channelsWithGuarantees` is `[]`, so its `FullGuarantees` obligation is vacuous, and its
`Assumptions` are just the two selector booleanities the row asserts ungated. -/
theorem syscallInstrsRow_pcArm_spec_of_component
    (table : Table (ZMod p)) (data : ProverData (ZMod p)) (component : table.component = SyscallInstrsChip.component)
    (sameData : table.data = data)
    (constraints : table.Constraints)
    {row : Array (ZMod p)} (rowMem : row ∈ table.table) :
    ((syscallInstrsRow data row).is_halt = 1 →
        (syscallInstrsRow data row).next_pc[0] = 1 ∧
          (syscallInstrsRow data row).next_pc[1] = 0 ∧
          (syscallInstrsRow data row).next_pc[2] = 0) ∧
      ((syscallInstrsRow data row).is_real = 1 →
        (syscallInstrsRow data row).is_halt = 0 →
        (syscallInstrsRow data row).next_pc[0] =
            (syscallInstrsRow data row).state.pc[0] + 4 ∧
          (syscallInstrsRow data row).next_pc[1] =
            (syscallInstrsRow data row).state.pc[1] ∧
          (syscallInstrsRow data row).next_pc[2] =
            (syscallInstrsRow data row).state.pc[2]) := by
  have rowConstraints := constraints row rowMem
  rw [Table.environment, sameData, component] at rowConstraints
  let env := Environment.fromArray row data
  let input : Var SyscallInstrsChip.Inputs (ZMod p) := varFromOffset SyscallInstrsChip.Inputs 0
  have opsConstraints : ((SyscallInstrsChip.circuit.main input).operations
      (size SyscallInstrsChip.Inputs)).ConstraintsHold env :=
    (Component.constraintsHold_iff env).mp rowConstraints
  have shallow := shallowConstraints_of_componentConstraints (SyscallInstrsChip.circuit (p := p))
    env rowConstraints
  have hreal := SyscallInstrsChip.selectorBinary_of_shallow input
    (size SyscallInstrsChip.Inputs) env shallow
  have hhalt := SyscallInstrsChip.haltSelectorBinary_of_shallow input
    (size SyscallInstrsChip.Inputs) env shallow
  obtain ⟨cReal, cHalt, cNext, cPc⟩ := syscallPcVar_eval (p := p) env
  have armConstraints := Operations.constraintsHold_assertionSubcircuit_of_mem env
    ((SyscallInstrsChip.circuit.main input).operations (size SyscallInstrsChip.Inputs))
    SyscallInstrsChip.PcArm.circuit (syscallPcVar (p := p)) (size SyscallInstrsChip.Inputs)
    syscall_pcArm_mem_subcircuits opsConstraints
  have armGuarantees :
      ((SyscallInstrsChip.PcArm.circuit.main (syscallPcVar (p := p))).operations
        (size SyscallInstrsChip.Inputs)).FullGuarantees env := by
    change
      (((FormalAssertion.isGeneralFormalCircuit SyscallInstrsChip.PcArm.circuit).main
        (syscallPcVar (p := p))).operations (size SyscallInstrsChip.Inputs)).FullGuarantees env
    rw [GeneralFormalCircuit.guarantees_iff]
    have noChannels :
        (FormalAssertion.isGeneralFormalCircuit
          (SyscallInstrsChip.PcArm.circuit (p := p))).channelsWithGuarantees =
          ([] : List (RawChannel (ZMod p))) := rfl
    rw [noChannels]
    simp only [List.not_mem_nil, false_implies, implies_true]
  have arm := SyscallInstrsChip.PcArm.soundness (size SyscallInstrsChip.Inputs) env
    (syscallPcVar (p := p)) (Eval.eval env (syscallPcVar (p := p))) rfl
    ⟨by rw [cReal]; exact hreal, by rw [cHalt]; exact hhalt⟩
    (Circuit.can_replace_soundness armConstraints armGuarantees)
  -- from the row's variable to the decoded row: the cheap crossing the selector lemmas already use
  obtain ⟨vReal, vHalt, vNext, vPc⟩ := syscallInstrsRow_cross data row
  have rHalt := cHalt.trans vHalt.symm
  have rReal := cReal.trans vReal.symm
  have rN : ∀ i : Fin 3, (Eval.eval env (syscallPcVar (p := p))).next_pc[i] =
      (syscallInstrsRow data row).next_pc[i] :=
    fun i => (cNext i).trans (vNext i).symm
  have rP : ∀ i : Fin 3, (Eval.eval env (syscallPcVar (p := p))).pc[i] =
      (syscallInstrsRow data row).state.pc[i] :=
    fun i => (cPc i).trans (vPc i).symm
  have rN0 : (Eval.eval env (syscallPcVar (p := p))).next_pc[0] =
    (syscallInstrsRow data row).next_pc[0] := rN 0
  have rN1 : (Eval.eval env (syscallPcVar (p := p))).next_pc[1] =
    (syscallInstrsRow data row).next_pc[1] := rN 1
  have rN2 : (Eval.eval env (syscallPcVar (p := p))).next_pc[2] =
    (syscallInstrsRow data row).next_pc[2] := rN 2
  have rP0 : (Eval.eval env (syscallPcVar (p := p))).pc[0] =
    (syscallInstrsRow data row).state.pc[0] := rP 0
  have rP1 : (Eval.eval env (syscallPcVar (p := p))).pc[1] =
    (syscallInstrsRow data row).state.pc[1] := rP 1
  have rP2 : (Eval.eval env (syscallPcVar (p := p))).pc[2] =
    (syscallInstrsRow data row).state.pc[2] := rP 2
  refine ⟨fun hh => ?_, fun hr hh => ?_⟩
  · obtain ⟨a0, a1, a2⟩ := arm.1.1 (rHalt.trans hh)
    exact ⟨rN0.symm.trans a0, rN1.symm.trans a1, rN2.symm.trans a2⟩
  · obtain ⟨a0, a1, a2⟩ := arm.1.2 (rReal.trans hr) (rHalt.trans hh)
    exact ⟨rN0.symm.trans (a0.trans (congrArg (· + 4) rP0)),
      rN1.symm.trans (a1.trans rP1), rN2.symm.trans (a2.trans rP2)⟩

/-- Specialize the local PC-arm contract to the legacy syscall table. -/
private theorem syscallInstrsRow_pcArm_spec
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints)
    {row : Array (ZMod p)} (rowMem : row ∈ (syscallInstrsTable witness).table) :
    ((syscallInstrsRow witness.data row).is_halt = 1 →
        (syscallInstrsRow witness.data row).next_pc[0] = 1 ∧
          (syscallInstrsRow witness.data row).next_pc[1] = 0 ∧
          (syscallInstrsRow witness.data row).next_pc[2] = 0) ∧
      ((syscallInstrsRow witness.data row).is_real = 1 →
        (syscallInstrsRow witness.data row).is_halt = 0 →
        (syscallInstrsRow witness.data row).next_pc[0] =
            (syscallInstrsRow witness.data row).state.pc[0] + 4 ∧
          (syscallInstrsRow witness.data row).next_pc[1] =
            (syscallInstrsRow witness.data row).state.pc[1] ∧
          (syscallInstrsRow witness.data row).next_pc[2] =
            (syscallInstrsRow witness.data row).state.pc[2]) :=
  syscallInstrsRow_pcArm_spec_of_component (syscallInstrsTable witness) witness.data (syscallInstrsTable_component witness) (syscallInstrsTable_data witness)
    (syscallInstrsTableSlot.table_constraints witness constraints) rowMem

/-- The halt row's two composed `CPUState` clock byte bounds, exposed for the capstone's
access-clock arithmetic (`TimeExtraction.clkVal_small_add_of_cpuState_bounds`). -/
theorem witness_realHaltRows_clkBounds
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels)
    (row : Array (ZMod p)) (rowMem : row ∈ realHaltRows witness) :
    (((haltRow witness.data row).state.clk_0_16 - 1) * (8 : ZMod p)⁻¹).val < 2 ^ 13 ∧
      (haltRow witness.data row).state.clk_16_24.val < 2 ^ 8 :=
  haltRow_cpuState_bounds witness constraints balanced rowMem

/-- **The written `t0` word is a genuine `u64`.** This is the one register value on a syscall row
that is *not* a pulled prior: `op_a_value` is the word SP1's handler returns, a fresh witness, so
its four-limb bound cannot come from the Memory channel the way `op_b`/`op_c`'s does. Nor does it
come from the chip's `Spec` — the `HINT_LEN` arm deliberately leaves the result free, so no arm
constrains it. It comes from the chip's own four `Range 16` byte pulls, which is exactly where
upstream puts it (`air.rs` range-checks the written `op_a` limbs). -/
theorem syscallInstrsRow_opAValue_isU64_of_component
    (table : Table (ZMod p)) (data : ProverData (ZMod p)) (component : table.component = SyscallInstrsChip.component)
    (sameData : table.data = data)
    (tableGuarantees : table.ChannelGuarantees Channels.byteChannel.toRaw)
    {row : Array (ZMod p)} (tableMem : row ∈ table.table)
    (real : (syscallInstrsRow data row).is_real = 1) :
    Word.isU64 (syscallInstrsRow data row).op_a_value := by
  set env := Environment.fromArray row data with envDef
  have opsGuarantees : table.component.operations.ChannelGuarantees
      Channels.byteChannel.toRaw env := by
    simpa only [Table.environment, sameData] using tableGuarantees row tableMem
  rw [component] at opsGuarantees
  have rowGuarantees :=
    (Component.channelGuarantees_iff env Channels.byteChannel.toRaw).mp opsGuarantees
  set inputVar : Var SyscallInstrsChip.Inputs (ZMod p) :=
    varFromOffset SyscallInstrsChip.Inputs 0 with inputVarDef
  rw [Component.rowOperations] at rowGuarantees
  have listG : ∀ i ∈ ((SyscallInstrsChip.main inputVar).operations
      (size SyscallInstrsChip.Inputs)).interactionsWith (Channels.byteChannel (p := p)).toRaw,
      i.Guarantees env := by
    rw [inputVarDef]
    exact Operations.forall_interactionsWith_iff.mpr rowGuarantees
  rw [SyscallInstrsChip.Ledger.syscallInstrsInteractionsWith_byte] at listG
  have realEval : Expression.eval env inputVar.is_real = 1 := by
    rw [← real, syscallInstrsRow_eq, inputVarDef]
    simp only [circuit_norm]
    rw [envDef]
  have limb0 : (Expression.eval env inputVar.op_a_value[0]).val < 2 ^ 16 :=
    val_lt_of_byteRangePull_guarantee inputVar.is_real inputVar.op_a_value[0] env
      (listG _ (List.getElem_mem (n := 14) (by norm_num))) realEval
  have cross0 : Expression.eval env inputVar.op_a_value[0] =
      (syscallInstrsRow data row).op_a_value[0] := by
    rw [syscallInstrsRow_eq, inputVarDef]
    simp only [circuit_norm]
    rw [envDef]
  have limb1 : (Expression.eval env inputVar.op_a_value[1]).val < 2 ^ 16 :=
    val_lt_of_byteRangePull_guarantee inputVar.is_real inputVar.op_a_value[1] env
      (listG _ (List.getElem_mem (n := 15) (by norm_num))) realEval
  have cross1 : Expression.eval env inputVar.op_a_value[1] =
      (syscallInstrsRow data row).op_a_value[1] := by
    rw [syscallInstrsRow_eq, inputVarDef]
    simp only [circuit_norm]
    rw [envDef]
  have limb2 : (Expression.eval env inputVar.op_a_value[2]).val < 2 ^ 16 :=
    val_lt_of_byteRangePull_guarantee inputVar.is_real inputVar.op_a_value[2] env
      (listG _ (List.getElem_mem (n := 16) (by norm_num))) realEval
  have cross2 : Expression.eval env inputVar.op_a_value[2] =
      (syscallInstrsRow data row).op_a_value[2] := by
    rw [syscallInstrsRow_eq, inputVarDef]
    simp only [circuit_norm]
    rw [envDef]
  have limb3 : (Expression.eval env inputVar.op_a_value[3]).val < 2 ^ 16 :=
    val_lt_of_byteRangePull_guarantee inputVar.is_real inputVar.op_a_value[3] env
      (listG _ (List.getElem_mem (n := 17) (by norm_num))) realEval
  have cross3 : Expression.eval env inputVar.op_a_value[3] =
      (syscallInstrsRow data row).op_a_value[3] := by
    rw [syscallInstrsRow_eq, inputVarDef]
    simp only [circuit_norm]
    rw [envDef]
  exact Word.isU64_of_cases (cross0 ▸ limb0) (cross1 ▸ limb1) (cross2 ▸ limb2) (cross3 ▸ limb3)

/-- Specialize the table-local return-word bound to the legacy assembly. -/
theorem syscallInstrsRow_opAValue_isU64
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels)
    {row : Array (ZMod p)} (rowMem : row ∈ realSyscallInstrsRows witness) :
    Word.isU64 (syscallInstrsRow witness.data row).op_a_value := by
  obtain ⟨tableMem, real⟩ := mem_realSyscallInstrsRows witness rowMem
  exact syscallInstrsRow_opAValue_isU64_of_component _ witness.data (syscallInstrsTable_component witness)
    (syscallInstrsTable_data witness)
    ((sp1_finishedChannel_guarantees witness constraints balanced).2
      _ (syscallInstrsTableSlot.table_mem witness)).1 tableMem real

/-- Every active halt row advances its decoded State time by exactly the syscall width `264`
(halt-table wave): the composed `CPUState` reader's two byte checks bound the pulled low clock,
and the `2^25` field bound keeps the `+264` increment exact
(`TimeExtraction.clkNat_add_syscall_of_cpuState_bounds`). -/
theorem witness_realHaltRows_timeStep
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels) :
    ∀ row ∈ realHaltRows witness,
      Semantics.StateMsg.timeNat
          (HaltChip.statePushedMessage (haltRow witness.data row)) =
        Semantics.StateMsg.timeNat
          (HaltChip.statePulledMessage (haltRow witness.data row)) + 264 := by
  intro row rowMem
  obtain ⟨clk0B, clk1B⟩ := haltRow_cpuState_bounds witness constraints balanced rowMem
  simp only [Semantics.StateMsg.timeNat, HaltChip.statePushedMessage,
    HaltChip.statePulledMessage]
  exact TimeExtraction.clkNat_add_syscall_of_cpuState_bounds
    (haltRow witness.data row).state.clk_high
    (haltRow witness.data row).state.clk_0_16
    (haltRow witness.data row).state.clk_16_24 clk0B clk1B

/-- Consequently every active halt State edge is strictly increasing in natural-number time. -/
theorem witness_realHaltRows_time_increases
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels) :
    ∀ row ∈ realHaltRows witness,
      Semantics.StateMsg.timeNat
          (HaltChip.statePulledMessage (haltRow witness.data row)) <
        Semantics.StateMsg.timeNat
          (HaltChip.statePushedMessage (haltRow witness.data row)) := by
  intro row rowMem
  rw [witness_realHaltRows_timeStep witness constraints balanced row rowMem]
  omega

/-- **Every active syscall edge either preserves the two upper pc limbs or pushes bounded ones** —
the same dichotomy the instruction rows satisfy, and for the same reason: `PcArm` either parks the
machine at the literal `(1, 0, 0)` or leaves the upper limbs alone while adding four to the low one.
Only constraints are consumed, so this is available to the goodness filter. -/
theorem witness_realSyscallInstrsRows_pcClass
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) :
    ∀ row ∈ realSyscallInstrsRows witness,
      ((SyscallInstrsChip.statePushedMessage
            (syscallInstrsRow witness.data row)).pc1 =
          (SyscallInstrsChip.statePulledMessage
            (syscallInstrsRow witness.data row)).pc1 ∧
        (SyscallInstrsChip.statePushedMessage
            (syscallInstrsRow witness.data row)).pc2 =
          (SyscallInstrsChip.statePulledMessage
            (syscallInstrsRow witness.data row)).pc2) ∨
      ((SyscallInstrsChip.statePushedMessage
            (syscallInstrsRow witness.data row)).pc1.val < 2 ^ 16 ∧
        (SyscallInstrsChip.statePushedMessage
            (syscallInstrsRow witness.data row)).pc2.val < 2 ^ 16) := by
  intro row rowMem
  obtain ⟨tableMem, real⟩ := mem_realSyscallInstrsRows witness rowMem
  have arm := syscallInstrsRow_pcArm_spec witness constraints tableMem
  rcases witness_syscallInstrsRows_haltSelectorBinary witness constraints row tableMem with
    hh | hh
  · obtain ⟨-, h1, h2⟩ := arm.2 real hh
    exact Or.inl ⟨h1, h2⟩
  · obtain ⟨-, h1, h2⟩ := arm.1 hh
    refine Or.inr ⟨?_, ?_⟩
    · show ((syscallInstrsRow witness.data row).next_pc[1]).val < 2 ^ 16
      rw [h1, ZMod.val_zero]; norm_num
    · show ((syscallInstrsRow witness.data row).next_pc[2]).val < 2 ^ 16
      rw [h2, ZMod.val_zero]; norm_num

/-- Every active syscall row advances its decoded State time by exactly the syscall width `264`.
Same route as the halt row's: the composed `CPUState` reader's two byte checks bound the pulled low
clock and the `2 ^ 25` field bound keeps the increment exact. Note what this does *not* need — the
`clk_low + 264` sum may pass `2 ^ 24`, but that costs the limb *pair* its canonicity, not the
`timeNat` arithmetic, which is a plain field-value computation. `StateBumpChip` is what restores the
canonical pair for the next row's pull; it is not needed for the step. -/
theorem witness_realSyscallInstrsRows_timeStep
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels) :
    ∀ row ∈ realSyscallInstrsRows witness,
      Semantics.StateMsg.timeNat (SyscallInstrsChip.statePushedMessage
          (syscallInstrsRow witness.data row)) =
        Semantics.StateMsg.timeNat (SyscallInstrsChip.statePulledMessage
          (syscallInstrsRow witness.data row)) + 264 := by
  intro row rowMem
  obtain ⟨clk0B, clk1B⟩ := syscallInstrsRow_cpuState_bounds witness constraints balanced rowMem
  simp only [Semantics.StateMsg.timeNat, SyscallInstrsChip.statePushedMessage,
    SyscallInstrsChip.statePulledMessage]
  exact TimeExtraction.clkNat_add_syscall_of_cpuState_bounds
    (syscallInstrsRow witness.data row).state.clk_high
    (syscallInstrsRow witness.data row).state.clk_0_16
    (syscallInstrsRow witness.data row).state.clk_16_24 clk0B clk1B

/-- Consequently every active syscall State edge is strictly increasing in natural-number time. -/
theorem witness_realSyscallInstrsRows_time_increases
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels) :
    ∀ row ∈ realSyscallInstrsRows witness,
      Semantics.StateMsg.timeNat (SyscallInstrsChip.statePulledMessage
          (syscallInstrsRow witness.data row)) <
        Semantics.StateMsg.timeNat (SyscallInstrsChip.statePushedMessage
          (syscallInstrsRow witness.data row)) := by
  intro row rowMem
  rw [witness_realSyscallInstrsRows_timeStep witness constraints balanced row rowMem]
  omega

/-- Consequently every active decoded State edge is strictly increasing in natural-number time. -/
theorem witness_realDecodedInstructionRows_time_increases
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels) :
    ∀ decoded ∈ realDecodedInstructionRows witness.data witness.tables,
      Semantics.StateMsg.timeNat (decodedStateEdge witness.data decoded).1 <
        Semantics.StateMsg.timeNat (decodedStateEdge witness.data decoded).2 := by
  intro decoded decodedMem
  rw [witness_realDecodedInstructionRows_timeStep witness constraints balanced decoded decodedMem]
  omega

/-! ## Physical State edges and canonical chronology

The public boundary supplies canonical endpoints. StateBump rows leave time
unchanged, so the strict clock argument applies only after the shared
`StateChronology` proof has ruled out out-of-range limbs and cancelled bumps. -/

/-- The public verifier's own soundness contract bounds every committed boundary limb.
Its Byte guarantees come from the finished channel; State and Exit guarantees are trivial. -/
private theorem witness_publicInput_limbBounds
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels) :
    SP1StateBoundary.LimbBounds witness.publicInput := by
  rw [← witness.data_getPublicInput]
  apply (sp1Ensemble (p := p)).verifierSpec_of_verifierGuarantees witness.data
  have byte := (sp1_finishedChannel_guarantees witness constraints balanced).1.1
  intro interaction member
  have channels : interaction.channel ∈
      [Channels.stateChannel.toRaw, Channels.byteChannel.toRaw, Channels.exitChannel.toRaw] := by
    change interaction ∈ ((sp1StateVerifierProgram (p := p)).main
      (varFromOffset SP1PublicIO 0)).circuitOperations.interactions at member
    rw [sp1StateVerifierProgram, Verifier.ofInteractions_interactions] at member
    simp only [sp1StateVerifierMain, circuit_norm, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ChannelInteraction.toRaw]
  rcases List.mem_cons.mp channels with state | rest
  · exact stateChannel_interaction_guarantees _ state
  rcases List.mem_cons.mp rest with selected | rest
  · exact byte interaction member selected
  · exact exitChannel_interaction_guarantees _ (List.mem_singleton.mp rest)

/-- The public initial State message's limbs, in the recombined form the State bus carries: the
boundary `LimbBounds` recombine to a genuine 24-bit clock split and 16-bit pc limbs. -/
theorem initialBoundaryStateMessage_bounds (pi : SP1PublicIO (ZMod p))
    (h : SP1StateBoundary.LimbBounds pi) :
    (initialBoundaryStateMessage pi).clk_high.val < 2 ^ 24 ∧
      (initialBoundaryStateMessage pi).clk_low.val < 2 ^ 24 ∧
      (initialBoundaryStateMessage pi).pc0.val < 2 ^ 16 ∧
      (initialBoundaryStateMessage pi).pc1.val < 2 ^ 16 ∧
      (initialBoundaryStateMessage pi).pc2.val < 2 ^ 16 := by
  have hp := Fact.out (p := 2 ^ 25 < p)
  simp only [SP1StateBoundary.LimbBounds] at h
  obtain ⟨h016, h1624, h2432, h3248, hpc0, hpc1, hpc2, -, -, -, -, -, -, -⟩ := h
  have v256 : ((256 : ZMod p)).val = 256 := by
    rw [show ((256 : ZMod p)) = ((256 : ℕ) : ZMod p) by norm_cast,
      ZMod.val_natCast_of_lt (by omega)]
  have v65536 : ((65536 : ZMod p)).val = 65536 := by
    rw [show ((65536 : ZMod p)) = ((65536 : ℕ) : ZMod p) by norm_cast,
      ZMod.val_natCast_of_lt (by omega)]
  refine ⟨?_, ?_, hpc0, hpc1, hpc2⟩
  · show (pi.init_clk_24_32 + pi.init_clk_32_48 * 256).val < 2 ^ 24
    rw [val_recombine v256 (by omega)]
    omega
  · show (pi.init_clk_0_16 + pi.init_clk_16_24 * 65536).val < 2 ^ 24
    rw [val_recombine v65536 (by omega)]
    omega

/-- The public final State message's limbs, as `initialBoundaryStateMessage_bounds`. -/
theorem finalBoundaryStateMessage_bounds (pi : SP1PublicIO (ZMod p))
    (h : SP1StateBoundary.LimbBounds pi) :
    (finalBoundaryStateMessage pi).clk_high.val < 2 ^ 24 ∧
      (finalBoundaryStateMessage pi).clk_low.val < 2 ^ 24 ∧
      (finalBoundaryStateMessage pi).pc0.val < 2 ^ 16 ∧
      (finalBoundaryStateMessage pi).pc1.val < 2 ^ 16 ∧
      (finalBoundaryStateMessage pi).pc2.val < 2 ^ 16 := by
  have hp := Fact.out (p := 2 ^ 25 < p)
  simp only [SP1StateBoundary.LimbBounds] at h
  obtain ⟨-, -, -, -, -, -, -, h016, h1624, h2432, h3248, hpc0, hpc1, hpc2⟩ := h
  have v256 : ((256 : ZMod p)).val = 256 := by
    rw [show ((256 : ZMod p)) = ((256 : ℕ) : ZMod p) by norm_cast,
      ZMod.val_natCast_of_lt (by omega)]
  have v65536 : ((65536 : ZMod p)).val = 65536 := by
    rw [show ((65536 : ZMod p)) = ((65536 : ℕ) : ZMod p) by norm_cast,
      ZMod.val_natCast_of_lt (by omega)]
  refine ⟨?_, ?_, hpc0, hpc1, hpc2⟩
  · show (pi.final_clk_24_32 + pi.final_clk_32_48 * 256).val < 2 ^ 24
    rw [val_recombine v256 (by omega)]
    omega
  · show (pi.final_clk_0_16 + pi.final_clk_16_24 * 65536).val < 2 ^ 24
    rw [val_recombine v65536 (by omega)]
    omega

/-- Membership in the active StateBump rows unpacks to physical-table membership plus the live
selector. -/
theorem mem_realStateBumpRows (witness : EnsembleWitness (sp1Ensemble (p := p)))
    {row : Array (ZMod p)} (rowMem : row ∈ realStateBumpRows witness) :
    row ∈ (stateBumpTable witness).table ∧
      (stateBumpRow witness.data row).is_real = 1 := by
  rw [realStateBumpRows, List.mem_filter] at rowMem
  simpa only [decide_eq_true_eq] using rowMem

/-- Both endpoints of a decoded State edge read the same physical `clk_high` column, so the first
goodness pass's preservation condition is definitional. -/
theorem decodedStateEdge_snd_clk_high (data : ProverData (ZMod p))
    (decoded : DecodedInstructionRow p) :
    ((decodedStateEdge data decoded).2).clk_high = ((decodedStateEdge data decoded).1).clk_high :=
  rfl

/-- Physical labels retain the complete decoded instruction or raw system row.
The two system constructors distinguish HALT from an inline syscall. -/
abbrev TrailRow (p : ℕ) [Fact p.Prime] [Fact (2 ^ 17 < p)] :=
  DecodedInstructionRow p ⊕ Array (ZMod p) ⊕ Array (ZMod p)

private noncomputable def trailRows (w : EnsembleWitness (sp1Ensemble (p := p))) : List (TrailRow p) :=
  (realDecodedInstructionRows w.data w.tables).map Sum.inl ++
    ((realHaltRows w).map (fun r => .inr (.inl r)) ++
      (realSyscallInstrsRows w).map (fun r => .inr (.inr r)))

@[expose] noncomputable def trailEdge (w : EnsembleWitness (sp1Ensemble (p := p))) :
    TrailRow p → StateMsg (ZMod p) × StateMsg (ZMod p)
  | .inl row => decodedStateEdge w.data row
  | .inr (.inl row) => (HaltChip.statePulledMessage (haltRow w.data row),
      HaltChip.statePushedMessage (haltRow w.data row))
  | .inr (.inr row) => (SyscallInstrsChip.statePulledMessage (syscallInstrsRow w.data row),
      SyscallInstrsChip.statePushedMessage (syscallInstrsRow w.data row))

/-- The canonicalized State edge of one trail row. -/
@[expose] noncomputable def trailCanonEdge (w : EnsembleWitness (sp1Ensemble (p := p)))
    (row : TrailRow p) : StateMsg (ZMod p) × StateMsg (ZMod p) :=
  (canonState (trailEdge w row).1, canonState (trailEdge w row).2)

private theorem trail_advance (w : EnsembleWitness (sp1Ensemble (p := p)))
    (checked : w.Constraints) (balanced : w.BalancedChannels) :
    ∀ row ∈ trailRows w, StateChronology.Advancing (trailEdge w row) := by
  intro row member
  rw [trailRows, List.mem_append, List.mem_append] at member
  rcases member with h | h | h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact ⟨witness_realDecodedInstructionRows_time_increases w checked balanced r hr,
      decodedStateEdge_snd_clk_high _ _, witness_realDecodedRows_pcClass w checked balanced r hr⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    refine ⟨witness_realHaltRows_time_increases w checked balanced r hr, rfl, .inr ⟨?_, ?_⟩⟩ <;>
      change ZMod.val (0 : ZMod p) < 2 ^ 16 <;> simp
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact ⟨witness_realSyscallInstrsRows_time_increases w checked balanced r hr, rfl,
      witness_realSyscallInstrsRows_pcClass w checked r hr⟩

private theorem trail_bumps (w : EnsembleWitness (sp1Ensemble (p := p)))
    (checked : w.Constraints) (balanced : w.BalancedChannels) :
    ∀ row ∈ (realStateBumpRows w).map (stateBumpRow w.data), StateBumpChip.Spec row ∧ row.is_real = 1 := by
  intro row member
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
  obtain ⟨tableMem, real⟩ := mem_realStateBumpRows w hr
  exact ⟨stateBumpTable_spec w checked balanced r tableMem, real⟩

private theorem trail_balance (w : EnsembleWitness (sp1Ensemble (p := p)))
    (checked : w.Constraints) (balanced : w.BalancedChannels) :
    Multiset.RankedGrounding.EndpointBalanced
      ((↑((trailRows w).map (trailEdge w)) : Multiset _) +
        (↑(((realStateBumpRows w).map (stateBumpRow w.data)).map
          (fun row => (StateBumpChip.pulledMessage row, StateBumpChip.pushedMessage row))) : Multiset _))
      id (initialBoundaryStateMessage w.publicInput) (finalBoundaryStateMessage w.publicInput) := by
  have ledger := realState_endpointBalanced_withBump_of_constraints w checked balanced
  rw [← add_assoc, add_right_comm] at ledger
  simp only [trailRows, List.map_append, List.map_map, Function.comp_def, trailEdge,
    ← Multiset.coe_add]
  exact ledger

/-- For every physical row the shared chronology argument bounds the high clock
and PC limbs. Each active StateBump preserves the canonical State message. -/
theorem witness_stateEdges_goodness
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels) :
    (∀ decoded ∈ realDecodedInstructionRows witness.data witness.tables,
      ((decodedStateEdge witness.data decoded).1.clk_high.val < 2 ^ 24 ∧
        (decodedStateEdge witness.data decoded).2.clk_high.val < 2 ^ 24) ∧
      ((decodedStateEdge witness.data decoded).1.pc1.val < 2 ^ 16 ∧
        (decodedStateEdge witness.data decoded).1.pc2.val < 2 ^ 16) ∧
      ((decodedStateEdge witness.data decoded).2.pc1.val < 2 ^ 16 ∧
        (decodedStateEdge witness.data decoded).2.pc2.val < 2 ^ 16)) ∧
    (∀ row ∈ realStateBumpRows witness,
      canonState (StateBumpChip.pulledMessage (stateBumpRow witness.data row)) =
        canonState (StateBumpChip.pushedMessage (stateBumpRow witness.data row))) ∧
    (∀ row ∈ realHaltRows witness,
      ((HaltChip.statePulledMessage (haltRow witness.data row)).clk_high.val < 2 ^ 24 ∧
        (HaltChip.statePushedMessage (haltRow witness.data row)).clk_high.val < 2 ^ 24) ∧
      ((HaltChip.statePulledMessage (haltRow witness.data row)).pc1.val < 2 ^ 16 ∧
        (HaltChip.statePulledMessage (haltRow witness.data row)).pc2.val < 2 ^ 16)) ∧
    ∀ row ∈ realSyscallInstrsRows witness,
      ((SyscallInstrsChip.statePulledMessage
            (syscallInstrsRow witness.data row)).clk_high.val < 2 ^ 24 ∧
        (SyscallInstrsChip.statePushedMessage
            (syscallInstrsRow witness.data row)).clk_high.val < 2 ^ 24) ∧
      ((SyscallInstrsChip.statePulledMessage
            (syscallInstrsRow witness.data row)).pc1.val < 2 ^ 16 ∧
        (SyscallInstrsChip.statePulledMessage
            (syscallInstrsRow witness.data row)).pc2.val < 2 ^ 16) ∧
      ((SyscallInstrsChip.statePushedMessage
            (syscallInstrsRow witness.data row)).pc1.val < 2 ^ 16 ∧
        (SyscallInstrsChip.statePushedMessage
            (syscallInstrsRow witness.data row)).pc2.val < 2 ^ 16) := by
  have bounds := witness_publicInput_limbBounds witness constraints balanced
  obtain ⟨ih, -, -, ip1, ip2⟩ := initialBoundaryStateMessage_bounds witness.publicInput bounds
  obtain ⟨fh, -, -, fp1, fp2⟩ := finalBoundaryStateMessage_bounds witness.publicInput bounds
  obtain ⟨good, cancel⟩ := StateChronology.good_and_bumps_cancel _ _ _ _ _
    (trail_balance witness constraints balanced) ⟨ih, ip1, ip2⟩ ⟨fh, fp1, fp2⟩
    (trail_advance witness constraints balanced) (trail_bumps witness constraints balanced)
  refine ⟨fun r hr => ?_, fun r hr => cancel _ (List.mem_map_of_mem hr), fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨a, b⟩ := good (.inl r) (List.mem_append_left _ (List.mem_map_of_mem hr))
    exact ⟨⟨a.1, b.1⟩, a.2, b.2⟩
  · obtain ⟨a, b⟩ := good (.inr (.inl r))
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hr)))
    exact ⟨⟨a.1, b.1⟩, a.2⟩
  · obtain ⟨a, b⟩ := good (.inr (.inr r))
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hr)))
    exact ⟨⟨a.1, b.1⟩, a.2, b.2⟩

/-- The ordinary, HALT and syscall rows form an exhaustive walk between the
original public endpoints. The ordering is derived from the physical ledger. -/
theorem witness_realDecodedState_canonExhaustiveTrail
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels) :
    Multiset.RankedGrounding.ExhaustiveTrail
      ((↑((realDecodedInstructionRows witness.data witness.tables).map
          (Sum.inl : DecodedInstructionRow p → TrailRow p)) +
        (↑((realHaltRows witness).map
            (((fun row => Sum.inr (Sum.inl row)) : Array (ZMod p) → TrailRow p))) +
          ↑((realSyscallInstrsRows witness).map
            (((fun row => Sum.inr (Sum.inr row)) : Array (ZMod p) → TrailRow p))))) :
        Multiset (TrailRow p))
      (trailCanonEdge witness)
      (initialBoundaryStateMessage witness.publicInput)
      (finalBoundaryStateMessage witness.publicInput) := by
  have bounds := witness_publicInput_limbBounds witness constraints balanced
  obtain ⟨ih, il, ip0, ip1, ip2⟩ := initialBoundaryStateMessage_bounds witness.publicInput bounds
  obtain ⟨fh, fl, fp0, fp1, fp2⟩ := finalBoundaryStateMessage_bounds witness.publicInput bounds
  obtain ⟨ordered, walk, covers⟩ := StateChronology.exhaustiveTrail _ _ _ _ _
    (trail_balance witness constraints balanced) ⟨ih, ip1, ip2⟩ ⟨fh, fp1, fp2⟩
    (trail_advance witness constraints balanced) (trail_bumps witness constraints balanced)
  rw [canonState_eq_self il ip0 ip1, canonState_eq_self fl fp0 fp1] at walk
  refine ⟨ordered, walk, ?_⟩
  simpa only [trailRows, ← Multiset.coe_add] using Multiset.coe_eq_coe.mpr covers

end SP1Clean.Soundness
