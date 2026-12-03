import SP1Clean.Machine.Grounding.Contracts

/-! # StoreDouble instruction grounding -/

open LeanRV64D

namespace SP1Clean.Soundness

open Sail LeanRV64D LeanRV64D.Functions
open Air.Flat Circuit
open SP1Clean.Soundness.Target
open SP1Clean.Soundness.TimedGrounding
open SP1Clean.Semantics
open SP1Clean.Channels (StateMsg MemoryMsg memoryChannel byteChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

section

variable [Fact (2 ^ 25 < p)]

/-- The StoreDouble descriptor in the supported Core registry. -/
def storeDoubleChipDescriptor : SupportedChip p :=
  ⟨.storeDouble, StoreDoubleChip.kind, StoreDoubleChip.circuit, StoreDoubleChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
theorem storeDoubleChipDescriptor_table :
    (storeDoubleChipDescriptor (p := p)).table =
      ({ circuit := StoreDoubleChip.circuit (p := p), Assumptions := (StoreDoubleChip.circuit (p := p)).Assumptions, generation := StoreDoubleChip.generation } : Component (ZMod p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeDoubleChipDescriptor_view (input : StoreDoubleChip.Inputs (ZMod p))
    (output : StoreDoubleChip.Columns (ZMod p)) :
    (storeDoubleChipDescriptor (p := p)).kind.view input output =
      StoreDoubleChip.rowView input output := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeDoubleChipDescriptor_ramAccess (input : StoreDoubleChip.Inputs (ZMod p))
    (output : StoreDoubleChip.Columns (ZMod p)) :
    (storeDoubleChipDescriptor (p := p)).kind.ramAccess input output =
      some (StoreDoubleChip.ramAccessView input output) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeDoubleChipDescriptor_rdGuard :
    (storeDoubleChipDescriptor (p := p)).rdGuard = .any := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeDoubleChipDescriptor_assumptions_iff
    (env : Environment (ZMod p)) :
    (storeDoubleChipDescriptor (p := p)).table.CircuitAssumptions env ↔
      StoreDoubleChip.Assumptions
        (circuitRowInputOf StoreDoubleChip.circuit StoreDoubleChip.generation env) env.data := by
  chipAssumptionsIff storeDouble

omit [Fact (2 ^ 25 < p)] in
theorem storeDoubleAssumptions_env
    (env : Environment (ZMod p)) (data : ProverData (ZMod p))
    (base : Word.isU64
      ((circuitRowViewOf StoreDoubleChip.circuit StoreDoubleChip.generation
        StoreDoubleChip.rowView env).adapter.op_b_memory.prev_value))
    (immediate : Word.isU64
      (circuitRowViewOf StoreDoubleChip.circuit StoreDoubleChip.generation StoreDoubleChip.rowView env).adapter.op_c) :
    StoreDoubleChip.Assumptions
      (circuitRowInputOf StoreDoubleChip.circuit StoreDoubleChip.generation env) data := by
  rw [circuitRowViewOf_eq_typed] at base immediate
  unfold StoreDoubleChip.Assumptions
  constructor
  · simpa only [StoreDoubleChip.Inputs.op_b_val, StoreDoubleChip.rowView,
      Circuits.Types.ITypeReader.toAdapterView] using base
  · simpa only [StoreDoubleChip.Inputs.op_c_imm, StoreDoubleChip.rowView,
      Circuits.Types.ITypeReader.toAdapterView] using immediate

theorem storeDoubleSpec_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (h : ((storeDoubleChipDescriptor (p := p)).decodeRow data physical).chipSpec data) :
    StoreDoubleChip.Spec
      (circuitRowInputOf StoreDoubleChip.circuit StoreDoubleChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf StoreDoubleChip.circuit StoreDoubleChip.generation
        (Environment.fromArray physical data))
      data := by
  unfold storeDoubleChipDescriptor at h
  exact chipSpec_of_literalDescriptor StoreDoubleChip.kind StoreDoubleChip.circuit StoreDoubleChip.generation
    rfl .storeDouble data physical h

theorem storeDoubleAdvanceReady_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (program : GuestProgram) (state : SailState)
    (h : StoreDoubleChip.AdvanceReady
      (circuitRowInputOf StoreDoubleChip.circuit StoreDoubleChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf StoreDoubleChip.circuit StoreDoubleChip.generation
        (Environment.fromArray physical data))
      program state) :
    ((storeDoubleChipDescriptor (p := p)).decodeRow data physical).kind.advanceReady
      ((storeDoubleChipDescriptor (p := p)).decodeRow data physical).inputs
      ((storeDoubleChipDescriptor (p := p)).decodeRow data physical).cols
      program state := by
  unfold storeDoubleChipDescriptor
  apply advanceReady_of_literalDescriptor StoreDoubleChip.kind StoreDoubleChip.circuit StoreDoubleChip.generation
    rfl .storeDouble data physical program state
  exact h

omit [Fact (2 ^ 25 < p)] in
/-- StoreDouble's semantic row writes the complete authenticated RAM cell. -/
theorem storeDoubleChip_storeFacts
    (input : StoreDoubleChip.Inputs (ZMod p))
    (cols : StoreDoubleChip.Columns (ZMod p))
    (data : ProverData (ZMod p))
    (real : (StoreDoubleChip.rowView input cols).is_real = 1)
    (_spec : StoreDoubleChip.Spec input cols data) :
    ∃ write : Trace.MemWrite (ZMod p),
      (StoreDoubleChip.rowView input cols).commit = Trace.CommitEffect.store write ∧
      write.InCell (ramCellOfAccess (StoreDoubleChip.ramAccessView input cols)) ∧
      RamCellUpdate write (ramCellOfAccess (StoreDoubleChip.ramAccessView input cols))
        (Word.toBitVec64 (StoreDoubleChip.ramAccessView input cols).priorValue)
        (Word.toBitVec64 (StoreDoubleChip.ramAccessView input cols).newValue) := by
  let addressInput : AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, 0, 0, input.is_real⟩
  let access := StoreDoubleChip.ramAccessView input cols
  let write : Trace.MemWrite (ZMod p) :=
    ⟨cols.address_operation.addr_operation.value, input.adapter.op_a_memory.prev_value, 8⟩
  have addressEq :
      access.address = AddressOperation.alignedValue addressInput cols.address_operation := by
    rfl
  have realInput : input.is_real = 1 := by
    simpa only [StoreDoubleChip.rowView] using real
  have address :
      write.addrNat = (ramCellOfAccess access).baseAddr.toNat + addressOffset addressInput := by
    have raw := rawAddress_eq_ramCellBase_add_offset
      addressInput cols.address_operation access addressEq (_spec.1.2.2.2 realInput)
    simpa only [write, Trace.MemWrite.addrNat, address48Nat] using raw
  have offsetZero : addressOffset addressInput = 0 := by
    simp [addressOffset, addressInput]
  have addressZero : write.addrNat = (ramCellOfAccess access).baseAddr.toNat + 0 := by
    simpa only [offsetZero] using address
  refine ⟨write, rfl, Trace.MemWrite.inCell_of_address_width addressZero rfl (by norm_num), ?_⟩
  apply ramCellUpdate_of_patchedCell addressZero rfl
  rw [patchedCellBytes_zero_eight, cellBytesToWord_wordBytes]
  rfl

omit [Fact (2 ^ 25 < p)] in
theorem StoreDoubleChip.ramTimestampContract :
    CircuitRamAccessTimestampContract (p := p) (StoreDoubleChip.circuit (p := p))
      StoreDoubleChip.rowView
      (fun input cols => some (StoreDoubleChip.ramAccessView input cols)) := by
  let input : Var StoreDoubleChip.Inputs (ZMod p) := varFromOffset StoreDoubleChip.Inputs 0
  let offset := size StoreDoubleChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, 0, 0, input.is_real⟩
  let readerInput : Var Readers.MemoryAccess.Inputs (ZMod p) :=
    ⟨input.memory_access, input.state.clk_high,
      input.state.clk_0_16 + input.state.clk_16_24 * 65536,
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[0],
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[1],
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[2],
      input.adapter.op_a_memory.prev_value, input.is_real⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, addressInput, readerInput, StoreDoubleChip.circuit,
      StoreDoubleChip.main, Readers.MemoryAccess.circuit, AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    constructor <;>
      simp only [input, readerInput, StoreDoubleChip.circuit, StoreDoubleChip.rowView,
        StoreDoubleChip.ramAccessView, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem StoreDoubleChip.ramAddressContract :
    CircuitRamAddressContract (p := p) (StoreDoubleChip.circuit (p := p))
      (fun input cols => some (StoreDoubleChip.ramAccessView input cols))
      (fun input => input.is_real) := by
  let input : Var StoreDoubleChip.Inputs (ZMod p) := varFromOffset StoreDoubleChip.Inputs 0
  let offset := size StoreDoubleChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, 0, 0, input.is_real⟩
  refine .intro offset addressInput ?_ ?_ ?_
  · simp only [input, offset, addressInput, StoreDoubleChip.circuit, StoreDoubleChip.main,
      AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    simp only [input, offset, addressInput, StoreDoubleChip.circuit,
      StoreDoubleChip.ramAccessView, AddressOperation.alignedValue,
      AddressOperation.circuit, circuit_norm]
    simp only [FormalCircuitBase.output, circuit_norm]
  · intro env
    simp only [input, addressInput, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem StoreDoubleChip.immutableItypeTimestampContract :
    CircuitImmutableITypeTimestampContract (p := p) (StoreDoubleChip.circuit (p := p))
      StoreDoubleChip.rowView := by
  let input : Var StoreDoubleChip.Inputs (ZMod p) := varFromOffset StoreDoubleChip.Inputs 0
  let offset := size StoreDoubleChip.Inputs
  let readerInput : Var Readers.ITypeReaderImmutable.Inputs (ZMod p) :=
    ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high,
      input.state.clk_0_16 + input.state.clk_16_24 * 65536, input.state.pc, 39⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, readerInput, StoreDoubleChip.circuit, StoreDoubleChip.main,
      Readers.ITypeReaderImmutable.circuit, circuit_norm]
  · intro env
    constructor <;>
      simp only [input, readerInput, StoreDoubleChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView, circuit_norm]

theorem storeDoubleChip_viewOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    (DecodedInstructionRow.toChipRow
      ⟨storeDoubleChipDescriptor (p := p), physical⟩ data).view =
      circuitRowViewOf StoreDoubleChip.circuit StoreDoubleChip.generation StoreDoubleChip.rowView
        (Environment.fromArray physical data) := by
  chipViewOfDecoded storeDouble

theorem storeDoubleChip_ramAccessOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    decodedRamAccess ⟨storeDoubleChipDescriptor (p := p), physical⟩ data =
      circuitRamAccessOf StoreDoubleChip.circuit StoreDoubleChip.generation StoreDoubleChip.ramAccessView
        (Environment.fromArray physical data) := by
  chipRamAccessOfDecoded storeDouble

theorem storeDoubleChip_viewClockBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (guarantees : ({ circuit := StoreDoubleChip.circuit (p := p), Assumptions := (StoreDoubleChip.circuit (p := p)).Assumptions, generation := StoreDoubleChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf StoreDoubleChip.circuit StoreDoubleChip.generation StoreDoubleChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    ViewClockBounds (circuitRowViewOf StoreDoubleChip.circuit StoreDoubleChip.generation StoreDoubleChip.rowView
      (Environment.fromArray physical data)) := by
  chipViewClockBoundsEnv storeDouble

theorem storeDoubleChip_timestampBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := StoreDoubleChip.circuit (p := p), Assumptions := (StoreDoubleChip.circuit (p := p)).Assumptions, generation := StoreDoubleChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (guarantees : ({ circuit := StoreDoubleChip.circuit (p := p), Assumptions := (StoreDoubleChip.circuit (p := p)).Assumptions, generation := StoreDoubleChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf StoreDoubleChip.circuit StoreDoubleChip.generation StoreDoubleChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    ImmutableRamTimestampBounds
      (circuitRowViewOf StoreDoubleChip.circuit StoreDoubleChip.generation StoreDoubleChip.rowView
        (Environment.fromArray physical data))
      (circuitRamAccessOf StoreDoubleChip.circuit StoreDoubleChip.generation StoreDoubleChip.ramAccessView
        (Environment.fromArray physical data)) := by
  rw [circuitRowViewOf_eq] at real ⊢
  rw [circuitRamAccessOf_eq]
  exact immutableRamTimestampBounds_of_contracts StoreDoubleChip.circuit StoreDoubleChip.generation
    StoreDoubleChip.rowView StoreDoubleChip.ramAccessView StoreDoubleChip.ramTimestampContract
    StoreDoubleChip.immutableItypeTimestampContract data physical constraints guarantees real

omit [Fact (2 ^ 25 < p)] in
theorem storeDoubleChip_isRam_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := StoreDoubleChip.circuit (p := p), Assumptions := (StoreDoubleChip.circuit (p := p)).Assumptions, generation := StoreDoubleChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf StoreDoubleChip.circuit StoreDoubleChip.generation StoreDoubleChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    RamAccessIsRam
      (circuitRamAccessOf StoreDoubleChip.circuit StoreDoubleChip.generation StoreDoubleChip.ramAccessView
        (Environment.fromArray physical data)) := by
  chipIsRamEnv storeDouble (fun input => input.is_real)

theorem storeDoubleChip_viewClockBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeDoubleChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  chipViewClockBounds storeDouble

theorem storeDoubleChip_timestampBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeDoubleChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ImmutableRamTimestampBounds (decoded.toChipRow data).view
      (decodedRamAccess decoded data) := by
  chipTimestampBounds storeDouble

theorem storeDoubleChip_isRam
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeDoubleChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    RamAccessIsRam (decodedRamAccess decoded data) := by
  chipIsRam storeDouble

omit [Fact (2 ^ 25 < p)] in
/-- StoreDouble's public exposed Memory list evaluates to the immutable RAM/I-type layout. -/
theorem storeDoubleChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    ({ circuit := StoreDoubleChip.circuit (p := p), Assumptions := (StoreDoubleChip.circuit (p := p)).Assumptions, generation := StoreDoubleChip.generation } : Component (ZMod p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (immutableRamMemoryInteractions
        (StoreDoubleChip.rowView
          (Eval.eval env (varFromOffset (F := ZMod p) StoreDoubleChip.Inputs 0))
          (Eval.eval env ((StoreDoubleChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) StoreDoubleChip.Inputs 0)
            (size StoreDoubleChip.Inputs))))
        (StoreDoubleChip.ramAccessView
          (Eval.eval env (varFromOffset (F := ZMod p) StoreDoubleChip.Inputs 0))
          (Eval.eval env ((StoreDoubleChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) StoreDoubleChip.Inputs 0)
            (size StoreDoubleChip.Inputs))))).map TypedInteraction.raw := by
  chipMemoryValues p storeDouble immutableRamMemoryInteractions
  simp only [ramPriorMessage, ramPushMessage, rtypePriorMessage, rtypeReadBackMessage,
    StoreDoubleChip.rowView, StoreDoubleChip.ramAccessView, AddressOperation.alignedValue,
    Circuits.Types.ITypeReader.toAdapterView, StoreDoubleChip.circuit, circuit_norm]
  simp only [FormalCircuitBase.output, circuit_norm]

theorem storeDoubleChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeDoubleChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      immutableRamMemoryInteractions (decoded.toChipRow data).view
        (decodedRamAccess decoded data) := by
  chipTypedMemoryInteractions p storeDouble immutableRamMemoryInteractions

/-- StoreDouble instantiates the authenticated immutable RAM/I-type interaction shape. -/
noncomputable def storeDoubleChip_immutableRamMemoryInteractionShape :
    ImmutableRamMemoryInteractionShape (storeDoubleChipDescriptor (p := p)) where
  access := decodedRamAccess
  access_eq := by
    chipShapeAccessEq
  interactions := storeDoubleChip_typedMemoryInteractions_eq


end

variable [Fact (2 ^ 25 < p)]

private theorem storeDoubleChip_storeMemoryGroundingData_of_eq
    (chip : SupportedChip p) (shape : ImmutableRamMemoryInteractionShape chip)
    (chipEq : chip = storeDoubleChipDescriptor (p := p))
    (shapeEq : HEq shape
      (storeDoubleChip_immutableRamMemoryInteractionShape (p := p))) :
    StoreMemoryChipGroundingData chip shape := by
  subst chip
  cases shapeEq
  constructor
  · exact rfl
  · exact storeDoubleChip_viewClockBounds
  · exact storeDoubleChip_timestampBounds
  · exact storeDoubleChip_isRam
  · chip_field_rfl storeDoubleChipDescriptor (p := p)
  · chip_field_rfl storeDoubleChipDescriptor (p := p)
  · intro decoded data hchip real spec
    chip_subst storeDoubleChipDescriptor (p := p)
    let env := Environment.fromArray physical data
    let input := circuitRowInputOf (p := p) StoreDoubleChip.circuit StoreDoubleChip.generation env
    let cols := circuitRowOutputOf (p := p) StoreDoubleChip.circuit StoreDoubleChip.generation env
    have decodedSpec :
        ((storeDoubleChipDescriptor (p := p)).decodeRow data physical).chipSpec data :=
      spec
    have concreteSpec : StoreDoubleChip.Spec input cols data := by
      simpa only [input, cols, env] using
        storeDoubleSpec_of_decoded data physical decodedSpec
    have concreteReal : (StoreDoubleChip.rowView input cols).is_real = 1 := by
      simpa only [storeDoubleChip_viewOf_decoded, circuitRowViewOf_eq_typed,
        input, cols, env] using real
    have facts := storeDoubleChip_storeFacts input cols data concreteReal concreteSpec
    simpa only [storeDoubleChip_immutableRamMemoryInteractionShape,
      storeDoubleChip_viewOf_decoded, storeDoubleChip_ramAccessOf_decoded,
      circuitRowViewOf_eq_typed, circuitRamAccessOf_eq_typed, input, cols, env] using facts
  · intro proverData decoded hchip staticInputs real program decode memory
    have pulled := immutableRamPulledWords_isU64_of_shape
      storeDoubleChip_immutableRamMemoryInteractionShape decoded proverData hchip real memory
    chip_subst storeDoubleChipDescriptor (p := p)
    chip_base_immediate storeDoubleChip_viewOf_decoded, StoreDoubleChip.circuit,
      StoreDoubleChip.rowView
    have assumptions := storeDoubleAssumptions_env env proverData base immediate'
    exact (storeDoubleChipDescriptor_assumptions_iff env).mpr assumptions
  · exact storeDoubleChipDescriptor_rdGuard
  · intro proverData decoded hchip staticInputs real guard program decode
      openInputs state operands sourceA pulls
    have programSpec := staticInputs.programRowSpec real
    chip_subst storeDoubleChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input := circuitRowInputOf (p := p) StoreDoubleChip.circuit StoreDoubleChip.generation env
    let cols := circuitRowOutputOf (p := p) StoreDoubleChip.circuit StoreDoubleChip.generation env
    have concreteAssumptions : StoreDoubleChip.Assumptions input proverData :=
      (storeDoubleChipDescriptor_assumptions_iff env).mp openInputs.assumptions
    obtain ⟨baseBound, immediateBound⟩ := concreteAssumptions
    have pcBound : input.state.pc[0].val < 2 ^ 16 := by
      have bound := programSpec.2.1
      change
        ((DecodedInstructionRow.mk storeDoubleChipDescriptor physical).toChipRow
          proverData).view.state.pc[0].val < 2 ^ 16 at bound
      rw [storeDoubleChip_viewOf_decoded, circuitRowViewOf_eq_typed] at bound
      simpa only [input, cols, StoreDoubleChip.rowView] using bound
    have sourceAInput :
        ∀ idx : BitVec 5, (idx.toNat : ZMod p) = input.adapter.op_a →
          state.get_reg? idx =
            some (Word.toBitVec64 input.adapter.op_a_memory.prev_value) := by
      unfold SourceAValueBound at sourceA
      rw [storeDoubleChip_viewOf_decoded, circuitRowViewOf_eq_typed] at sourceA
      simpa only [input, cols, StoreDoubleChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView] using sourceA
    refine storeDoubleAdvanceReady_of_decoded proverData physical program state ?_
    change StoreDoubleChip.AdvanceReady input cols program state
    exact ⟨sourceAInput, baseBound, immediateBound, pcBound⟩

/-- StoreDouble's residue for the shared genuine-store constructor. -/
theorem storeDoubleChip_storeMemoryGroundingData :
    StoreMemoryChipGroundingData
      (storeDoubleChipDescriptor (p := p))
      storeDoubleChip_immutableRamMemoryInteractionShape :=
  storeDoubleChip_storeMemoryGroundingData_of_eq
    storeDoubleChipDescriptor storeDoubleChip_immutableRamMemoryInteractionShape rfl (HEq.rfl)

/-- **The StoreDouble bundle instance**, assembled by the shared store constructor. -/
theorem storeDoubleChip_groundingContracts :
    ChipGroundingContracts (storeDoubleChipDescriptor (p := p)) :=
  storeDoubleChip_storeMemoryGroundingData.toContracts


end SP1Clean.Soundness
