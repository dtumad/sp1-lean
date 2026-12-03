import SP1Clean.Machine.Grounding.Contracts
import SP1Clean.Alignment.Chips.LoadDoubleChip.Contracts

/-! # LoadDouble instruction grounding -/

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

/-- The LoadDouble descriptor in the supported Core registry. -/
def loadDoubleChipDescriptor : SupportedChip p :=
  ⟨.loadDouble, LoadDoubleChip.kind, LoadDoubleChip.circuit, LoadDoubleChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
theorem loadDoubleChipDescriptor_table :
    (loadDoubleChipDescriptor (p := p)).table =
      ({ circuit := LoadDoubleChip.circuit (p := p), Assumptions := (LoadDoubleChip.circuit (p := p)).Assumptions, generation := LoadDoubleChip.generation } : Component (ZMod p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadDoubleChipDescriptor_rdGuard :
    (loadDoubleChipDescriptor (p := p)).rdGuard = .nonX0 := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadDoubleChipDescriptor_view (input : LoadDoubleChip.Inputs (ZMod p))
    (output : LoadDoubleChip.Columns (ZMod p)) :
    (loadDoubleChipDescriptor (p := p)).kind.view input output =
      LoadDoubleChip.rowView input output := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadDoubleChipDescriptor_ramAccess (input : LoadDoubleChip.Inputs (ZMod p))
    (output : LoadDoubleChip.Columns (ZMod p)) :
    (loadDoubleChipDescriptor (p := p)).kind.ramAccess input output =
      some (LoadDoubleChip.ramAccessView input output) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadDoubleChipDescriptor_assumptions_iff
    (env : Environment (ZMod p)) :
    (loadDoubleChipDescriptor (p := p)).table.CircuitAssumptions env ↔
      LoadDoubleChip.Assumptions
        (circuitRowInputOf LoadDoubleChip.circuit LoadDoubleChip.generation env) env.data := by
  chipAssumptionsIff loadDouble

omit [Fact (2 ^ 25 < p)] in
/-- Assemble LoadDouble's assumptions from the grounded base, immediate, and prior RAM word. -/
theorem loadDoubleAssumptions_env
    (env : Environment (ZMod p)) (data : ProverData (ZMod p))
    (base : Word.isU64
      ((circuitRowViewOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.rowView env).adapter.op_b_memory.prev_value))
    (immediate : Word.isU64
      (circuitRowViewOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.rowView env).adapter.op_c)
    (ram : Word.isU64
      (circuitRamAccessOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.ramAccessView env).priorValue) :
    LoadDoubleChip.Assumptions
      (circuitRowInputOf LoadDoubleChip.circuit LoadDoubleChip.generation env) data := by
  chipLoadAssumptionsEnv loadDouble

/-- Specialize the folded semantic-row transport to LoadDouble. -/
theorem loadDoubleSpec_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (h : ((loadDoubleChipDescriptor (p := p)).decodeRow data physical).chipSpec data) :
    LoadDoubleChip.Spec
      (circuitRowInputOf LoadDoubleChip.circuit LoadDoubleChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf LoadDoubleChip.circuit LoadDoubleChip.generation
        (Environment.fromArray physical data))
      data := by
  unfold loadDoubleChipDescriptor at h
  exact chipSpec_of_literalDescriptor LoadDoubleChip.kind LoadDoubleChip.circuit LoadDoubleChip.generation
    rfl .loadDouble data physical h

/-- Specialize the folded readiness transport to LoadDouble. -/
theorem loadDoubleAdvanceReady_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (program : GuestProgram) (state : SailState)
    (h : LoadDoubleChip.AdvanceReady
      (circuitRowInputOf LoadDoubleChip.circuit LoadDoubleChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf LoadDoubleChip.circuit LoadDoubleChip.generation
        (Environment.fromArray physical data))
      program state) :
    ((loadDoubleChipDescriptor (p := p)).decodeRow data physical).kind.advanceReady
      ((loadDoubleChipDescriptor (p := p)).decodeRow data physical).inputs
      ((loadDoubleChipDescriptor (p := p)).decodeRow data physical).cols
      program state := by
  unfold loadDoubleChipDescriptor
  apply advanceReady_of_literalDescriptor LoadDoubleChip.kind LoadDoubleChip.circuit LoadDoubleChip.generation
    rfl .loadDouble data physical program state
  exact h

omit [Fact (2 ^ 25 < p)] in
/-- LoadDouble's folded view exposes its physical non-x0 route flag without evaluating the output. -/
theorem loadDoubleView_opA0 (env : Environment (ZMod p)) :
    (circuitRowViewOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.rowView env).adapter.op_a_0 =
      Expression.eval env
        (varFromOffset (F := ZMod p) LoadDoubleChip.Inputs 0).adapter.op_a_0 := by
  rw [circuitRowViewOf_eq_typed]
  simp only [LoadDoubleChip.rowView]
  rw [circuitRowInputOf_eq_eval]
  change (Eval.eval env (varFromOffset (F := ZMod p) LoadDoubleChip.Inputs 0)).adapter.op_a_0 = _
  rw [ProvableStruct.eval_var_eq_eval]
  exact Readers.ITypeReader.eval_opA0 env _

omit [Fact (2 ^ 25 < p)] in
theorem LoadDoubleChip.ramTimestampContract :
    CircuitRamAccessTimestampContract (p := p) (LoadDoubleChip.circuit (p := p))
      LoadDoubleChip.rowView
      (fun input cols => some (LoadDoubleChip.ramAccessView input cols)) := by
  let input : Var LoadDoubleChip.Inputs (ZMod p) := varFromOffset LoadDoubleChip.Inputs 0
  let offset := size LoadDoubleChip.Inputs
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
      input.memory_access.prev_value, input.is_real⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, addressInput, readerInput, LoadDoubleChip.circuit,
      LoadDoubleChip.main, Readers.MemoryAccess.circuit, AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    constructor <;>
      simp only [input, readerInput, LoadDoubleChip.circuit, LoadDoubleChip.rowView,
        LoadDoubleChip.ramAccessView, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem LoadDoubleChip.ramAddressContract :
    CircuitRamAddressContract (p := p) (LoadDoubleChip.circuit (p := p))
      (fun input cols => some (LoadDoubleChip.ramAccessView input cols))
      (fun input => input.is_real) := by
  let input : Var LoadDoubleChip.Inputs (ZMod p) := varFromOffset LoadDoubleChip.Inputs 0
  let offset := size LoadDoubleChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, 0, 0, input.is_real⟩
  refine .intro offset addressInput ?_ ?_ ?_
  · simp only [input, offset, addressInput, LoadDoubleChip.circuit, LoadDoubleChip.main,
      AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    simp only [input, offset, addressInput, LoadDoubleChip.circuit,
      LoadDoubleChip.ramAccessView, AddressOperation.alignedValue,
      AddressOperation.circuit, circuit_norm]
    simp only [FormalCircuitBase.output, circuit_norm]
  · intro env
    simp only [input, addressInput, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem LoadDoubleChip.itypeTimestampContract :
    CircuitITypeTimestampContract (p := p) (LoadDoubleChip.circuit (p := p))
      LoadDoubleChip.rowView := by
  let input : Var LoadDoubleChip.Inputs (ZMod p) := varFromOffset LoadDoubleChip.Inputs 0
  let offset := size LoadDoubleChip.Inputs
  let readerInput : Var Readers.ITypeReader.Inputs (ZMod p) :=
    ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high,
      input.state.clk_0_16 + input.state.clk_16_24 * 65536,
      input.state.pc, 35, input.memory_access.prev_value[0],
      input.memory_access.prev_value[1], input.memory_access.prev_value[2],
      input.memory_access.prev_value[3]⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, readerInput, LoadDoubleChip.circuit, LoadDoubleChip.main,
      Readers.ITypeReader.circuit, circuit_norm]
  · intro env
    constructor <;>
      simp only [input, readerInput, LoadDoubleChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView, circuit_norm]

theorem loadDoubleChip_viewOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    (DecodedInstructionRow.toChipRow
      ⟨loadDoubleChipDescriptor (p := p), physical⟩ data).view =
      circuitRowViewOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.rowView
        (Environment.fromArray physical data) := by
  chipViewOfDecoded loadDouble

theorem loadDoubleChip_ramAccessOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    decodedRamAccess ⟨loadDoubleChipDescriptor (p := p), physical⟩ data =
      circuitRamAccessOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.ramAccessView
        (Environment.fromArray physical data) := by
  chipRamAccessOfDecoded loadDouble

theorem loadDoubleChip_viewClockBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (guarantees : ({ circuit := LoadDoubleChip.circuit (p := p), Assumptions := (LoadDoubleChip.circuit (p := p)).Assumptions, generation := LoadDoubleChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    ViewClockBounds (circuitRowViewOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.rowView
      (Environment.fromArray physical data)) := by
  chipViewClockBoundsEnv loadDouble

theorem loadDoubleChip_timestampBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := LoadDoubleChip.circuit (p := p), Assumptions := (LoadDoubleChip.circuit (p := p)).Assumptions, generation := LoadDoubleChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (guarantees : ({ circuit := LoadDoubleChip.circuit (p := p), Assumptions := (LoadDoubleChip.circuit (p := p)).Assumptions, generation := LoadDoubleChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    LoadMemoryTimestampBounds
      (circuitRowViewOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.rowView
        (Environment.fromArray physical data))
      (circuitRamAccessOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.ramAccessView
        (Environment.fromArray physical data)) := by
  rw [circuitRowViewOf_eq] at real ⊢
  rw [circuitRamAccessOf_eq]
  exact loadMemoryTimestampBounds_of_contracts LoadDoubleChip.circuit LoadDoubleChip.generation
    LoadDoubleChip.rowView LoadDoubleChip.ramAccessView
    LoadDoubleChip.ramTimestampContract LoadDoubleChip.itypeTimestampContract
    data physical constraints guarantees real

omit [Fact (2 ^ 25 < p)] in
theorem loadDoubleChip_isRam_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := LoadDoubleChip.circuit (p := p), Assumptions := (LoadDoubleChip.circuit (p := p)).Assumptions, generation := LoadDoubleChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    RamAccessIsRam
      (circuitRamAccessOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.ramAccessView
        (Environment.fromArray physical data)) := by
  chipIsRamEnv loadDouble (fun input => input.is_real)

theorem loadDoubleChip_viewClockBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadDoubleChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  chipViewClockBounds loadDouble

theorem loadDoubleChip_timestampBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadDoubleChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    LoadMemoryTimestampBounds (decoded.toChipRow data).view
      (decodedRamAccess decoded data) := by
  chipTimestampBounds loadDouble

theorem loadDoubleChip_isRam
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadDoubleChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    RamAccessIsRam (decodedRamAccess decoded data) := by
  chipIsRam loadDouble

omit [Fact (2 ^ 25 < p)] in
/-- LoadDouble's public exposed Memory list evaluates to the normal-load six-message layout. -/
theorem loadDoubleChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    ({ circuit := LoadDoubleChip.circuit (p := p), Assumptions := (LoadDoubleChip.circuit (p := p)).Assumptions, generation := LoadDoubleChip.generation } : Component (ZMod p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (loadMemoryInteractions
        (LoadDoubleChip.rowView
          (Eval.eval env (varFromOffset (F := ZMod p) LoadDoubleChip.Inputs 0))
          (Eval.eval env ((LoadDoubleChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) LoadDoubleChip.Inputs 0)
            (size LoadDoubleChip.Inputs))))
        (LoadDoubleChip.ramAccessView
          (Eval.eval env (varFromOffset (F := ZMod p) LoadDoubleChip.Inputs 0))
          (Eval.eval env ((LoadDoubleChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) LoadDoubleChip.Inputs 0)
            (size LoadDoubleChip.Inputs))))).map TypedInteraction.raw := by
  chipMemoryValues p loadDouble loadMemoryInteractions
  simp only [ramPriorMessage, ramPushMessage, rtypePriorMessage, rtypeReadBackMessage,
    rtypeWriteMessage, LoadDoubleChip.rowView, LoadDoubleChip.ramAccessView,
    AddressOperation.alignedValue, Circuits.Types.ITypeReader.toAdapterView,
    LoadDoubleChip.circuit, circuit_norm]
  simp only [FormalCircuitBase.output, circuit_norm]

/-- Lift LoadDouble's evaluated six-message list to the folded decoded-row boundary. -/
theorem loadDoubleChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadDoubleChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      loadMemoryInteractions (decoded.toChipRow data).view
        (decodedRamAccess decoded data) := by
  chipTypedMemoryInteractions p loadDouble loadMemoryInteractions

/-- LoadDouble instantiates the authenticated normal-load interaction shape. -/
noncomputable def loadDoubleChip_loadMemoryInteractionShape :
    LoadMemoryInteractionShape (loadDoubleChipDescriptor (p := p)) where
  access := decodedRamAccess
  access_eq := by
    chipShapeAccessEq
  interactions := loadDoubleChip_typedMemoryInteractions_eq


end

variable [Fact (2 ^ 25 < p)]

private theorem loadDoubleChip_loadMemoryGroundingData_of_eq
    (chip : SupportedChip p) (shape : LoadMemoryInteractionShape chip)
    (chipEq : chip = loadDoubleChipDescriptor (p := p))
    (shapeEq : HEq shape (loadDoubleChip_loadMemoryInteractionShape (p := p))) :
    LoadMemoryChipGroundingData chip shape := by
  subst chip
  cases shapeEq
  constructor
  · exact rfl
  · exact loadDoubleChip_viewClockBounds
  · exact loadDoubleChip_timestampBounds
  · exact loadDoubleChip_isRam
  · chip_field_rfl loadDoubleChipDescriptor (p := p)
  · chip_field_rfl loadDoubleChipDescriptor (p := p)
  · chip_field_rfl loadDoubleChipDescriptor (p := p)
  · chip_field_rfl loadDoubleChipDescriptor (p := p)
  · intro proverData decoded hchip staticInputs real program decode memory
    have pulled := loadPulledWords_isU64_of_shape
      loadDoubleChip_loadMemoryInteractionShape decoded proverData hchip real memory
    chip_subst loadDoubleChipDescriptor (p := p)
    chip_base_immediate loadDoubleChip_viewOf_decoded, LoadDoubleChip.circuit,
      LoadDoubleChip.rowView
    have ram : Word.isU64
        (circuitRamAccessOf LoadDoubleChip.circuit LoadDoubleChip.generation
          LoadDoubleChip.ramAccessView env).priorValue := by
      simpa only [loadDoubleChip_loadMemoryInteractionShape,
        loadDoubleChip_ramAccessOf_decoded, env] using pulled.1
    have assumptions :=
      loadDoubleAssumptions_env env proverData base immediate' ram
    change LoadDoubleChip.Assumptions
      (({ circuit := LoadDoubleChip.circuit (p := p), Assumptions := (LoadDoubleChip.circuit (p := p)).Assumptions, generation := LoadDoubleChip.generation } : Component (ZMod p)).rowInput env)
      proverData
    rw [← circuitRowInputOf_eq_component]
    exact assumptions
  · exact loadDoubleChipDescriptor_rdGuard
  · intro proverData decoded hchip rowConstraints real
    chip_subst loadDoubleChipDescriptor (p := p)
    rw [loadDoubleChip_viewOf_decoded, loadDoubleView_opA0]
    let input : Var LoadDoubleChip.Inputs (ZMod p) :=
      varFromOffset LoadDoubleChip.Inputs 0
    let offset := size LoadDoubleChip.Inputs
    have mainConstraints :
        Operations.ConstraintsHold (Environment.fromArray physical proverData)
          ((LoadDoubleChip.main input).operations offset) :=
      (Component.constraintsHold_iff _).mp rowConstraints
    exact LoadDoubleChip.eval_inputOpA0_eq_zero_of_mainConstraints
      input offset (Environment.fromArray physical proverData) mainConstraints
  · intro proverData decoded hchip staticInputs real guard program decode
      openInputs state operands sourceA pulls
    have rowConstraints := staticInputs.constraints
    have programSpec := staticInputs.programRowSpec real
    have chipSpec := staticInputs.chipSpec openInputs
    have isRam := loadDoubleChip_isRam decoded proverData hchip rowConstraints real
    chip_subst loadDoubleChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input := circuitRowInputOf (p := p) LoadDoubleChip.circuit LoadDoubleChip.generation env
    let cols := circuitRowOutputOf (p := p) LoadDoubleChip.circuit LoadDoubleChip.generation env
    let access :=
      circuitRamAccessOf LoadDoubleChip.circuit LoadDoubleChip.generation LoadDoubleChip.ramAccessView env
    have decodedSpec :
        ((loadDoubleChipDescriptor (p := p)).decodeRow proverData physical).chipSpec
          proverData := chipSpec
    have spec : LoadDoubleChip.Spec input cols proverData := by
      simpa only [input, cols, env] using
        loadDoubleSpec_of_decoded proverData physical decodedSpec
    have realInput : input.is_real = 1 := by
      unfold ChipRow.is_real at real
      rw [loadDoubleChip_viewOf_decoded, circuitRowViewOf_eq_typed] at real
      simpa only [input, cols, LoadDoubleChip.rowView] using real
    have concreteAssumptions : LoadDoubleChip.Assumptions input proverData :=
      (loadDoubleChipDescriptor_assumptions_iff env).mp openInputs.assumptions
    obtain ⟨baseBound, immediateBound, priorBound⟩ := concreteAssumptions
    have guardInput : input.adapter.op_a ≠ 0 := by
      unfold RdGuardFact at guard
      rw [loadDoubleChipDescriptor_rdGuard] at guard
      change
        ((DecodedInstructionRow.mk loadDoubleChipDescriptor physical).toChipRow
          proverData).view.adapter.op_a ≠ 0 at guard
      rw [loadDoubleChip_viewOf_decoded, circuitRowViewOf_eq_typed] at guard
      simpa only [input, cols, LoadDoubleChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView] using guard
    have pcBound : input.state.pc[0].val < 2 ^ 16 := by
      have bound := programSpec.2.1
      change
        ((DecodedInstructionRow.mk loadDoubleChipDescriptor physical).toChipRow
          proverData).view.state.pc[0].val < 2 ^ 16 at bound
      rw [loadDoubleChip_viewOf_decoded, circuitRowViewOf_eq_typed] at bound
      simpa only [input, cols, LoadDoubleChip.rowView] using bound
    let addressInput : AddressOperation.Inputs (ZMod p) :=
      ⟨input.op_b_val, input.op_c_imm, 0, 0, 0, input.is_real⟩
    have addressFacts := AddressOperation.effectiveAddress_facts
      baseBound immediateBound
        (AddressOperation.validAddress_of_spec (spec.1.2.2.2 realInput))
    have alignment : (AddressOperation.effectiveAddress addressInput).toNat % 8 = 0 := by
      rw [← addressFacts.2.2]
      simp only [ZMod.val_zero, zero_add]
    have highBound :
        (AddressOperation.effectiveAddress addressInput).toNat + 8 ≤ 2 ^ 48 := by
      have high :
          (AddressOperation.effectiveAddress addressInput).toNat < 2 ^ 48 := by
        simpa only [addressInput] using addressFacts.1
      have divides : 8 ∣ (AddressOperation.effectiveAddress addressInput).toNat :=
        Nat.dvd_of_mod_eq_zero alignment
      obtain ⟨k, hk⟩ := divides
      omega
    have limbBounds := Word.lt_cases_of_isU64 priorBound
    have stateBytes (i : Fin 8) :
        state.mem.get? ((ramCellOfAccess access).baseAddr.toNat + i.val) =
          some (wordBytes (Word.toBitVec64 access.priorValue))[i] := by
      have raw := ramPriorByte_of_loadShape loadDoubleChip_loadMemoryInteractionShape
        (DecodedInstructionRow.mk loadDoubleChipDescriptor physical) proverData
        rfl real isRam pulls i
      simpa only [loadDoubleChip_loadMemoryInteractionShape,
        loadDoubleChip_ramAccessOf_decoded, access, env] using raw
    have accessAddress :
        access.address =
          AddressOperation.alignedValue addressInput cols.address_operation := by
      dsimp only [access]
      rw [circuitRamAccessOf_eq_typed]
      simp only [LoadDoubleChip.ramAccessView, addressInput, input, cols]
    have effectiveAddress :=
      effectiveAddress_eq_ramCellBase_add_offset addressInput cols.address_operation
        access accessAddress (spec.1.2.2.2 realInput) baseBound immediateBound
    have priorValueEq :
        access.priorValue = input.memory_access.prev_value := by
      dsimp only [access]
      rw [circuitRamAccessOf_eq_typed]
      rfl
    have memoryAt (i : Fin 8) (k : ℕ) (indexEq : i.val = k)
        (byteEq : (wordBytes (Word.toBitVec64 input.memory_access.prev_value))[i] =
          BitVec.ofNat 8
            (if k = 0 then input.memory_access.prev_value[0].val
             else if k = 1 then input.memory_access.prev_value[0].val >>> 8
             else if k = 2 then input.memory_access.prev_value[1].val
             else if k = 3 then input.memory_access.prev_value[1].val >>> 8
             else if k = 4 then input.memory_access.prev_value[2].val
             else if k = 5 then input.memory_access.prev_value[2].val >>> 8
             else if k = 6 then input.memory_access.prev_value[3].val
             else input.memory_access.prev_value[3].val >>> 8)) :
        state.mem.get? ((AddressOperation.effectiveAddress addressInput).toNat + k) =
          some (BitVec.ofNat 8
            (if k = 0 then input.memory_access.prev_value[0].val
             else if k = 1 then input.memory_access.prev_value[0].val >>> 8
             else if k = 2 then input.memory_access.prev_value[1].val
             else if k = 3 then input.memory_access.prev_value[1].val >>> 8
             else if k = 4 then input.memory_access.prev_value[2].val
             else if k = 5 then input.memory_access.prev_value[2].val >>> 8
             else if k = 6 then input.memory_access.prev_value[3].val
             else input.memory_access.prev_value[3].val >>> 8)) := by
      calc
        state.mem.get? ((AddressOperation.effectiveAddress addressInput).toNat + k) =
            state.mem.get? ((ramCellOfAccess access).baseAddr.toNat + i.val) := by
              apply congrArg state.mem.get?
              rw [effectiveAddress, indexEq]
              simp only [addressInput, addressOffset, ZMod.val_zero]
              omega
        _ = some (wordBytes (Word.toBitVec64 access.priorValue))[i] := stateBytes i
        _ = _ := by rw [priorValueEq, byteEq]
    have memoryByte₀Get := memoryAt ⟨0, by omega⟩ 0 rfl
      (by simpa using wordBytes_zero input.memory_access.prev_value priorBound)
    have memoryByte₁Get := memoryAt ⟨1, by omega⟩ 1 rfl
      (by simpa using wordBytes_one input.memory_access.prev_value priorBound)
    have memoryByte₂Get := memoryAt ⟨2, by omega⟩ 2 rfl
      (by simpa using wordBytes_two input.memory_access.prev_value priorBound)
    have memoryByte₃Get := memoryAt ⟨3, by omega⟩ 3 rfl
      (by simpa using wordBytes_three input.memory_access.prev_value priorBound)
    have memoryByte₄Get := memoryAt ⟨4, by omega⟩ 4 rfl
      (by simpa using wordBytes_four input.memory_access.prev_value priorBound)
    have memoryByte₅Get := memoryAt ⟨5, by omega⟩ 5 rfl
      (by simpa using wordBytes_five input.memory_access.prev_value priorBound)
    have memoryByte₆Get := memoryAt ⟨6, by omega⟩ 6 rfl
      (by simpa using wordBytes_six input.memory_access.prev_value priorBound)
    have memoryByte₇Get := memoryAt ⟨7, by omega⟩ 7 rfl
      (by simpa using wordBytes_seven input.memory_access.prev_value priorBound)
    have memoryByte₀ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat]? =
          some (BitVec.ofNat 8 input.memory_access.prev_value[0].val) := by
      simpa using memoryByte₀Get
    have memoryByte₁ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat + 1]? =
          some (BitVec.ofNat 8 (input.memory_access.prev_value[0].val >>> 8)) := by
      simpa using memoryByte₁Get
    have memoryByte₂ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat + 2]? =
          some (BitVec.ofNat 8 input.memory_access.prev_value[1].val) := by
      simpa using memoryByte₂Get
    have memoryByte₃ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat + 3]? =
          some (BitVec.ofNat 8 (input.memory_access.prev_value[1].val >>> 8)) := by
      simpa using memoryByte₃Get
    have memoryByte₄ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat + 4]? =
          some (BitVec.ofNat 8 input.memory_access.prev_value[2].val) := by
      simpa using memoryByte₄Get
    have memoryByte₅ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat + 5]? =
          some (BitVec.ofNat 8 (input.memory_access.prev_value[2].val >>> 8)) := by
      simpa using memoryByte₅Get
    have memoryByte₆ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat + 6]? =
          some (BitVec.ofNat 8 input.memory_access.prev_value[3].val) := by
      simpa using memoryByte₆Get
    have memoryByte₇ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat + 7]? =
          some (BitVec.ofNat 8 (input.memory_access.prev_value[3].val >>> 8)) := by
      simpa using memoryByte₇Get
    have ready : LoadDoubleChip.AdvanceReady input cols program state := by
      refine ⟨guardInput, pcBound, limbBounds.1, limbBounds.2.1, limbBounds.2.2.1,
        limbBounds.2.2.2, alignment, highBound, addressFacts.2.1,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadDoubleChip.Inputs.op_b_val, LoadDoubleChip.Inputs.op_c_imm] using memoryByte₀
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadDoubleChip.Inputs.op_b_val, LoadDoubleChip.Inputs.op_c_imm] using memoryByte₁
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadDoubleChip.Inputs.op_b_val, LoadDoubleChip.Inputs.op_c_imm] using memoryByte₂
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadDoubleChip.Inputs.op_b_val, LoadDoubleChip.Inputs.op_c_imm] using memoryByte₃
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadDoubleChip.Inputs.op_b_val, LoadDoubleChip.Inputs.op_c_imm] using memoryByte₄
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadDoubleChip.Inputs.op_b_val, LoadDoubleChip.Inputs.op_c_imm] using memoryByte₅
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadDoubleChip.Inputs.op_b_val, LoadDoubleChip.Inputs.op_c_imm] using memoryByte₆
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadDoubleChip.Inputs.op_b_val, LoadDoubleChip.Inputs.op_c_imm] using memoryByte₇
    exact loadDoubleAdvanceReady_of_decoded proverData physical program state
      (by simpa only [input, cols, env] using ready)

/-- LoadDouble's residue for the shared register-writing load constructor. -/
theorem loadDoubleChip_loadMemoryGroundingData :
    LoadMemoryChipGroundingData (loadDoubleChipDescriptor (p := p))
      loadDoubleChip_loadMemoryInteractionShape :=
  loadDoubleChip_loadMemoryGroundingData_of_eq
    loadDoubleChipDescriptor loadDoubleChip_loadMemoryInteractionShape rfl (HEq.rfl)

/-- **The LoadDouble bundle instance**, assembled by the shared load constructor. -/
theorem loadDoubleChip_groundingContracts :
    ChipGroundingContracts (loadDoubleChipDescriptor (p := p)) :=
  loadDoubleChip_loadMemoryGroundingData.toContracts


end SP1Clean.Soundness
