import SP1Clean.Machine.Grounding.Contracts
import SP1Clean.Alignment.Chips.LoadHalfChip.Contracts

/-! # LoadHalf instruction grounding -/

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

/-- The LoadHalf descriptor in the supported Core registry. -/
def loadHalfChipDescriptor : SupportedChip p :=
  ⟨.loadHalf, LoadHalfChip.kind, LoadHalfChip.circuit, LoadHalfChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
theorem loadHalfChipDescriptor_table :
    (loadHalfChipDescriptor (p := p)).table =
      ({ circuit := LoadHalfChip.circuit (p := p), Assumptions := (LoadHalfChip.circuit (p := p)).Assumptions, generation := LoadHalfChip.generation } : Component (ZMod p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadHalfChipDescriptor_rdGuard :
    (loadHalfChipDescriptor (p := p)).rdGuard = .nonX0 := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadHalfChipDescriptor_view (input : LoadHalfChip.Inputs (ZMod p))
    (output : LoadHalfChip.Columns (ZMod p)) :
    (loadHalfChipDescriptor (p := p)).kind.view input output =
      LoadHalfChip.rowView input output := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadHalfChipDescriptor_ramAccess (input : LoadHalfChip.Inputs (ZMod p))
    (output : LoadHalfChip.Columns (ZMod p)) :
    (loadHalfChipDescriptor (p := p)).kind.ramAccess input output =
      some (LoadHalfChip.ramAccessView input output) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadHalfChipDescriptor_assumptions_iff
    (env : Environment (ZMod p)) :
    (loadHalfChipDescriptor (p := p)).table.CircuitAssumptions env ↔
      LoadHalfChip.Assumptions
        (circuitRowInputOf LoadHalfChip.circuit LoadHalfChip.generation env) env.data := by
  chipAssumptionsIff loadHalf

omit [Fact (2 ^ 25 < p)] in
/-- Assemble LoadHalf's assumptions from the grounded base, immediate, and prior RAM word. -/
theorem loadHalfAssumptions_env
    (env : Environment (ZMod p)) (data : ProverData (ZMod p))
    (base : Word.isU64
      ((circuitRowViewOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.rowView env).adapter.op_b_memory.prev_value))
    (immediate : Word.isU64
      (circuitRowViewOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.rowView env).adapter.op_c)
    (ram : Word.isU64
      (circuitRamAccessOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.ramAccessView env).priorValue) :
    LoadHalfChip.Assumptions
      (circuitRowInputOf LoadHalfChip.circuit LoadHalfChip.generation env) data := by
  chipLoadAssumptionsEnv loadHalf

/-- Specialize the folded semantic-row transport to LoadHalf. -/
theorem loadHalfSpec_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (h : ((loadHalfChipDescriptor (p := p)).decodeRow data physical).chipSpec data) :
    LoadHalfChip.Spec
      (circuitRowInputOf LoadHalfChip.circuit LoadHalfChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf LoadHalfChip.circuit LoadHalfChip.generation
        (Environment.fromArray physical data))
      data := by
  unfold loadHalfChipDescriptor at h
  exact chipSpec_of_literalDescriptor LoadHalfChip.kind LoadHalfChip.circuit LoadHalfChip.generation
    rfl .loadHalf data physical h

/-- Specialize the folded readiness transport to LoadHalf. -/
theorem loadHalfAdvanceReady_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (program : GuestProgram) (state : SailState)
    (h : LoadHalfChip.AdvanceReady
      (circuitRowInputOf LoadHalfChip.circuit LoadHalfChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf LoadHalfChip.circuit LoadHalfChip.generation
        (Environment.fromArray physical data))
      program state) :
    ((loadHalfChipDescriptor (p := p)).decodeRow data physical).kind.advanceReady
      ((loadHalfChipDescriptor (p := p)).decodeRow data physical).inputs
      ((loadHalfChipDescriptor (p := p)).decodeRow data physical).cols
      program state := by
  unfold loadHalfChipDescriptor
  apply advanceReady_of_literalDescriptor LoadHalfChip.kind LoadHalfChip.circuit LoadHalfChip.generation
    rfl .loadHalf data physical program state
  exact h

omit [Fact (2 ^ 25 < p)] in
/-- LoadHalf's folded view exposes its physical non-x0 route flag without evaluating the output. -/
theorem loadHalfView_opA0 (env : Environment (ZMod p)) :
    (circuitRowViewOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.rowView env).adapter.op_a_0 =
      Expression.eval env
        (varFromOffset (F := ZMod p) LoadHalfChip.Inputs 0).adapter.op_a_0 := by
  rw [circuitRowViewOf_eq_typed]
  simp only [LoadHalfChip.rowView]
  rw [circuitRowInputOf_eq_eval]
  change (Eval.eval env (varFromOffset (F := ZMod p) LoadHalfChip.Inputs 0)).adapter.op_a_0 = _
  rw [ProvableStruct.eval_var_eq_eval]
  exact Readers.ITypeReader.eval_opA0 env _

omit [Fact (2 ^ 25 < p)] in
/-- A real LoadHalf row selects exactly one of LH and LHU. -/
theorem loadHalf_oneHot
    (input : LoadHalfChip.Inputs (ZMod p))
    (cols : LoadHalfChip.Columns (ZMod p))
    (data : ProverData (ZMod p))
    (spec : LoadHalfChip.Spec input cols data)
    (real : LoadHalfChip.isReal input = 1) :
    (input.is_lh = 1 ∧ input.is_lhu = 0) ∨
      (input.is_lhu = 1 ∧ input.is_lh = 0) := by
  obtain ⟨_, _, _, _, _, _, _, lhBinary, lhuBinary, _⟩ := spec
  rcases lhBinary with lhZero | lhOne
  · rcases lhuBinary with lhuZero | lhuOne
    · rw [LoadHalfChip.isReal, lhZero, lhuZero] at real
      simp at real
    · exact Or.inr ⟨lhuOne, lhZero⟩
  · rcases lhuBinary with lhuZero | lhuOne
    · exact Or.inl ⟨lhOne, lhuZero⟩
    · rw [LoadHalfChip.isReal, lhOne, lhuOne] at real
      have oneZero : (1 : ZMod p) = 0 := by linear_combination real
      exact (one_ne_zero oneZero).elim

omit [Fact (2 ^ 25 < p)] in
/-- LoadHalf's selector equations identify the two architectural bytes at its aligned effective
address. -/
theorem loadHalf_selectedBytes
    (input : LoadHalfChip.Inputs (ZMod p))
    (cols : LoadHalfChip.Columns (ZMod p))
    (data : ProverData (ZMod p))
    (spec : LoadHalfChip.Spec input cols data)
    (priorBound : Word.isU64 input.memory_access.prev_value) :
    ∃ i₀ i₁ : Fin 8,
      i₀.val = addressOffset
        ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0],
          input.offset_bit[1], LoadHalfChip.isReal input⟩ ∧
      i₁.val = addressOffset
        ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0],
          input.offset_bit[1], LoadHalfChip.isReal input⟩ + 1 ∧
      input.selected_half.val < 65536 ∧
      (wordBytes (Word.toBitVec64 input.memory_access.prev_value))[i₀] =
        BitVec.ofNat 8 input.selected_half.val ∧
      (wordBytes (Word.toBitVec64 input.memory_access.prev_value))[i₁] =
        BitVec.ofNat 8 (input.selected_half.val >>> 8) := by
  obtain ⟨address, _memory, _msb, _reader, limbSelect, _route, _unsigned,
    _lhBinary, _lhuBinary, _realBinary⟩ := spec
  have bitOneBinary := address.2.1
  have bitTwoBinary := address.2.2.1
  change (input.offset_bit[0] = 0 ∨ input.offset_bit[0] = 1) at bitOneBinary
  change (input.offset_bit[1] = 0 ∨ input.offset_bit[1] = 1) at bitTwoBinary
  have selectedZero
      (bitOne : input.offset_bit[0] = 0)
      (bitTwo : input.offset_bit[1] = 0) :
      input.selected_half = input.memory_access.prev_value[0] := by
    apply sub_eq_zero.mp
    simpa [bitOne, bitTwo] using limbSelect.1
  have selectedOne
      (bitOne : input.offset_bit[0] = 1)
      (bitTwo : input.offset_bit[1] = 0) :
      input.selected_half = input.memory_access.prev_value[1] := by
    symm
    apply sub_eq_zero.mp
    simpa [bitOne, bitTwo] using limbSelect.2.1
  have selectedTwo
      (bitOne : input.offset_bit[0] = 0)
      (bitTwo : input.offset_bit[1] = 1) :
      input.selected_half = input.memory_access.prev_value[2] := by
    symm
    apply sub_eq_zero.mp
    simpa [bitOne, bitTwo] using limbSelect.2.2.1
  have selectedThree
      (bitOne : input.offset_bit[0] = 1)
      (bitTwo : input.offset_bit[1] = 1) :
      input.selected_half = input.memory_access.prev_value[3] := by
    apply sub_eq_zero.mp
    simpa [bitOne, bitTwo] using limbSelect.2.2.2
  have limbBounds := Word.lt_cases_of_isU64 priorBound
  have valOne : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt]
    have := Fact.out (p := 2 ^ 17 < p)
    omega
  rcases bitTwoBinary with bitTwo | bitTwo
  · rcases bitOneBinary with bitOne | bitOne
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp [addressOffset, bitOne, bitTwo]
      · simp [addressOffset, bitOne, bitTwo]
      · rw [selectedZero bitOne bitTwo]
        exact limbBounds.1
      · change (wordBytes
          (Word.toBitVec64 input.memory_access.prev_value))[0] = _
        rw [wordBytes_zero _ priorBound, selectedZero bitOne bitTwo]
      · change (wordBytes
          (Word.toBitVec64 input.memory_access.prev_value))[1] = _
        rw [wordBytes_one _ priorBound, selectedZero bitOne bitTwo]
    · refine ⟨⟨2, by omega⟩, ⟨3, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp [addressOffset, bitOne, bitTwo, valOne]
      · simp [addressOffset, bitOne, bitTwo, valOne]
      · rw [selectedOne bitOne bitTwo]
        exact limbBounds.2.1
      · change (wordBytes
          (Word.toBitVec64 input.memory_access.prev_value))[2] = _
        rw [wordBytes_two _ priorBound, selectedOne bitOne bitTwo]
      · change (wordBytes
          (Word.toBitVec64 input.memory_access.prev_value))[3] = _
        rw [wordBytes_three _ priorBound, selectedOne bitOne bitTwo]
  · rcases bitOneBinary with bitOne | bitOne
    · refine ⟨⟨4, by omega⟩, ⟨5, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp [addressOffset, bitOne, bitTwo, valOne]
      · simp [addressOffset, bitOne, bitTwo, valOne]
      · rw [selectedTwo bitOne bitTwo]
        exact limbBounds.2.2.1
      · change (wordBytes
          (Word.toBitVec64 input.memory_access.prev_value))[4] = _
        rw [wordBytes_four _ priorBound, selectedTwo bitOne bitTwo]
      · change (wordBytes
          (Word.toBitVec64 input.memory_access.prev_value))[5] = _
        rw [wordBytes_five _ priorBound, selectedTwo bitOne bitTwo]
    · refine ⟨⟨6, by omega⟩, ⟨7, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp [addressOffset, bitOne, bitTwo, valOne]
      · simp [addressOffset, bitOne, bitTwo, valOne]
      · rw [selectedThree bitOne bitTwo]
        exact limbBounds.2.2.2
      · change (wordBytes
          (Word.toBitVec64 input.memory_access.prev_value))[6] = _
        rw [wordBytes_six _ priorBound, selectedThree bitOne bitTwo]
      · change (wordBytes
          (Word.toBitVec64 input.memory_access.prev_value))[7] = _
        rw [wordBytes_seven _ priorBound, selectedThree bitOne bitTwo]

omit [Fact (2 ^ 25 < p)] in
/-- LoadHalf retains the generic RAM timestamp reader after its address operation. -/
theorem LoadHalfChip.ramTimestampContract :
    CircuitRamAccessTimestampContract (p := p) (LoadHalfChip.circuit (p := p))
      LoadHalfChip.rowView
      (fun input cols => some (LoadHalfChip.ramAccessView input cols)) := by
  let input : Var LoadHalfChip.Inputs (ZMod p) := varFromOffset LoadHalfChip.Inputs 0
  let offset := size LoadHalfChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0], input.offset_bit[1],
      input.is_lh + input.is_lhu⟩
  let readerInput : Var Readers.MemoryAccess.Inputs (ZMod p) :=
    ⟨input.memory_access, input.state.clk_high,
      input.state.clk_0_16 + input.state.clk_16_24 * 65536,
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[0],
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[1],
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[2],
      input.memory_access.prev_value, input.is_lh + input.is_lhu⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, addressInput, readerInput, LoadHalfChip.circuit,
      LoadHalfChip.main, Readers.MemoryAccess.circuit, AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    constructor <;>
      simp only [input, readerInput, LoadHalfChip.circuit,
        LoadHalfChip.rowView, LoadHalfChip.ramAccessView, LoadHalfChip.isReal,
        circuit_norm]

omit [Fact (2 ^ 25 < p)] in
/-- LoadHalf's RAM address is the retained address operation's aligned output. -/
theorem LoadHalfChip.ramAddressContract :
    CircuitRamAddressContract (p := p) (LoadHalfChip.circuit (p := p))
      (fun input cols => some (LoadHalfChip.ramAccessView input cols))
      LoadHalfChip.isReal := by
  let input : Var LoadHalfChip.Inputs (ZMod p) := varFromOffset LoadHalfChip.Inputs 0
  let offset := size LoadHalfChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0], input.offset_bit[1],
      input.is_lh + input.is_lhu⟩
  refine .intro offset addressInput ?_ ?_ ?_
  · simp only [input, offset, addressInput, LoadHalfChip.circuit, LoadHalfChip.main,
      AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    simp only [input, offset, addressInput, LoadHalfChip.circuit,
      LoadHalfChip.ramAccessView, AddressOperation.alignedValue,
      AddressOperation.circuit, circuit_norm]
    simp only [FormalCircuitBase.output, circuit_norm]
  · intro env
    simp only [input, addressInput, LoadHalfChip.isReal, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
/-- LoadHalf retains the ordinary I-type register timestamp reader. -/
theorem LoadHalfChip.itypeTimestampContract :
    CircuitITypeTimestampContract (p := p) (LoadHalfChip.circuit (p := p))
      LoadHalfChip.rowView := by
  let input : Var LoadHalfChip.Inputs (ZMod p) := varFromOffset LoadHalfChip.Inputs 0
  let offset := size LoadHalfChip.Inputs
  let readerInput : Var Readers.ITypeReader.Inputs (ZMod p) :=
    ⟨input.adapter, input.is_lh + input.is_lhu, input.is_lh + input.is_lhu,
      input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536,
      input.state.pc, input.is_lh * 30 + input.is_lhu * 33,
      input.selected_half, 65535 * input.msb, 65535 * input.msb, 65535 * input.msb⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, readerInput, LoadHalfChip.circuit, LoadHalfChip.main,
      Readers.ITypeReader.circuit, circuit_norm]
  · intro env
    constructor <;>
      simp only [input, readerInput, LoadHalfChip.rowView, LoadHalfChip.isReal,
        Circuits.Types.ITypeReader.toAdapterView, circuit_norm]

theorem loadHalfChip_viewOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    (DecodedInstructionRow.toChipRow
      ⟨loadHalfChipDescriptor (p := p), physical⟩ data).view =
      circuitRowViewOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.rowView
        (Environment.fromArray physical data) := by
  chipViewOfDecoded loadHalf

theorem loadHalfChip_ramAccessOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    decodedRamAccess ⟨loadHalfChipDescriptor (p := p), physical⟩ data =
      circuitRamAccessOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.ramAccessView
        (Environment.fromArray physical data) := by
  chipRamAccessOfDecoded loadHalf

theorem loadHalfChip_viewClockBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (guarantees : ({ circuit := LoadHalfChip.circuit (p := p), Assumptions := (LoadHalfChip.circuit (p := p)).Assumptions, generation := LoadHalfChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    ViewClockBounds (circuitRowViewOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.rowView
      (Environment.fromArray physical data)) := by
  chipViewClockBoundsEnv loadHalf

theorem loadHalfChip_timestampBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := LoadHalfChip.circuit (p := p), Assumptions := (LoadHalfChip.circuit (p := p)).Assumptions, generation := LoadHalfChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (guarantees : ({ circuit := LoadHalfChip.circuit (p := p), Assumptions := (LoadHalfChip.circuit (p := p)).Assumptions, generation := LoadHalfChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    LoadMemoryTimestampBounds
      (circuitRowViewOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.rowView
        (Environment.fromArray physical data))
      (circuitRamAccessOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.ramAccessView
        (Environment.fromArray physical data)) := by
  rw [circuitRowViewOf_eq] at real ⊢
  rw [circuitRamAccessOf_eq]
  exact loadMemoryTimestampBounds_of_contracts LoadHalfChip.circuit LoadHalfChip.generation
    LoadHalfChip.rowView LoadHalfChip.ramAccessView LoadHalfChip.ramTimestampContract
    LoadHalfChip.itypeTimestampContract data physical constraints guarantees real

omit [Fact (2 ^ 25 < p)] in
theorem loadHalfChip_isRam_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := LoadHalfChip.circuit (p := p), Assumptions := (LoadHalfChip.circuit (p := p)).Assumptions, generation := LoadHalfChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    RamAccessIsRam
      (circuitRamAccessOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.ramAccessView
        (Environment.fromArray physical data)) := by
  chipIsRamEnv loadHalf LoadHalfChip.isReal

theorem loadHalfChip_viewClockBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadHalfChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  chipViewClockBounds loadHalf

theorem loadHalfChip_timestampBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadHalfChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    LoadMemoryTimestampBounds (decoded.toChipRow data).view
      (decodedRamAccess decoded data) := by
  chipTimestampBounds loadHalf

theorem loadHalfChip_isRam
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadHalfChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    RamAccessIsRam (decodedRamAccess decoded data) := by
  chipIsRam loadHalf

omit [Fact (2 ^ 25 < p)] in
/-- LoadHalf's public exposed Memory list evaluates to the normal-load six-message layout. -/
theorem loadHalfChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    ({ circuit := LoadHalfChip.circuit (p := p), Assumptions := (LoadHalfChip.circuit (p := p)).Assumptions, generation := LoadHalfChip.generation } : Component (ZMod p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (loadMemoryInteractions
        (LoadHalfChip.rowView
          (Eval.eval env (varFromOffset (F := ZMod p) LoadHalfChip.Inputs 0))
          (Eval.eval env ((LoadHalfChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) LoadHalfChip.Inputs 0) (size LoadHalfChip.Inputs))))
        (LoadHalfChip.ramAccessView
          (Eval.eval env (varFromOffset (F := ZMod p) LoadHalfChip.Inputs 0))
          (Eval.eval env ((LoadHalfChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) LoadHalfChip.Inputs 0)
            (size LoadHalfChip.Inputs))))).map TypedInteraction.raw := by
  chipMemoryValues p loadHalf loadMemoryInteractions
  simp only [ramPriorMessage, ramPushMessage, rtypePriorMessage, rtypeReadBackMessage,
    rtypeWriteMessage, LoadHalfChip.rowView, LoadHalfChip.ramAccessView,
    LoadHalfChip.isReal, AddressOperation.alignedValue,
    Circuits.Types.ITypeReader.toAdapterView, LoadHalfChip.circuit, circuit_norm]
  simp only [FormalCircuitBase.output, circuit_norm]

/-- Lift LoadHalf's evaluated six-message list to the folded decoded-row boundary. -/
theorem loadHalfChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadHalfChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      loadMemoryInteractions (decoded.toChipRow data).view
        (decodedRamAccess decoded data) := by
  chipTypedMemoryInteractions p loadHalf loadMemoryInteractions

/-- LoadHalf instantiates the authenticated normal-load interaction shape. -/
noncomputable def loadHalfChip_loadMemoryInteractionShape :
    LoadMemoryInteractionShape (loadHalfChipDescriptor (p := p)) where
  access := decodedRamAccess
  access_eq := by
    chipShapeAccessEq
  interactions := loadHalfChip_typedMemoryInteractions_eq


end

variable [Fact (2 ^ 25 < p)]

private theorem loadHalfChip_loadMemoryGroundingData_of_eq
    (chip : SupportedChip p) (shape : LoadMemoryInteractionShape chip)
    (chipEq : chip = loadHalfChipDescriptor (p := p))
    (shapeEq : HEq shape (loadHalfChip_loadMemoryInteractionShape (p := p))) :
    LoadMemoryChipGroundingData chip shape := by
  subst chip
  cases shapeEq
  constructor
  · exact rfl
  · exact loadHalfChip_viewClockBounds
  · exact loadHalfChip_timestampBounds
  · exact loadHalfChip_isRam
  · chip_field_rfl loadHalfChipDescriptor (p := p)
  · chip_field_rfl loadHalfChipDescriptor (p := p)
  · chip_field_rfl loadHalfChipDescriptor (p := p)
  · chip_field_rfl loadHalfChipDescriptor (p := p)
  · intro proverData decoded hchip staticInputs real program decode memory
    have pulled := loadPulledWords_isU64_of_shape
      loadHalfChip_loadMemoryInteractionShape decoded proverData hchip real memory
    chip_subst loadHalfChipDescriptor (p := p)
    chip_base_immediate loadHalfChip_viewOf_decoded, LoadHalfChip.circuit,
      LoadHalfChip.rowView
    have ram : Word.isU64
        (circuitRamAccessOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.ramAccessView env).priorValue := by
      simpa only [loadHalfChip_loadMemoryInteractionShape,
        loadHalfChip_ramAccessOf_decoded, env] using pulled.1
    have assumptions :=
      loadHalfAssumptions_env env proverData base immediate' ram
    change LoadHalfChip.Assumptions
      (({ circuit := LoadHalfChip.circuit (p := p), Assumptions := (LoadHalfChip.circuit (p := p)).Assumptions, generation := LoadHalfChip.generation } : Component (ZMod p)).rowInput env)
      proverData
    rw [← circuitRowInputOf_eq_component]
    exact assumptions
  · exact loadHalfChipDescriptor_rdGuard
  · intro proverData decoded hchip rowConstraints real
    chip_subst loadHalfChipDescriptor (p := p)
    rw [loadHalfChip_viewOf_decoded, loadHalfView_opA0]
    let input : Var LoadHalfChip.Inputs (ZMod p) := varFromOffset LoadHalfChip.Inputs 0
    let offset := size LoadHalfChip.Inputs
    have mainConstraints :
        Operations.ConstraintsHold (Environment.fromArray physical proverData)
          ((LoadHalfChip.main input).operations offset) :=
      (Component.constraintsHold_iff _).mp rowConstraints
    exact LoadHalfChip.eval_inputOpA0_eq_zero_of_mainConstraints
      input offset (Environment.fromArray physical proverData) mainConstraints
  · intro proverData decoded hchip staticInputs real guard program decode
      openInputs state operands sourceA pulls
    have rowConstraints := staticInputs.constraints
    have programSpec := staticInputs.programRowSpec real
    have chipSpec := staticInputs.chipSpec openInputs
    have isRam := loadHalfChip_isRam decoded proverData hchip rowConstraints real
    chip_subst loadHalfChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input := circuitRowInputOf (p := p) LoadHalfChip.circuit LoadHalfChip.generation env
    let cols := circuitRowOutputOf (p := p) LoadHalfChip.circuit LoadHalfChip.generation env
    let access :=
      circuitRamAccessOf LoadHalfChip.circuit LoadHalfChip.generation LoadHalfChip.ramAccessView env
    have decodedSpec :
        ((loadHalfChipDescriptor (p := p)).decodeRow proverData physical).chipSpec
          proverData := chipSpec
    have spec : LoadHalfChip.Spec input cols proverData := by
      simpa only [input, cols, env] using
        loadHalfSpec_of_decoded proverData physical decodedSpec
    have realInput : LoadHalfChip.isReal input = 1 := by
      unfold ChipRow.is_real at real
      rw [loadHalfChip_viewOf_decoded, circuitRowViewOf_eq_typed] at real
      simpa only [input, cols, LoadHalfChip.rowView] using real
    have concreteAssumptions : LoadHalfChip.Assumptions input proverData :=
      (loadHalfChipDescriptor_assumptions_iff env).mp openInputs.assumptions
    obtain ⟨baseBound, immediateBound, priorBound⟩ := concreteAssumptions
    have guardInput : input.adapter.op_a ≠ 0 := by
      unfold RdGuardFact at guard
      rw [loadHalfChipDescriptor_rdGuard] at guard
      change
        ((DecodedInstructionRow.mk loadHalfChipDescriptor physical).toChipRow
          proverData).view.adapter.op_a ≠ 0 at guard
      rw [loadHalfChip_viewOf_decoded, circuitRowViewOf_eq_typed] at guard
      simpa only [input, cols, LoadHalfChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView] using guard
    have pcBound : input.state.pc[0].val < 2 ^ 16 := by
      have bound := programSpec.2.1
      change
        ((DecodedInstructionRow.mk loadHalfChipDescriptor physical).toChipRow
          proverData).view.state.pc[0].val < 2 ^ 16 at bound
      rw [loadHalfChip_viewOf_decoded, circuitRowViewOf_eq_typed] at bound
      simpa only [input, cols, LoadHalfChip.rowView] using bound
    have oneHot := loadHalf_oneHot input cols proverData spec realInput
    let addressInput : AddressOperation.Inputs (ZMod p) :=
      ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0],
        input.offset_bit[1], LoadHalfChip.isReal input⟩
    have addressFacts := AddressOperation.effectiveAddress_facts
      baseBound immediateBound
        (AddressOperation.validAddress_of_spec (spec.1.2.2.2 realInput))
    have alignment : (AddressOperation.effectiveAddress addressInput).toNat % 2 = 0 := by
      rw [← Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 8)]
      rw [← addressFacts.2.2]
      simp only [ZMod.val_zero, zero_add]
      omega
    have highBound :
        (AddressOperation.effectiveAddress addressInput).toNat + 2 ≤ 2 ^ 48 := by
      have high :
          (AddressOperation.effectiveAddress addressInput).toNat < 2 ^ 48 := by
        simpa only [addressInput] using addressFacts.1
      have divides : 2 ∣ (AddressOperation.effectiveAddress addressInput).toNat :=
        Nat.dvd_of_mod_eq_zero alignment
      obtain ⟨k, hk⟩ := divides
      omega
    obtain ⟨i₀, i₁, i₀Eq, i₁Eq, selectedBound, byte₀Eq, byte₁Eq⟩ :=
      loadHalf_selectedBytes input cols proverData spec priorBound
    have stateByte₀Raw := ramPriorByte_of_loadShape
      loadHalfChip_loadMemoryInteractionShape
      (DecodedInstructionRow.mk loadHalfChipDescriptor physical) proverData
      rfl real isRam pulls i₀
    have stateByte₁Raw := ramPriorByte_of_loadShape
      loadHalfChip_loadMemoryInteractionShape
      (DecodedInstructionRow.mk loadHalfChipDescriptor physical) proverData
      rfl real isRam pulls i₁
    have stateByte₀ :
        state.mem.get? ((ramCellOfAccess access).baseAddr.toNat + i₀.val) =
          some (wordBytes (Word.toBitVec64 access.priorValue))[i₀] := by
      simpa only [loadHalfChip_loadMemoryInteractionShape,
        loadHalfChip_ramAccessOf_decoded, access, env] using stateByte₀Raw
    have stateByte₁ :
        state.mem.get? ((ramCellOfAccess access).baseAddr.toNat + i₁.val) =
          some (wordBytes (Word.toBitVec64 access.priorValue))[i₁] := by
      simpa only [loadHalfChip_loadMemoryInteractionShape,
        loadHalfChip_ramAccessOf_decoded, access, env] using stateByte₁Raw
    have accessAddress :
        access.address =
          AddressOperation.alignedValue addressInput cols.address_operation := by
      dsimp only [access]
      rw [circuitRamAccessOf_eq_typed]
      simp only [LoadHalfChip.ramAccessView, addressInput, input, cols]
    have effectiveAddress :=
      effectiveAddress_eq_ramCellBase_add_offset addressInput cols.address_operation
        access accessAddress (spec.1.2.2.2 realInput) baseBound immediateBound
    have priorValueEq :
        access.priorValue = input.memory_access.prev_value := by
      dsimp only [access]
      rw [circuitRamAccessOf_eq_typed]
      rfl
    have memoryByte₀Get :
        state.mem.get? (AddressOperation.effectiveAddress addressInput).toNat =
          some (BitVec.ofNat 8 input.selected_half.val) := by
      calc
        state.mem.get? (AddressOperation.effectiveAddress addressInput).toNat =
            state.mem.get? ((ramCellOfAccess access).baseAddr.toNat + i₀.val) := by
              rw [effectiveAddress, i₀Eq]
        _ = some (wordBytes (Word.toBitVec64 access.priorValue))[i₀] := stateByte₀
        _ = some (BitVec.ofNat 8 input.selected_half.val) := by
          rw [priorValueEq, byte₀Eq]
    have memoryByte₁Get :
        state.mem.get? ((AddressOperation.effectiveAddress addressInput).toNat + 1) =
          some (BitVec.ofNat 8 (input.selected_half.val >>> 8)) := by
      calc
        state.mem.get? ((AddressOperation.effectiveAddress addressInput).toNat + 1) =
            state.mem.get? ((ramCellOfAccess access).baseAddr.toNat + i₁.val) := by
              apply congrArg state.mem.get?
              rw [effectiveAddress, i₁Eq]
              simp only [addressInput]
              omega
        _ = some (wordBytes (Word.toBitVec64 access.priorValue))[i₁] := stateByte₁
        _ = some (BitVec.ofNat 8 (input.selected_half.val >>> 8)) := by
          rw [priorValueEq, byte₁Eq]
    have memoryByte₀ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat]? =
          some (BitVec.ofNat 8 input.selected_half.val) := memoryByte₀Get
    have memoryByte₁ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat + 1]? =
          some (BitVec.ofNat 8 (input.selected_half.val >>> 8)) := memoryByte₁Get
    have ready : LoadHalfChip.AdvanceReady input cols program state := by
      refine ⟨guardInput, pcBound, oneHot, selectedBound, alignment, highBound,
        addressFacts.2.1, ?_, ?_⟩
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadHalfChip.Inputs.op_b_val, LoadHalfChip.Inputs.op_c_imm] using memoryByte₀
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadHalfChip.Inputs.op_b_val, LoadHalfChip.Inputs.op_c_imm] using memoryByte₁
    exact loadHalfAdvanceReady_of_decoded proverData physical program state
      (by simpa only [input, cols, env] using ready)

/-- LoadHalf's residue for the shared register-writing load constructor. -/
theorem loadHalfChip_loadMemoryGroundingData :
    LoadMemoryChipGroundingData (loadHalfChipDescriptor (p := p))
      loadHalfChip_loadMemoryInteractionShape :=
  loadHalfChip_loadMemoryGroundingData_of_eq
    loadHalfChipDescriptor loadHalfChip_loadMemoryInteractionShape rfl (HEq.rfl)

/-- **The LoadHalf bundle instance**, assembled by the shared load constructor. -/
theorem loadHalfChip_groundingContracts :
    ChipGroundingContracts (loadHalfChipDescriptor (p := p)) :=
  loadHalfChip_loadMemoryGroundingData.toContracts


end SP1Clean.Soundness
