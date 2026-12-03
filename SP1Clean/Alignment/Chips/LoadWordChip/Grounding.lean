import SP1Clean.Machine.Grounding.Contracts
import SP1Clean.Alignment.Chips.LoadWordChip.Contracts

/-! # LoadWord instruction grounding -/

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

/-- The LoadWord descriptor in the supported Core registry. -/
def loadWordChipDescriptor : SupportedChip p :=
  ⟨.loadWord, LoadWordChip.kind, LoadWordChip.circuit, LoadWordChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
theorem loadWordChipDescriptor_table :
    (loadWordChipDescriptor (p := p)).table =
      ({ circuit := LoadWordChip.circuit (p := p), Assumptions := (LoadWordChip.circuit (p := p)).Assumptions, generation := LoadWordChip.generation } : Component (ZMod p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadWordChipDescriptor_rdGuard :
    (loadWordChipDescriptor (p := p)).rdGuard = .nonX0 := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadWordChipDescriptor_view (input : LoadWordChip.Inputs (ZMod p))
    (output : LoadWordChip.Columns (ZMod p)) :
    (loadWordChipDescriptor (p := p)).kind.view input output =
      LoadWordChip.rowView input output := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadWordChipDescriptor_ramAccess (input : LoadWordChip.Inputs (ZMod p))
    (output : LoadWordChip.Columns (ZMod p)) :
    (loadWordChipDescriptor (p := p)).kind.ramAccess input output =
      some (LoadWordChip.ramAccessView input output) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadWordChipDescriptor_assumptions_iff
    (env : Environment (ZMod p)) :
    (loadWordChipDescriptor (p := p)).table.CircuitAssumptions env ↔
      LoadWordChip.Assumptions
        (circuitRowInputOf LoadWordChip.circuit LoadWordChip.generation env) env.data := by
  chipAssumptionsIff loadWord

omit [Fact (2 ^ 25 < p)] in
/-- Assemble LoadWord's assumptions from the grounded base, immediate, and prior RAM word. -/
theorem loadWordAssumptions_env
    (env : Environment (ZMod p)) (data : ProverData (ZMod p))
    (base : Word.isU64
      ((circuitRowViewOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.rowView env).adapter.op_b_memory.prev_value))
    (immediate : Word.isU64
      (circuitRowViewOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.rowView env).adapter.op_c)
    (ram : Word.isU64
      (circuitRamAccessOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.ramAccessView env).priorValue) :
    LoadWordChip.Assumptions
      (circuitRowInputOf LoadWordChip.circuit LoadWordChip.generation env) data := by
  chipLoadAssumptionsEnv loadWord

/-- Specialize the folded semantic-row transport to LoadWord. -/
theorem loadWordSpec_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (h : ((loadWordChipDescriptor (p := p)).decodeRow data physical).chipSpec data) :
    LoadWordChip.Spec
      (circuitRowInputOf LoadWordChip.circuit LoadWordChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf LoadWordChip.circuit LoadWordChip.generation
        (Environment.fromArray physical data))
      data := by
  unfold loadWordChipDescriptor at h
  exact chipSpec_of_literalDescriptor LoadWordChip.kind LoadWordChip.circuit LoadWordChip.generation
    rfl .loadWord data physical h

/-- Specialize the folded readiness transport to LoadWord. -/
theorem loadWordAdvanceReady_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (program : GuestProgram) (state : SailState)
    (h : LoadWordChip.AdvanceReady
      (circuitRowInputOf LoadWordChip.circuit LoadWordChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf LoadWordChip.circuit LoadWordChip.generation
        (Environment.fromArray physical data))
      program state) :
    ((loadWordChipDescriptor (p := p)).decodeRow data physical).kind.advanceReady
      ((loadWordChipDescriptor (p := p)).decodeRow data physical).inputs
      ((loadWordChipDescriptor (p := p)).decodeRow data physical).cols
      program state := by
  unfold loadWordChipDescriptor
  apply advanceReady_of_literalDescriptor LoadWordChip.kind LoadWordChip.circuit LoadWordChip.generation
    rfl .loadWord data physical program state
  exact h

omit [Fact (2 ^ 25 < p)] in
/-- LoadWord's folded view exposes its physical non-x0 route flag without evaluating the output. -/
theorem loadWordView_opA0 (env : Environment (ZMod p)) :
    (circuitRowViewOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.rowView env).adapter.op_a_0 =
      Expression.eval env
        (varFromOffset (F := ZMod p) LoadWordChip.Inputs 0).adapter.op_a_0 := by
  rw [circuitRowViewOf_eq_typed]
  simp only [LoadWordChip.rowView]
  rw [circuitRowInputOf_eq_eval]
  change (Eval.eval env (varFromOffset (F := ZMod p) LoadWordChip.Inputs 0)).adapter.op_a_0 = _
  rw [ProvableStruct.eval_var_eq_eval]
  exact Readers.ITypeReader.eval_opA0 env _

omit [Fact (2 ^ 25 < p)] in
/-- A real LoadWord row selects exactly one of LW and LWU. -/
theorem loadWord_oneHot
    (input : LoadWordChip.Inputs (ZMod p))
    (cols : LoadWordChip.Columns (ZMod p))
    (data : ProverData (ZMod p))
    (spec : LoadWordChip.Spec input cols data)
    (real : LoadWordChip.isReal input = 1) :
    (input.is_lw = 1 ∧ input.is_lwu = 0) ∨
      (input.is_lwu = 1 ∧ input.is_lw = 0) := by
  obtain ⟨_, _, _, _, _, _, _, lwBinary, lwuBinary, _⟩ := spec
  rcases lwBinary with lwZero | lwOne
  · rcases lwuBinary with lwuZero | lwuOne
    · rw [LoadWordChip.isReal, lwZero, lwuZero] at real
      simp at real
    · exact Or.inr ⟨lwuOne, lwZero⟩
  · rcases lwuBinary with lwuZero | lwuOne
    · exact Or.inl ⟨lwOne, lwuZero⟩
    · rw [LoadWordChip.isReal, lwOne, lwuOne] at real
      have oneZero : (1 : ZMod p) = 0 := by linear_combination real
      exact (one_ne_zero oneZero).elim

omit [Fact (2 ^ 25 < p)] in
/-- LoadWord's selector equations identify the four architectural bytes at its aligned effective
address. -/
theorem loadWord_selectedBytes
    (input : LoadWordChip.Inputs (ZMod p))
    (cols : LoadWordChip.Columns (ZMod p))
    (data : ProverData (ZMod p))
    (spec : LoadWordChip.Spec input cols data)
    (priorBound : Word.isU64 input.memory_access.prev_value) :
    ∃ i₀ i₁ i₂ i₃ : Fin 8,
      i₀.val = addressOffset
        ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit,
          LoadWordChip.isReal input⟩ ∧
      i₁.val = addressOffset
        ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit,
          LoadWordChip.isReal input⟩ + 1 ∧
      i₂.val = addressOffset
        ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit,
          LoadWordChip.isReal input⟩ + 2 ∧
      i₃.val = addressOffset
        ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit,
          LoadWordChip.isReal input⟩ + 3 ∧
      input.selected_word[0].val < 65536 ∧ input.selected_word[1].val < 65536 ∧
      (wordBytes (Word.toBitVec64 input.memory_access.prev_value))[i₀] =
        BitVec.ofNat 8 input.selected_word[0].val ∧
      (wordBytes (Word.toBitVec64 input.memory_access.prev_value))[i₁] =
        BitVec.ofNat 8 (input.selected_word[0].val >>> 8) ∧
      (wordBytes (Word.toBitVec64 input.memory_access.prev_value))[i₂] =
        BitVec.ofNat 8 input.selected_word[1].val ∧
      (wordBytes (Word.toBitVec64 input.memory_access.prev_value))[i₃] =
        BitVec.ofNat 8 (input.selected_word[1].val >>> 8) := by
  obtain ⟨address, _memory, _msb, _reader, limbSelect, _route, _unsigned,
    _lwBinary, _lwuBinary, _realBinary⟩ := spec
  have bitBinary := address.2.2.1
  change (input.offset_bit = 0 ∨ input.offset_bit = 1) at bitBinary
  have selectedLow
      (bit : input.offset_bit = 0) :
      input.selected_word[0] = input.memory_access.prev_value[0] ∧
        input.selected_word[1] = input.memory_access.prev_value[1] := by
    constructor
    · symm
      apply sub_eq_zero.mp
      simpa [bit] using limbSelect.1
    · symm
      apply sub_eq_zero.mp
      simpa [bit] using limbSelect.2.1
  have selectedHigh
      (bit : input.offset_bit = 1) :
      input.selected_word[0] = input.memory_access.prev_value[2] ∧
        input.selected_word[1] = input.memory_access.prev_value[3] := by
    constructor
    · apply sub_eq_zero.mp
      simpa [bit] using limbSelect.2.2.1
    · apply sub_eq_zero.mp
      simpa [bit] using limbSelect.2.2.2
  have limbBounds := Word.lt_cases_of_isU64 priorBound
  have valOne : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt]
    have := Fact.out (p := 2 ^ 17 < p)
    omega
  rcases bitBinary with bit | bit
  · obtain ⟨selected₀, selected₁⟩ := selectedLow bit
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [addressOffset, bit]
    · simp [addressOffset, bit]
    · simp [addressOffset, bit]
    · simp [addressOffset, bit]
    · rw [selected₀]
      exact limbBounds.1
    · rw [selected₁]
      exact limbBounds.2.1
    · change (wordBytes
        (Word.toBitVec64 input.memory_access.prev_value))[0] = _
      rw [wordBytes_zero _ priorBound, selected₀]
    · change (wordBytes
        (Word.toBitVec64 input.memory_access.prev_value))[1] = _
      rw [wordBytes_one _ priorBound, selected₀]
    · change (wordBytes
        (Word.toBitVec64 input.memory_access.prev_value))[2] = _
      rw [wordBytes_two _ priorBound, selected₁]
    · change (wordBytes
        (Word.toBitVec64 input.memory_access.prev_value))[3] = _
      rw [wordBytes_three _ priorBound, selected₁]
  · obtain ⟨selected₂, selected₃⟩ := selectedHigh bit
    refine ⟨⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [addressOffset, bit, valOne]
    · simp [addressOffset, bit, valOne]
    · simp [addressOffset, bit, valOne]
    · simp [addressOffset, bit, valOne]
    · rw [selected₂]
      exact limbBounds.2.2.1
    · rw [selected₃]
      exact limbBounds.2.2.2
    · change (wordBytes
        (Word.toBitVec64 input.memory_access.prev_value))[4] = _
      rw [wordBytes_four _ priorBound, selected₂]
    · change (wordBytes
        (Word.toBitVec64 input.memory_access.prev_value))[5] = _
      rw [wordBytes_five _ priorBound, selected₂]
    · change (wordBytes
        (Word.toBitVec64 input.memory_access.prev_value))[6] = _
      rw [wordBytes_six _ priorBound, selected₃]
    · change (wordBytes
        (Word.toBitVec64 input.memory_access.prev_value))[7] = _
      rw [wordBytes_seven _ priorBound, selected₃]

omit [Fact (2 ^ 25 < p)] in
theorem LoadWordChip.ramTimestampContract :
    CircuitRamAccessTimestampContract (p := p) (LoadWordChip.circuit (p := p))
      LoadWordChip.rowView
      (fun input cols => some (LoadWordChip.ramAccessView input cols)) := by
  let input : Var LoadWordChip.Inputs (ZMod p) := varFromOffset LoadWordChip.Inputs 0
  let offset := size LoadWordChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, input.is_lw + input.is_lwu⟩
  let readerInput : Var Readers.MemoryAccess.Inputs (ZMod p) :=
    ⟨input.memory_access, input.state.clk_high,
      input.state.clk_0_16 + input.state.clk_16_24 * 65536,
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[0],
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[1],
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[2],
      input.memory_access.prev_value, input.is_lw + input.is_lwu⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, addressInput, readerInput, LoadWordChip.circuit,
      LoadWordChip.main, Readers.MemoryAccess.circuit, AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    constructor <;>
      simp only [input, readerInput, LoadWordChip.circuit, LoadWordChip.rowView,
        LoadWordChip.ramAccessView, LoadWordChip.isReal, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem LoadWordChip.ramAddressContract :
    CircuitRamAddressContract (p := p) (LoadWordChip.circuit (p := p))
      (fun input cols => some (LoadWordChip.ramAccessView input cols))
      LoadWordChip.isReal := by
  let input : Var LoadWordChip.Inputs (ZMod p) := varFromOffset LoadWordChip.Inputs 0
  let offset := size LoadWordChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, input.is_lw + input.is_lwu⟩
  refine .intro offset addressInput ?_ ?_ ?_
  · simp only [input, offset, addressInput, LoadWordChip.circuit, LoadWordChip.main,
      AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    simp only [input, offset, addressInput, LoadWordChip.circuit,
      LoadWordChip.ramAccessView, AddressOperation.alignedValue,
      AddressOperation.circuit, circuit_norm]
    simp only [FormalCircuitBase.output, circuit_norm]
  · intro env
    simp only [input, addressInput, LoadWordChip.isReal, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem LoadWordChip.itypeTimestampContract :
    CircuitITypeTimestampContract (p := p) (LoadWordChip.circuit (p := p))
      LoadWordChip.rowView := by
  let input : Var LoadWordChip.Inputs (ZMod p) := varFromOffset LoadWordChip.Inputs 0
  let offset := size LoadWordChip.Inputs
  let readerInput : Var Readers.ITypeReader.Inputs (ZMod p) :=
    ⟨input.adapter, input.is_lw + input.is_lwu, input.is_lw + input.is_lwu,
      input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536,
      input.state.pc, input.is_lw * 31 + input.is_lwu * 34,
      input.selected_word[0], input.selected_word[1],
      65535 * input.msb, 65535 * input.msb⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, readerInput, LoadWordChip.circuit, LoadWordChip.main,
      Readers.ITypeReader.circuit, circuit_norm]
  · intro env
    constructor <;>
      simp only [input, readerInput, LoadWordChip.rowView, LoadWordChip.isReal,
        Circuits.Types.ITypeReader.toAdapterView, circuit_norm]

theorem loadWordChip_viewOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    (DecodedInstructionRow.toChipRow
      ⟨loadWordChipDescriptor (p := p), physical⟩ data).view =
      circuitRowViewOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.rowView
        (Environment.fromArray physical data) := by
  chipViewOfDecoded loadWord

theorem loadWordChip_ramAccessOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    decodedRamAccess ⟨loadWordChipDescriptor (p := p), physical⟩ data =
      circuitRamAccessOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.ramAccessView
        (Environment.fromArray physical data) := by
  chipRamAccessOfDecoded loadWord

theorem loadWordChip_viewClockBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (guarantees : ({ circuit := LoadWordChip.circuit (p := p), Assumptions := (LoadWordChip.circuit (p := p)).Assumptions, generation := LoadWordChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    ViewClockBounds (circuitRowViewOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.rowView
      (Environment.fromArray physical data)) := by
  chipViewClockBoundsEnv loadWord

theorem loadWordChip_timestampBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := LoadWordChip.circuit (p := p), Assumptions := (LoadWordChip.circuit (p := p)).Assumptions, generation := LoadWordChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (guarantees : ({ circuit := LoadWordChip.circuit (p := p), Assumptions := (LoadWordChip.circuit (p := p)).Assumptions, generation := LoadWordChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    LoadMemoryTimestampBounds
      (circuitRowViewOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.rowView
        (Environment.fromArray physical data))
      (circuitRamAccessOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.ramAccessView
        (Environment.fromArray physical data)) := by
  rw [circuitRowViewOf_eq] at real ⊢
  rw [circuitRamAccessOf_eq]
  exact loadMemoryTimestampBounds_of_contracts LoadWordChip.circuit LoadWordChip.generation
    LoadWordChip.rowView LoadWordChip.ramAccessView LoadWordChip.ramTimestampContract
    LoadWordChip.itypeTimestampContract data physical constraints guarantees real

omit [Fact (2 ^ 25 < p)] in
theorem loadWordChip_isRam_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := LoadWordChip.circuit (p := p), Assumptions := (LoadWordChip.circuit (p := p)).Assumptions, generation := LoadWordChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    RamAccessIsRam
      (circuitRamAccessOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.ramAccessView
        (Environment.fromArray physical data)) := by
  chipIsRamEnv loadWord LoadWordChip.isReal

theorem loadWordChip_viewClockBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadWordChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  chipViewClockBounds loadWord

theorem loadWordChip_timestampBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadWordChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    LoadMemoryTimestampBounds (decoded.toChipRow data).view
      (decodedRamAccess decoded data) := by
  chipTimestampBounds loadWord

theorem loadWordChip_isRam
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadWordChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    RamAccessIsRam (decodedRamAccess decoded data) := by
  chipIsRam loadWord

omit [Fact (2 ^ 25 < p)] in
/-- LoadWord's public exposed Memory list evaluates to the normal-load six-message layout. -/
theorem loadWordChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    ({ circuit := LoadWordChip.circuit (p := p), Assumptions := (LoadWordChip.circuit (p := p)).Assumptions, generation := LoadWordChip.generation } : Component (ZMod p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (loadMemoryInteractions
        (LoadWordChip.rowView
          (Eval.eval env (varFromOffset (F := ZMod p) LoadWordChip.Inputs 0))
          (Eval.eval env ((LoadWordChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) LoadWordChip.Inputs 0) (size LoadWordChip.Inputs))))
        (LoadWordChip.ramAccessView
          (Eval.eval env (varFromOffset (F := ZMod p) LoadWordChip.Inputs 0))
          (Eval.eval env ((LoadWordChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) LoadWordChip.Inputs 0)
            (size LoadWordChip.Inputs))))).map TypedInteraction.raw := by
  chipMemoryValues p loadWord loadMemoryInteractions
  simp only [ramPriorMessage, ramPushMessage, rtypePriorMessage, rtypeReadBackMessage,
    rtypeWriteMessage, LoadWordChip.rowView, LoadWordChip.ramAccessView,
    LoadWordChip.isReal, AddressOperation.alignedValue,
    Circuits.Types.ITypeReader.toAdapterView, LoadWordChip.circuit, circuit_norm]
  simp only [FormalCircuitBase.output, circuit_norm]

/-- Lift LoadWord's evaluated six-message list to the folded decoded-row boundary. -/
theorem loadWordChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadWordChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      loadMemoryInteractions (decoded.toChipRow data).view
        (decodedRamAccess decoded data) := by
  chipTypedMemoryInteractions p loadWord loadMemoryInteractions

/-- LoadWord instantiates the authenticated normal-load interaction shape. -/
noncomputable def loadWordChip_loadMemoryInteractionShape :
    LoadMemoryInteractionShape (loadWordChipDescriptor (p := p)) where
  access := decodedRamAccess
  access_eq := by
    chipShapeAccessEq
  interactions := loadWordChip_typedMemoryInteractions_eq


end

variable [Fact (2 ^ 25 < p)]

private theorem loadWordChip_loadMemoryGroundingData_of_eq
    (chip : SupportedChip p) (shape : LoadMemoryInteractionShape chip)
    (chipEq : chip = loadWordChipDescriptor (p := p))
    (shapeEq : HEq shape (loadWordChip_loadMemoryInteractionShape (p := p))) :
    LoadMemoryChipGroundingData chip shape := by
  subst chip
  cases shapeEq
  constructor
  · exact rfl
  · exact loadWordChip_viewClockBounds
  · exact loadWordChip_timestampBounds
  · exact loadWordChip_isRam
  · chip_field_rfl loadWordChipDescriptor (p := p)
  · chip_field_rfl loadWordChipDescriptor (p := p)
  · chip_field_rfl loadWordChipDescriptor (p := p)
  · chip_field_rfl loadWordChipDescriptor (p := p)
  · intro proverData decoded hchip staticInputs real program decode memory
    have pulled := loadPulledWords_isU64_of_shape
      loadWordChip_loadMemoryInteractionShape decoded proverData hchip real memory
    chip_subst loadWordChipDescriptor (p := p)
    chip_base_immediate loadWordChip_viewOf_decoded, LoadWordChip.circuit,
      LoadWordChip.rowView
    have ram : Word.isU64
        (circuitRamAccessOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.ramAccessView env).priorValue := by
      simpa only [loadWordChip_loadMemoryInteractionShape,
        loadWordChip_ramAccessOf_decoded, env] using pulled.1
    have assumptions :=
      loadWordAssumptions_env env proverData base immediate' ram
    change LoadWordChip.Assumptions
      (({ circuit := LoadWordChip.circuit (p := p), Assumptions := (LoadWordChip.circuit (p := p)).Assumptions, generation := LoadWordChip.generation } : Component (ZMod p)).rowInput env)
      proverData
    rw [← circuitRowInputOf_eq_component]
    exact assumptions
  · exact loadWordChipDescriptor_rdGuard
  · intro proverData decoded hchip rowConstraints real
    chip_subst loadWordChipDescriptor (p := p)
    rw [loadWordChip_viewOf_decoded, loadWordView_opA0]
    let input : Var LoadWordChip.Inputs (ZMod p) := varFromOffset LoadWordChip.Inputs 0
    let offset := size LoadWordChip.Inputs
    have mainConstraints :
        Operations.ConstraintsHold (Environment.fromArray physical proverData)
          ((LoadWordChip.main input).operations offset) :=
      (Component.constraintsHold_iff _).mp rowConstraints
    exact LoadWordChip.eval_inputOpA0_eq_zero_of_mainConstraints
      input offset (Environment.fromArray physical proverData) mainConstraints
  · intro proverData decoded hchip staticInputs real guard program decode
      openInputs state operands sourceA pulls
    have rowConstraints := staticInputs.constraints
    have programSpec := staticInputs.programRowSpec real
    have chipSpec := staticInputs.chipSpec openInputs
    have isRam := loadWordChip_isRam decoded proverData hchip rowConstraints real
    chip_subst loadWordChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input := circuitRowInputOf (p := p) LoadWordChip.circuit LoadWordChip.generation env
    let cols := circuitRowOutputOf (p := p) LoadWordChip.circuit LoadWordChip.generation env
    let access :=
      circuitRamAccessOf LoadWordChip.circuit LoadWordChip.generation LoadWordChip.ramAccessView env
    have decodedSpec :
        ((loadWordChipDescriptor (p := p)).decodeRow proverData physical).chipSpec
          proverData := chipSpec
    have spec : LoadWordChip.Spec input cols proverData := by
      simpa only [input, cols, env] using
        loadWordSpec_of_decoded proverData physical decodedSpec
    have realInput : LoadWordChip.isReal input = 1 := by
      unfold ChipRow.is_real at real
      rw [loadWordChip_viewOf_decoded, circuitRowViewOf_eq_typed] at real
      simpa only [input, cols, LoadWordChip.rowView] using real
    have concreteAssumptions : LoadWordChip.Assumptions input proverData :=
      (loadWordChipDescriptor_assumptions_iff env).mp openInputs.assumptions
    obtain ⟨baseBound, immediateBound, priorBound⟩ := concreteAssumptions
    have guardInput : input.adapter.op_a ≠ 0 := by
      unfold RdGuardFact at guard
      rw [loadWordChipDescriptor_rdGuard] at guard
      change
        ((DecodedInstructionRow.mk loadWordChipDescriptor physical).toChipRow
          proverData).view.adapter.op_a ≠ 0 at guard
      rw [loadWordChip_viewOf_decoded, circuitRowViewOf_eq_typed] at guard
      simpa only [input, cols, LoadWordChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView] using guard
    have pcBound : input.state.pc[0].val < 2 ^ 16 := by
      have bound := programSpec.2.1
      change
        ((DecodedInstructionRow.mk loadWordChipDescriptor physical).toChipRow
          proverData).view.state.pc[0].val < 2 ^ 16 at bound
      rw [loadWordChip_viewOf_decoded, circuitRowViewOf_eq_typed] at bound
      simpa only [input, cols, LoadWordChip.rowView] using bound
    have oneHot := loadWord_oneHot input cols proverData spec realInput
    let addressInput : AddressOperation.Inputs (ZMod p) :=
      ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit,
        LoadWordChip.isReal input⟩
    have addressFacts := AddressOperation.effectiveAddress_facts
      baseBound immediateBound
        (AddressOperation.validAddress_of_spec (spec.1.2.2.2 realInput))
    have alignment : (AddressOperation.effectiveAddress addressInput).toNat % 4 = 0 := by
      rw [← Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 8)]
      rw [← addressFacts.2.2]
      simp only [ZMod.val_zero, zero_add]
      omega
    have highBound :
        (AddressOperation.effectiveAddress addressInput).toNat + 4 ≤ 2 ^ 48 := by
      have high :
          (AddressOperation.effectiveAddress addressInput).toNat < 2 ^ 48 := by
        simpa only [addressInput] using addressFacts.1
      have divides : 4 ∣ (AddressOperation.effectiveAddress addressInput).toNat :=
        Nat.dvd_of_mod_eq_zero alignment
      obtain ⟨k, hk⟩ := divides
      omega
    obtain ⟨i₀, i₁, i₂, i₃, i₀Eq, i₁Eq, i₂Eq, i₃Eq,
      selected₀Bound, selected₁Bound, byte₀Eq, byte₁Eq, byte₂Eq, byte₃Eq⟩ :=
      loadWord_selectedBytes input cols proverData spec priorBound
    have stateBytes (i : Fin 8) :
        state.mem.get? ((ramCellOfAccess access).baseAddr.toNat + i.val) =
          some (wordBytes (Word.toBitVec64 access.priorValue))[i] := by
      have raw := ramPriorByte_of_loadShape loadWordChip_loadMemoryInteractionShape
        (DecodedInstructionRow.mk loadWordChipDescriptor physical) proverData
        rfl real isRam pulls i
      simpa only [loadWordChip_loadMemoryInteractionShape,
        loadWordChip_ramAccessOf_decoded, access, env] using raw
    have accessAddress :
        access.address =
          AddressOperation.alignedValue addressInput cols.address_operation := by
      dsimp only [access]
      rw [circuitRamAccessOf_eq_typed]
      simp only [LoadWordChip.ramAccessView, addressInput, input, cols]
    have effectiveAddress :=
      effectiveAddress_eq_ramCellBase_add_offset addressInput cols.address_operation
        access accessAddress (spec.1.2.2.2 realInput) baseBound immediateBound
    have priorValueEq :
        access.priorValue = input.memory_access.prev_value := by
      dsimp only [access]
      rw [circuitRamAccessOf_eq_typed]
      rfl
    have memoryAt (i : Fin 8) (k : ℕ)
        (indexEq : i.val = addressOffset addressInput + k)
        (byteEq : (wordBytes (Word.toBitVec64 input.memory_access.prev_value))[i] =
          BitVec.ofNat 8
            (if k = 0 then input.selected_word[0].val
             else if k = 1 then input.selected_word[0].val >>> 8
             else if k = 2 then input.selected_word[1].val
             else input.selected_word[1].val >>> 8)) :
        state.mem.get? ((AddressOperation.effectiveAddress addressInput).toNat + k) =
          some (BitVec.ofNat 8
            (if k = 0 then input.selected_word[0].val
             else if k = 1 then input.selected_word[0].val >>> 8
             else if k = 2 then input.selected_word[1].val
             else input.selected_word[1].val >>> 8)) := by
      calc
        state.mem.get? ((AddressOperation.effectiveAddress addressInput).toNat + k) =
            state.mem.get? ((ramCellOfAccess access).baseAddr.toNat + i.val) := by
              apply congrArg state.mem.get?
              rw [effectiveAddress, indexEq]
              omega
        _ = some (wordBytes (Word.toBitVec64 access.priorValue))[i] := stateBytes i
        _ = _ := by rw [priorValueEq, byteEq]
    have memoryByte₀Get := memoryAt i₀ 0
      (by simpa only [addressInput, Nat.add_zero] using i₀Eq)
      (by simpa using byte₀Eq)
    have memoryByte₁Get := memoryAt i₁ 1 (by simpa only [addressInput] using i₁Eq)
      (by simpa using byte₁Eq)
    have memoryByte₂Get := memoryAt i₂ 2 (by simpa only [addressInput] using i₂Eq)
      (by simpa using byte₂Eq)
    have memoryByte₃Get := memoryAt i₃ 3 (by simpa only [addressInput] using i₃Eq)
      (by simpa using byte₃Eq)
    have memoryByte₀ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat]? =
          some (BitVec.ofNat 8 input.selected_word[0].val) := by
      simpa using memoryByte₀Get
    have memoryByte₁ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat + 1]? =
          some (BitVec.ofNat 8 (input.selected_word[0].val >>> 8)) := by
      simpa using memoryByte₁Get
    have memoryByte₂ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat + 2]? =
          some (BitVec.ofNat 8 input.selected_word[1].val) := by
      simpa using memoryByte₂Get
    have memoryByte₃ :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat + 3]? =
          some (BitVec.ofNat 8 (input.selected_word[1].val >>> 8)) := by
      simpa using memoryByte₃Get
    have ready : LoadWordChip.AdvanceReady input cols program state := by
      refine ⟨guardInput, pcBound, oneHot, selected₀Bound, selected₁Bound, alignment,
        highBound, addressFacts.2.1, ?_, ?_, ?_, ?_⟩
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadWordChip.Inputs.op_b_val, LoadWordChip.Inputs.op_c_imm] using memoryByte₀
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadWordChip.Inputs.op_b_val, LoadWordChip.Inputs.op_c_imm] using memoryByte₁
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadWordChip.Inputs.op_b_val, LoadWordChip.Inputs.op_c_imm] using memoryByte₂
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadWordChip.Inputs.op_b_val, LoadWordChip.Inputs.op_c_imm] using memoryByte₃
    exact loadWordAdvanceReady_of_decoded proverData physical program state
      (by simpa only [input, cols, env] using ready)

/-- LoadWord's residue for the shared register-writing load constructor. -/
theorem loadWordChip_loadMemoryGroundingData :
    LoadMemoryChipGroundingData (loadWordChipDescriptor (p := p))
      loadWordChip_loadMemoryInteractionShape :=
  loadWordChip_loadMemoryGroundingData_of_eq
    loadWordChipDescriptor loadWordChip_loadMemoryInteractionShape rfl (HEq.rfl)

/-- **The LoadWord bundle instance**, assembled by the shared load constructor. -/
theorem loadWordChip_groundingContracts :
    ChipGroundingContracts (loadWordChipDescriptor (p := p)) :=
  loadWordChip_loadMemoryGroundingData.toContracts


end SP1Clean.Soundness
