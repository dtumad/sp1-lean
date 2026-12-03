import SP1Clean.Machine.Grounding.Contracts
import SP1Clean.Alignment.Chips.LoadByteChip.Contracts

/-! # LoadByte instruction grounding -/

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

/-- The LoadByte descriptor in the supported Core registry. -/
def loadByteChipDescriptor : SupportedChip p :=
  ⟨.loadByte, LoadByteChip.kind, LoadByteChip.circuit, LoadByteChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
/-- Small descriptor projections kept symbolic so decoded-row proofs never normalize the full
dependent component merely to identify its circuit, row view, or RAM access. -/
theorem loadByteChipDescriptor_table :
    (loadByteChipDescriptor (p := p)).table =
      ({ circuit := LoadByteChip.circuit (p := p), Assumptions := (LoadByteChip.circuit (p := p)).Assumptions, generation := LoadByteChip.generation } : Component (ZMod p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadByteChipDescriptor_rdGuard :
    (loadByteChipDescriptor (p := p)).rdGuard = .nonX0 := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadByteChipDescriptor_view (input : LoadByteChip.Inputs (ZMod p))
    (output : LoadByteChip.Columns (ZMod p)) :
    (loadByteChipDescriptor (p := p)).kind.view input output =
      LoadByteChip.rowView input output := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadByteChipDescriptor_ramAccess (input : LoadByteChip.Inputs (ZMod p))
    (output : LoadByteChip.Columns (ZMod p)) :
    (loadByteChipDescriptor (p := p)).kind.ramAccess input output =
      some (LoadByteChip.ramAccessView input output) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadByteChipDescriptor_chipSpec
    (input : LoadByteChip.Inputs (ZMod p))
    (output : LoadByteChip.Columns (ZMod p))
    (data : ProverData (ZMod p)) :
    (loadByteChipDescriptor (p := p)).kind.chipSpec input output data =
      LoadByteChip.Spec input output data := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadByteChipDescriptor_advanceReady
    (input : LoadByteChip.Inputs (ZMod p))
    (output : LoadByteChip.Columns (ZMod p))
    (program : GuestProgram) (state : SailState) :
    (loadByteChipDescriptor (p := p)).kind.advanceReady input output program state =
      LoadByteChip.AdvanceReady input output program state := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadByteChipDescriptor_assumptions_iff
    (env : Environment (ZMod p)) :
    (loadByteChipDescriptor (p := p)).table.CircuitAssumptions env ↔
      LoadByteChip.Assumptions
        (circuitRowInputOf LoadByteChip.circuit LoadByteChip.generation env) env.data := by
  chipAssumptionsIff loadByte

/-! ### LoadByte's retained circuit contracts -/

omit [Fact (2 ^ 25 < p)] in
/-- LoadByte retains the generic RAM timestamp reader immediately after its four-cell address
operation. -/
theorem LoadByteChip.ramTimestampContract :
    CircuitRamAccessTimestampContract (p := p) (LoadByteChip.circuit (p := p))
      LoadByteChip.rowView
      (fun input cols => some (LoadByteChip.ramAccessView input cols)) := by
  let input : Var LoadByteChip.Inputs (ZMod p) := varFromOffset LoadByteChip.Inputs 0
  let offset := size LoadByteChip.Inputs
  let readerInput : Var Readers.MemoryAccess.Inputs (ZMod p) :=
    ⟨input.memory_access, input.state.clk_high,
      input.state.clk_0_16 + input.state.clk_16_24 * 65536,
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
          input.offset_bit[2], input.is_lb + input.is_lbu⟩
        ((AddressOperation.circuit (p := p)).output
          ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
            input.offset_bit[2], input.is_lb + input.is_lbu⟩ offset))[0],
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
          input.offset_bit[2], input.is_lb + input.is_lbu⟩
        ((AddressOperation.circuit (p := p)).output
          ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
            input.offset_bit[2], input.is_lb + input.is_lbu⟩ offset))[1],
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
          input.offset_bit[2], input.is_lb + input.is_lbu⟩
        ((AddressOperation.circuit (p := p)).output
          ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
            input.offset_bit[2], input.is_lb + input.is_lbu⟩ offset))[2],
      input.memory_access.prev_value, input.is_lb + input.is_lbu⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, readerInput, LoadByteChip.circuit, LoadByteChip.main,
      Readers.MemoryAccess.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    constructor <;>
      simp only [input, readerInput, LoadByteChip.circuit, LoadByteChip.rowView,
        LoadByteChip.ramAccessView, LoadByteChip.isReal, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
/-- LoadByte's public RAM address is the output of its retained address operation. -/
theorem LoadByteChip.ramAddressContract :
    CircuitRamAddressContract (p := p) (LoadByteChip.circuit (p := p))
      (fun input cols => some (LoadByteChip.ramAccessView input cols))
      LoadByteChip.isReal := by
  let input : Var LoadByteChip.Inputs (ZMod p) := varFromOffset LoadByteChip.Inputs 0
  let offset := size LoadByteChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
      input.offset_bit[2], input.is_lb + input.is_lbu⟩
  refine .intro offset addressInput ?_ ?_ ?_
  · simp only [input, offset, addressInput, LoadByteChip.circuit, LoadByteChip.main,
      AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    simp only [input, offset, addressInput, LoadByteChip.circuit,
      LoadByteChip.ramAccessView, AddressOperation.alignedValue,
      AddressOperation.circuit, circuit_norm]
    simp only [FormalCircuitBase.output, circuit_norm]
  · intro env
    simp only [input, addressInput, LoadByteChip.isReal, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
/-- LoadByte retains the ordinary I-type register timestamp reader at the same zero-output
boundary as its RAM reader. -/
theorem LoadByteChip.itypeTimestampContract :
    CircuitITypeTimestampContract (p := p) (LoadByteChip.circuit (p := p))
      LoadByteChip.rowView := by
  let input : Var LoadByteChip.Inputs (ZMod p) := varFromOffset LoadByteChip.Inputs 0
  let offset := size LoadByteChip.Inputs
  let readerInput : Var Readers.ITypeReader.Inputs (ZMod p) :=
    ⟨input.adapter, input.is_lb + input.is_lbu, input.is_lb + input.is_lbu,
      input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536,
      input.state.pc, input.is_lb * 29 + input.is_lbu * 32,
      input.selected_byte + 65280 * input.msb, 65535 * input.msb,
      65535 * input.msb, 65535 * input.msb⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, readerInput, LoadByteChip.circuit, LoadByteChip.main,
      Readers.ITypeReader.circuit, circuit_norm]
  · intro env
    constructor <;>
      simp only [input, readerInput, LoadByteChip.rowView, LoadByteChip.isReal,
        Circuits.Types.ITypeReader.toAdapterView, circuit_norm]

/-- Opaque row-view spelling used at LoadByte's dependent decoder boundary. Keeping this value
folded prevents descriptor rewriting from normalizing the completed chip output. -/
@[irreducible] noncomputable def loadByteViewOf (env : Environment (ZMod p)) :
    Trace.RowView (ZMod p) :=
  LoadByteChip.rowView
    (circuitRowInputOf LoadByteChip.circuit LoadByteChip.generation env)
    (circuitRowOutputOf LoadByteChip.circuit LoadByteChip.generation env)

/-- Opaque RAM-view spelling paired with `loadByteViewOf`. -/
@[irreducible] noncomputable def loadByteRamAccessOf (env : Environment (ZMod p)) :
    Trace.RamAccessView (ZMod p) :=
  LoadByteChip.ramAccessView
    (circuitRowInputOf LoadByteChip.circuit LoadByteChip.generation env)
    (circuitRowOutputOf LoadByteChip.circuit LoadByteChip.generation env)

omit [Fact (2 ^ 25 < p)] in
/-- Assemble LoadByte's concrete circuit assumptions from the three grounded 64-bit words while
the completed circuit input remains opaque. -/
theorem loadByteAssumptions_env
    (env : Environment (ZMod p)) (data : ProverData (ZMod p))
    (base : Word.isU64 (loadByteViewOf env).adapter.op_b_memory.prev_value)
    (immediate : Word.isU64 (loadByteViewOf env).adapter.op_c)
    (ram : Word.isU64 (loadByteRamAccessOf env).priorValue) :
    LoadByteChip.Assumptions
      (circuitRowInputOf LoadByteChip.circuit LoadByteChip.generation env) data := by
  unfold LoadByteChip.Assumptions
  constructor
  · simpa only [LoadByteChip.Inputs.op_b_val, loadByteViewOf,
      LoadByteChip.rowView, Circuits.Types.ITypeReader.toAdapterView] using base
  constructor
  · simpa only [LoadByteChip.Inputs.op_c_imm, loadByteViewOf,
      LoadByteChip.rowView, Circuits.Types.ITypeReader.toAdapterView] using immediate
  · simpa only [loadByteRamAccessOf, LoadByteChip.ramAccessView] using ram

omit [Fact (2 ^ 25 < p)] in
/-- LoadByte's limb and byte mux selects exactly the byte indexed by its authenticated address
offset. This is the arithmetic seam between the whole-chip contract and Sail's byte memory. -/
theorem loadByte_selectedMemoryByte
    (input : LoadByteChip.Inputs (ZMod p))
    (cols : LoadByteChip.Columns (ZMod p))
    (data : ProverData (ZMod p))
    (spec : LoadByteChip.Spec input cols data)
    (real : LoadByteChip.isReal input = 1)
    (priorBound : Word.isU64 input.memory_access.prev_value) :
    ∃ i : Fin 8,
      i.val = addressOffset
        ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0],
          input.offset_bit[1], input.offset_bit[2], LoadByteChip.isReal input⟩ ∧
      (wordBytes (Word.toBitVec64 input.memory_access.prev_value))[i] =
        BitVec.ofNat 8 input.selected_byte.val := by
  obtain ⟨address, _memory, _reader, byteBounds, _msb, limbSelect, mux,
    _route, _unsigned, _lbBinary, _lbuBinary, _realBinary⟩ := spec
  obtain ⟨lowBound, highBound, _selectedBound⟩ := byteBounds real
  have decomposed := U16toU8OperationSafe.reassemble
    input.selected_limb input.selected_limb_low_byte
  have lowByte := lowByte_eq lowBound highBound decomposed
  have highByte := highByte_eq lowBound highBound decomposed
  have selectedZero
      (bitOne : input.offset_bit[1] = 0)
      (bitTwo : input.offset_bit[2] = 0) :
      input.selected_limb = input.memory_access.prev_value[0] := by
    apply sub_eq_zero.mp
    simpa [bitOne, bitTwo] using limbSelect.1
  have selectedOne
      (bitOne : input.offset_bit[1] = 1)
      (bitTwo : input.offset_bit[2] = 0) :
      input.selected_limb = input.memory_access.prev_value[1] := by
    symm
    apply sub_eq_zero.mp
    simpa [bitOne, bitTwo] using limbSelect.2.1
  have selectedTwo
      (bitOne : input.offset_bit[1] = 0)
      (bitTwo : input.offset_bit[2] = 1) :
      input.selected_limb = input.memory_access.prev_value[2] := by
    symm
    apply sub_eq_zero.mp
    simpa [bitOne, bitTwo] using limbSelect.2.2.1
  have selectedThree
      (bitOne : input.offset_bit[1] = 1)
      (bitTwo : input.offset_bit[2] = 1) :
      input.selected_limb = input.memory_access.prev_value[3] := by
    apply sub_eq_zero.mp
    simpa [bitOne, bitTwo] using limbSelect.2.2.2
  have lowMux (bitZero : input.offset_bit[0] = 0) :
      input.selected_byte = input.selected_limb_low_byte := by
    simpa [bitZero] using mux
  have highMux (bitZero : input.offset_bit[0] = 1) :
      input.selected_byte = LoadByteChip.highByte input := by
    simpa [bitZero] using mux
  have bitZeroBinary := address.1
  have bitOneBinary := address.2.1
  have bitTwoBinary := address.2.2.1
  change (input.offset_bit[0] = 0 ∨ input.offset_bit[0] = 1) at bitZeroBinary
  change (input.offset_bit[1] = 0 ∨ input.offset_bit[1] = 1) at bitOneBinary
  change (input.offset_bit[2] = 0 ∨ input.offset_bit[2] = 1) at bitTwoBinary
  have valOne : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt]
    have := Fact.out (p := 2 ^ 17 < p)
    omega
  rcases bitTwoBinary with bitTwo | bitTwo
  · rcases bitOneBinary with bitOne | bitOne
    · rcases bitZeroBinary with bitZero | bitZero
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · simp [addressOffset, bitZero, bitOne, bitTwo]
        · change (wordBytes
            (Word.toBitVec64 input.memory_access.prev_value))[0] = _
          rw [wordBytes_zero _ priorBound, ← selectedZero bitOne bitTwo, lowMux bitZero]
          exact lowByte
      · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
        · simp [addressOffset, bitZero, bitOne, bitTwo, valOne]
        · change (wordBytes
            (Word.toBitVec64 input.memory_access.prev_value))[1] = _
          rw [wordBytes_one _ priorBound, ← selectedZero bitOne bitTwo, highMux bitZero]
          exact highByte
    · rcases bitZeroBinary with bitZero | bitZero
      · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
        · simp [addressOffset, bitZero, bitOne, bitTwo, valOne]
        · change (wordBytes
            (Word.toBitVec64 input.memory_access.prev_value))[2] = _
          rw [wordBytes_two _ priorBound, ← selectedOne bitOne bitTwo, lowMux bitZero]
          exact lowByte
      · refine ⟨⟨3, by omega⟩, ?_, ?_⟩
        · simp [addressOffset, bitZero, bitOne, bitTwo, valOne]
        · change (wordBytes
            (Word.toBitVec64 input.memory_access.prev_value))[3] = _
          rw [wordBytes_three _ priorBound, ← selectedOne bitOne bitTwo, highMux bitZero]
          exact highByte
  · rcases bitOneBinary with bitOne | bitOne
    · rcases bitZeroBinary with bitZero | bitZero
      · refine ⟨⟨4, by omega⟩, ?_, ?_⟩
        · simp [addressOffset, bitZero, bitOne, bitTwo, valOne]
        · change (wordBytes
            (Word.toBitVec64 input.memory_access.prev_value))[4] = _
          rw [wordBytes_four _ priorBound, ← selectedTwo bitOne bitTwo, lowMux bitZero]
          exact lowByte
      · refine ⟨⟨5, by omega⟩, ?_, ?_⟩
        · simp [addressOffset, bitZero, bitOne, bitTwo, valOne]
        · change (wordBytes
            (Word.toBitVec64 input.memory_access.prev_value))[5] = _
          rw [wordBytes_five _ priorBound, ← selectedTwo bitOne bitTwo, highMux bitZero]
          exact highByte
    · rcases bitZeroBinary with bitZero | bitZero
      · refine ⟨⟨6, by omega⟩, ?_, ?_⟩
        · simp [addressOffset, bitZero, bitOne, bitTwo, valOne]
        · change (wordBytes
            (Word.toBitVec64 input.memory_access.prev_value))[6] = _
          rw [wordBytes_six _ priorBound, ← selectedThree bitOne bitTwo, lowMux bitZero]
          exact lowByte
      · refine ⟨⟨7, by omega⟩, ?_, ?_⟩
        · simp [addressOffset, bitZero, bitOne, bitTwo, valOne]
        · change (wordBytes
            (Word.toBitVec64 input.memory_access.prev_value))[7] = _
          rw [wordBytes_seven _ priorBound, ← selectedThree bitOne bitTwo, highMux bitZero]
          exact highByte

omit [Fact (2 ^ 25 < p)] in
/-- A real LoadByte row selects exactly one of LB and LBU. -/
theorem loadByte_oneHot
    (input : LoadByteChip.Inputs (ZMod p))
    (cols : LoadByteChip.Columns (ZMod p))
    (data : ProverData (ZMod p))
    (spec : LoadByteChip.Spec input cols data)
    (real : LoadByteChip.isReal input = 1) :
    (input.is_lb = 1 ∧ input.is_lbu = 0) ∨
      (input.is_lbu = 1 ∧ input.is_lb = 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, lbBinary, lbuBinary, _⟩ := spec
  rcases lbBinary with lbZero | lbOne
  · rcases lbuBinary with lbuZero | lbuOne
    · rw [LoadByteChip.isReal, lbZero, lbuZero] at real
      simp at real
    · exact Or.inr ⟨lbuOne, lbZero⟩
  · rcases lbuBinary with lbuZero | lbuOne
    · exact Or.inl ⟨lbOne, lbuZero⟩
    · rw [LoadByteChip.isReal, lbOne, lbuOne] at real
      have oneZero : (1 : ZMod p) = 0 := by linear_combination real
      exact (one_ne_zero oneZero).elim

/-- Specialize the generic literal-descriptor transport to LoadByte without unfolding its
completed circuit. -/
theorem loadByteSpec_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (h :
      ((loadByteChipDescriptor (p := p)).decodeRow data physical).chipSpec data) :
    LoadByteChip.Spec
      (circuitRowInputOf LoadByteChip.circuit LoadByteChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf LoadByteChip.circuit LoadByteChip.generation
        (Environment.fromArray physical data))
      data := by
  unfold loadByteChipDescriptor at h
  exact chipSpec_of_literalDescriptor LoadByteChip.kind LoadByteChip.circuit LoadByteChip.generation
    rfl .loadByte data physical h

/-- Specialize the folded `advanceReady` transport to LoadByte. -/
theorem loadByteAdvanceReady_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (program : GuestProgram) (state : SailState)
    (h : LoadByteChip.AdvanceReady
      (circuitRowInputOf LoadByteChip.circuit LoadByteChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf LoadByteChip.circuit LoadByteChip.generation
        (Environment.fromArray physical data))
      program state) :
    ((loadByteChipDescriptor (p := p)).decodeRow data physical).kind.advanceReady
      ((loadByteChipDescriptor (p := p)).decodeRow data physical).inputs
      ((loadByteChipDescriptor (p := p)).decodeRow data physical).cols
      program state := by
  unfold loadByteChipDescriptor
  apply advanceReady_of_literalDescriptor LoadByteChip.kind LoadByteChip.circuit LoadByteChip.generation
    rfl .loadByte data physical program state
  exact h

omit [Fact (2 ^ 25 < p)] in
theorem loadByteViewOf_eq (env : Environment (ZMod p)) :
    loadByteViewOf env =
      LoadByteChip.rowView
        (({ circuit := LoadByteChip.circuit (p := p), Assumptions := (LoadByteChip.circuit (p := p)).Assumptions, generation := LoadByteChip.generation } : Component (ZMod p)).rowInput env)
        (({ circuit := LoadByteChip.circuit (p := p), Assumptions := (LoadByteChip.circuit (p := p)).Assumptions, generation := LoadByteChip.generation } : Component (ZMod p)).rowOutput env) := by
  unfold loadByteViewOf
  rw [circuitRowInputOf_eq_component, circuitRowOutputOf_eq_component]

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem loadByteEvalInputAdapter
    (env : Environment (ZMod p)) (input : Var LoadByteChip.Inputs (ZMod p)) :
    (Eval.eval env input).adapter = Eval.eval env input.adapter := by
  rw [ProvableStruct.eval_var_eq_eval]
  rfl

omit [Fact (2 ^ 25 < p)] in
/-- LoadByte's folded completed row exposes the physical `op_a_0` input without unfolding its
output. This is the scalar bridge from the literal route assertion to the semantic Program row. -/
theorem loadByteViewOf_opA0 (env : Environment (ZMod p)) :
    (loadByteViewOf env).adapter.op_a_0 =
      Expression.eval env
        (varFromOffset (F := ZMod p) LoadByteChip.Inputs 0).adapter.op_a_0 := by
  unfold loadByteViewOf
  simp only [LoadByteChip.rowView]
  rw [circuitRowInputOf_eq_eval]
  change (Eval.eval env (varFromOffset (F := ZMod p) LoadByteChip.Inputs 0)).adapter.op_a_0 = _
  rw [loadByteEvalInputAdapter]
  exact Readers.ITypeReader.eval_opA0 env _

omit [Fact (2 ^ 25 < p)] in
theorem loadByteRamAccessOf_eq (env : Environment (ZMod p)) :
    loadByteRamAccessOf env =
      LoadByteChip.ramAccessView
        (({ circuit := LoadByteChip.circuit (p := p), Assumptions := (LoadByteChip.circuit (p := p)).Assumptions, generation := LoadByteChip.generation } : Component (ZMod p)).rowInput env)
        (({ circuit := LoadByteChip.circuit (p := p), Assumptions := (LoadByteChip.circuit (p := p)).Assumptions, generation := LoadByteChip.generation } : Component (ZMod p)).rowOutput env) := by
  unfold loadByteRamAccessOf
  rw [circuitRowInputOf_eq_component, circuitRowOutputOf_eq_component]

theorem loadByteRamAccessOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    decodedRamAccess ⟨loadByteChipDescriptor (p := p), physical⟩ data =
      loadByteRamAccessOf (Environment.fromArray physical data) := by
  unfold decodedRamAccess
  rw [DecodedInstructionRow.toChipRow_ramAccess]
  simp only [loadByteChipDescriptor_table, loadByteChipDescriptor_ramAccess, Option.getD_some]
  rw [loadByteRamAccessOf_eq]
  rfl

theorem loadByteViewOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    (DecodedInstructionRow.toChipRow
      ⟨loadByteChipDescriptor (p := p), physical⟩ data).view =
      loadByteViewOf (Environment.fromArray physical data) := by
  rw [DecodedInstructionRow.toChipRow_view]
  simp only [loadByteChipDescriptor_table, loadByteChipDescriptor_view]
  rw [loadByteViewOf_eq]
  rfl

theorem loadByteViewClockBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (guarantees : ({ circuit := LoadByteChip.circuit (p := p), Assumptions := (LoadByteChip.circuit (p := p)).Assumptions, generation := LoadByteChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (loadByteViewOf (Environment.fromArray physical data)).is_real = 1) :
    ViewClockBounds (loadByteViewOf (Environment.fromArray physical data)) := by
  rw [loadByteViewOf_eq] at real ⊢
  exact viewClockBounds_of_cpuStateContract LoadByteChip.circuit LoadByteChip.generation LoadByteChip.rowView
    LoadByteChip.cpuStateTimeContract data physical guarantees real

theorem loadByteTimestampBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := LoadByteChip.circuit (p := p), Assumptions := (LoadByteChip.circuit (p := p)).Assumptions, generation := LoadByteChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (guarantees : ({ circuit := LoadByteChip.circuit (p := p), Assumptions := (LoadByteChip.circuit (p := p)).Assumptions, generation := LoadByteChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (loadByteViewOf (Environment.fromArray physical data)).is_real = 1) :
    LoadMemoryTimestampBounds
      (loadByteViewOf (Environment.fromArray physical data))
      (loadByteRamAccessOf (Environment.fromArray physical data)) := by
  rw [loadByteViewOf_eq] at real ⊢
  rw [loadByteRamAccessOf_eq]
  exact loadMemoryTimestampBounds_of_contracts LoadByteChip.circuit LoadByteChip.generation
    LoadByteChip.rowView LoadByteChip.ramAccessView LoadByteChip.ramTimestampContract
    LoadByteChip.itypeTimestampContract data physical constraints guarantees real

omit [Fact (2 ^ 25 < p)] in
theorem loadByteIsRam_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := LoadByteChip.circuit (p := p), Assumptions := (LoadByteChip.circuit (p := p)).Assumptions, generation := LoadByteChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (real : (loadByteViewOf
      (Environment.fromArray physical data)).is_real = 1) :
    RamAccessIsRam (loadByteRamAccessOf (Environment.fromArray physical data)) := by
  rw [loadByteViewOf_eq] at real
  rw [loadByteRamAccessOf_eq]
  exact ramAccessIsRam_of_addressContract LoadByteChip.circuit LoadByteChip.generation
    (fun input cols => some (LoadByteChip.ramAccessView input cols))
    LoadByteChip.isReal LoadByteChip.ramAddressContract data physical constraints
    (by simpa only [LoadByteChip.rowView] using real) _ rfl

theorem loadByteChip_viewClockBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadByteChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  obtain ⟨chip, physical⟩ := decoded
  have hchip' : chip = loadByteChipDescriptor (p := p) := hchip
  subst hchip'
  rw [loadByteChipDescriptor_table] at guarantees
  rw [loadByteViewOf_decoded] at real ⊢
  exact loadByteViewClockBounds_env data physical guarantees real

theorem loadByteChip_timestampBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadByteChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    LoadMemoryTimestampBounds (decoded.toChipRow data).view
      (decodedRamAccess decoded data) := by
  obtain ⟨chip, physical⟩ := decoded
  have hchip' : chip = loadByteChipDescriptor (p := p) := hchip
  subst hchip'
  rw [loadByteChipDescriptor_table] at constraints guarantees
  rw [loadByteViewOf_decoded] at real ⊢
  rw [loadByteRamAccessOf_decoded]
  exact loadByteTimestampBounds_env data physical constraints guarantees real

theorem loadByteChip_isRam
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadByteChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    RamAccessIsRam (decodedRamAccess decoded data) := by
  obtain ⟨chip, physical⟩ := decoded
  have hchip' : chip = loadByteChipDescriptor (p := p) := hchip
  subst hchip'
  rw [loadByteChipDescriptor_table] at constraints
  rw [loadByteViewOf_decoded] at real
  rw [loadByteRamAccessOf_decoded]
  exact loadByteIsRam_env data physical constraints real

omit [Fact (2 ^ 25 < p)] in
/-- LoadByte's public exposed Memory list evaluates to the normal-load six-message layout. -/
theorem loadByteChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    ({ circuit := LoadByteChip.circuit (p := p), Assumptions := (LoadByteChip.circuit (p := p)).Assumptions, generation := LoadByteChip.generation } : Component (ZMod p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (loadMemoryInteractions
        (LoadByteChip.rowView
          (Eval.eval env (varFromOffset (F := ZMod p) LoadByteChip.Inputs 0))
          (Eval.eval env ((LoadByteChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) LoadByteChip.Inputs 0) (size LoadByteChip.Inputs))))
        (LoadByteChip.ramAccessView
          (Eval.eval env (varFromOffset (F := ZMod p) LoadByteChip.Inputs 0))
          (Eval.eval env ((LoadByteChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) LoadByteChip.Inputs 0)
            (size LoadByteChip.Inputs))))).map TypedInteraction.raw := by
  chipMemoryValues p loadByte loadMemoryInteractions
  simp only [ramPriorMessage, ramPushMessage, rtypePriorMessage, rtypeReadBackMessage,
    rtypeWriteMessage, LoadByteChip.rowView, LoadByteChip.ramAccessView,
    LoadByteChip.isReal, AddressOperation.alignedValue,
    Circuits.Types.ITypeReader.toAdapterView, LoadByteChip.circuit, circuit_norm]
  simp only [FormalCircuitBase.output, circuit_norm]

/-- Lift LoadByte's evaluated six-message list to the folded decoded-row boundary. -/
theorem loadByteChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadByteChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      loadMemoryInteractions (decoded.toChipRow data).view
        (decodedRamAccess decoded data) := by
  chipTypedMemoryInteractions p loadByte loadMemoryInteractions

/-- LoadByte instantiates the authenticated normal-load interaction shape. -/
noncomputable def loadByteChip_loadMemoryInteractionShape :
    LoadMemoryInteractionShape (loadByteChipDescriptor (p := p)) where
  access := decodedRamAccess
  access_eq := by
    chipShapeAccessEq
  interactions := loadByteChip_typedMemoryInteractions_eq


end

variable [Fact (2 ^ 25 < p)]

private theorem loadByteChip_loadMemoryGroundingData_of_eq
    (chip : SupportedChip p) (shape : LoadMemoryInteractionShape chip)
    (chipEq : chip = loadByteChipDescriptor (p := p))
    (shapeEq : HEq shape (loadByteChip_loadMemoryInteractionShape (p := p))) :
    LoadMemoryChipGroundingData chip shape := by
  subst chip
  cases shapeEq
  constructor
  · exact rfl
  · exact loadByteChip_viewClockBounds
  · exact loadByteChip_timestampBounds
  · exact loadByteChip_isRam
  · chip_field_rfl loadByteChipDescriptor (p := p)
  · chip_field_rfl loadByteChipDescriptor (p := p)
  · chip_field_rfl loadByteChipDescriptor (p := p)
  · chip_field_rfl loadByteChipDescriptor (p := p)
  · intro proverData decoded hchip staticInputs real program decode memory
    have pulled := loadPulledWords_isU64_of_shape
      loadByteChip_loadMemoryInteractionShape decoded proverData hchip real memory
    chip_subst loadByteChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    have immC :
        (programAccess
          ((DecodedInstructionRow.mk loadByteChipDescriptor physical).toChipRow
            proverData).view).toRow.imm_c = 1 := by
      simp only [programAccess, ProgramAccess.toRow, loadByteViewOf_decoded,
        loadByteViewOf, LoadByteChip.rowView, Circuits.Types.ITypeReader.toAdapterView]
    have immediate := decode.immediate_words_isU64.2 immC
    have base :
        Word.isU64 (loadByteViewOf env).adapter.op_b_memory.prev_value := by
      simpa only [loadByteViewOf_decoded, env] using pulled.2.2
    have immediate' : Word.isU64 (loadByteViewOf env).adapter.op_c := by
      simpa only [programAccess, ProgramAccess.toRow, loadByteViewOf_decoded, env]
        using immediate
    have ram : Word.isU64 (loadByteRamAccessOf env).priorValue := by
      simpa only [loadByteChip_loadMemoryInteractionShape,
        loadByteRamAccessOf_decoded, env] using pulled.1
    have assumptions :=
      loadByteAssumptions_env env proverData base immediate' ram
    change LoadByteChip.Assumptions
      (({ circuit := LoadByteChip.circuit (p := p), Assumptions := (LoadByteChip.circuit (p := p)).Assumptions, generation := LoadByteChip.generation } : Component (ZMod p)).rowInput env)
      proverData
    rw [← circuitRowInputOf_eq_component]
    exact assumptions
  · exact loadByteChipDescriptor_rdGuard
  · intro proverData decoded hchip rowConstraints real
    chip_subst loadByteChipDescriptor (p := p)
    rw [loadByteViewOf_decoded, loadByteViewOf_opA0]
    let input : Var LoadByteChip.Inputs (ZMod p) := varFromOffset LoadByteChip.Inputs 0
    let offset := size LoadByteChip.Inputs
    have mainConstraints :
        Operations.ConstraintsHold (Environment.fromArray physical proverData)
          ((LoadByteChip.main input).operations offset) :=
      (Component.constraintsHold_iff _).mp rowConstraints
    exact LoadByteChip.eval_inputOpA0_eq_zero_of_mainConstraints
      input offset (Environment.fromArray physical proverData) mainConstraints
  · intro proverData decoded hchip staticInputs real guard program decode
      openInputs state operands sourceA pulls
    have rowConstraints := staticInputs.constraints
    have programSpec := staticInputs.programRowSpec real
    have chipSpec := staticInputs.chipSpec openInputs
    have isRam := loadByteChip_isRam decoded proverData hchip rowConstraints real
    chip_subst loadByteChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input := circuitRowInputOf (p := p) LoadByteChip.circuit LoadByteChip.generation env
    let cols := circuitRowOutputOf (p := p) LoadByteChip.circuit LoadByteChip.generation env
    have decodedSpec :
        ((loadByteChipDescriptor (p := p)).decodeRow proverData physical).chipSpec
          proverData := chipSpec
    have spec : LoadByteChip.Spec input cols proverData := by
      simpa only [input, cols, env] using
        loadByteSpec_of_decoded proverData physical decodedSpec
    have realInput : LoadByteChip.isReal input = 1 := by
      unfold ChipRow.is_real at real
      rw [loadByteViewOf_decoded] at real
      simpa only [input, loadByteViewOf, LoadByteChip.rowView] using real
    have concreteAssumptions : LoadByteChip.Assumptions input proverData :=
      (loadByteChipDescriptor_assumptions_iff env).mp openInputs.assumptions
    obtain ⟨baseBound, immediateBound, priorBound⟩ := concreteAssumptions
    have guardInput : input.adapter.op_a ≠ 0 := by
      unfold RdGuardFact at guard
      rw [loadByteChipDescriptor_rdGuard] at guard
      change
        ((DecodedInstructionRow.mk loadByteChipDescriptor physical).toChipRow
          proverData).view.adapter.op_a ≠ 0 at guard
      rw [loadByteViewOf_decoded] at guard
      simpa only [input, loadByteViewOf, LoadByteChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView] using guard
    have pcBound : input.state.pc[0].val < 2 ^ 16 := by
      have bound := programSpec.2.1
      change
        ((DecodedInstructionRow.mk loadByteChipDescriptor physical).toChipRow
          proverData).view.state.pc[0].val < 2 ^ 16 at bound
      rw [loadByteViewOf_decoded] at bound
      simpa only [input, loadByteViewOf, LoadByteChip.rowView] using bound
    have oneHot := loadByte_oneHot input cols proverData spec realInput
    let addressInput : AddressOperation.Inputs (ZMod p) :=
      ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0],
        input.offset_bit[1], input.offset_bit[2], LoadByteChip.isReal input⟩
    have addressFacts := AddressOperation.effectiveAddress_facts
      baseBound immediateBound
        (AddressOperation.validAddress_of_spec (spec.1.2.2.2 realInput))
    obtain ⟨index, indexEq, byteEq⟩ :=
      loadByte_selectedMemoryByte input cols proverData spec realInput priorBound
    have stateByteRaw := ramPriorByte_of_loadShape
      loadByteChip_loadMemoryInteractionShape
      (DecodedInstructionRow.mk loadByteChipDescriptor physical) proverData
      rfl real isRam pulls index
    have stateByte :
        state.mem.get?
          ((ramCellOfAccess (loadByteRamAccessOf env)).baseAddr.toNat + index.val) =
            some (wordBytes
              (Word.toBitVec64 (loadByteRamAccessOf env).priorValue))[index] := by
      simpa only [loadByteChip_loadMemoryInteractionShape,
        loadByteRamAccessOf_decoded, env] using stateByteRaw
    have accessAddress :
        (loadByteRamAccessOf env).address =
          AddressOperation.alignedValue addressInput cols.address_operation := by
      simp only [loadByteRamAccessOf, LoadByteChip.ramAccessView, addressInput,
        input, cols]
    have effectiveAddress :=
      effectiveAddress_eq_ramCellBase_add_offset addressInput cols.address_operation
        (loadByteRamAccessOf env) accessAddress (spec.1.2.2.2 realInput)
        baseBound immediateBound
    have memoryByteGet :
        state.mem.get? (AddressOperation.effectiveAddress addressInput).toNat =
          some (BitVec.ofNat 8 input.selected_byte.val) := by
      calc
        state.mem.get? (AddressOperation.effectiveAddress addressInput).toNat =
            state.mem.get? (
              (ramCellOfAccess (loadByteRamAccessOf env)).baseAddr.toNat +
                index.val) := by rw [effectiveAddress, indexEq]
        _ = some
            (wordBytes (Word.toBitVec64
              (loadByteRamAccessOf env).priorValue))[index] := stateByte
        _ = some (BitVec.ofNat 8 input.selected_byte.val) := by
          rw [show (loadByteRamAccessOf env).priorValue =
              input.memory_access.prev_value from by
            simp only [loadByteRamAccessOf, LoadByteChip.ramAccessView, input]]
          rw [byteEq]
    have memoryByte :
        state.mem[(AddressOperation.effectiveAddress addressInput).toNat]? =
          some (BitVec.ofNat 8 input.selected_byte.val) := memoryByteGet
    have ready : LoadByteChip.AdvanceReady input cols program state := by
      have highBound :
          (AddressOperation.effectiveAddress addressInput).toNat + 1 ≤ 2 ^ 48 :=
        Nat.succ_le_iff.mpr addressFacts.1
      refine ⟨guardInput, pcBound, oneHot, ?_, addressFacts.2.1, ?_⟩
      · simpa only [addressInput, AddressOperation.effectiveAddress,
          LoadByteChip.Inputs.op_b_val, LoadByteChip.Inputs.op_c_imm] using highBound
      · simpa only [addressInput,
          AddressOperation.effectiveAddress, LoadByteChip.Inputs.op_b_val,
          LoadByteChip.Inputs.op_c_imm] using memoryByte
    exact loadByteAdvanceReady_of_decoded proverData physical program state
      (by simpa only [input, cols, env] using ready)

/-- LoadByte's residue for the shared register-writing load constructor. -/
theorem loadByteChip_loadMemoryGroundingData :
    LoadMemoryChipGroundingData (loadByteChipDescriptor (p := p))
      loadByteChip_loadMemoryInteractionShape :=
  loadByteChip_loadMemoryGroundingData_of_eq
    loadByteChipDescriptor loadByteChip_loadMemoryInteractionShape rfl (HEq.rfl)

/-- **The LoadByte bundle instance**, assembled by the shared load constructor. -/
theorem loadByteChip_groundingContracts :
    ChipGroundingContracts (loadByteChipDescriptor (p := p)) :=
  loadByteChip_loadMemoryGroundingData.toContracts


end SP1Clean.Soundness
