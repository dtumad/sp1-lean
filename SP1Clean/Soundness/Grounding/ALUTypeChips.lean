module

public import SP1Clean.Alignment.Chips.AluX0Chip.Contracts
public import SP1Clean.Soundness.Grounding.ALUShape
import SP1Clean.Alignment.Chips.AddwChip.Contracts
public import SP1Clean.Alignment.Chips.BitwiseChip.Contracts
public import SP1Clean.Alignment.Chips.LtChip.Contracts
public import SP1Clean.Alignment.Chips.ShiftLeftChip.Contracts
public import SP1Clean.Alignment.Chips.ShiftRightChip.Contracts

/-! # Instantiating the common ALU memory shape

The chip-specific proofs connect the registered circuits and decoded rows
to the register and immediate wiring proved in `ALUShape`.
-/

public section

open Clean

open LeanRV64D

namespace SP1Clean.Soundness

open Sail LeanRV64D LeanRV64D.Functions
open Air.Flat Circuit
open SP1Clean.Soundness.TimedGrounding
open SP1Clean.Semantics
open SP1Clean.Channels (StateMsg MemoryMsg memoryChannel byteChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Substitute a decoded row's descriptor.  This removes only the constructor/substitution preamble
every per-chip lemma below repeats; the caller's `decoded`/`hchip` binders are referenced by name
and the destructured `physical` stays visible to the closer, so a signature mismatch is a loud
`unknown identifier`. -/
local macro "descriptorSubst " desc:term : tactic => do
  let decoded := Lean.mkIdent `decoded
  let hchip := Lean.mkIdent `hchip
  let physical := Lean.mkIdent `physical
  `(tactic| (
    obtain ⟨chip, $physical:ident⟩ := $decoded
    have descriptorEq : chip = $desc := $hchip
    subst descriptorEq))

/-- Discharge a `viewOf` state projection from the chip's own input/output state binding.  Only the
chip names and the `viewOf`/`rowView` unfold set vary. -/
local macro "aluViewState " inputs:term ", " component:term ", " inputOutput:term ", "
    unfolds:Lean.Parser.Tactic.simpLemma,* : tactic => do
  let env := Lean.mkIdent `env
  `(tactic| (
    have inputEq : Eval.eval $env (varFromOffset $inputs 0) =
        ($component (p := p)).rowInput $env :=
      eval_varFromOffset_valueFromOffset $inputs 0 $env
    simp only [$unfolds,*]
    exact ($inputOutput $env).symm.trans
      (congrArg (fun input : $inputs (ZMod p) => input.state) inputEq.symm)))

/-- As `aluViewState`, for the adapter projection through the shared `ALUTypeReader` view map. -/
local macro "aluViewAdapter " inputs:term ", " component:term ", " inputOutput:term ", "
    unfolds:Lean.Parser.Tactic.simpLemma,* : tactic => do
  let env := Lean.mkIdent `env
  `(tactic| (
    have inputEq : Eval.eval $env (varFromOffset $inputs 0) =
        ($component (p := p)).rowInput $env :=
      eval_varFromOffset_valueFromOffset $inputs 0 $env
    simp only [$unfolds,*]
    exact congrArg Circuits.Types.ALUTypeReader.toAdapterView
      (($inputOutput $env).symm.trans
        (congrArg (fun input : $inputs (ZMod p) => input.adapter) inputEq.symm))))

/-- Open a chip's Memory-interaction evaluation at its own `main`, without unfolding the completed
circuit: rewrite the component list, restate it at `main`, then apply the chip's exposed list. -/
local macro "memoryValuesPreamble " inputs:term ", " main:term ", " interEq:term : tactic => do
  let env := Lean.mkIdent `env
  `(tactic| (
    rw [Operations.interactionValuesWith_eq_map, Component.interactionsWith_eq]
    change List.map (AbstractInteraction.eval $env)
        ((($main (varFromOffset $inputs 0)).operations
          (size $inputs)).interactionsWith (memoryChannel (p := p)).toRaw) = _
    rw [$interEq:term]))

section Addw

variable [Fact (2 ^ 25 < p)]

omit [Fact (2 ^ 25 < p)] in
/-- The immediate-capable Addw descriptor in the supported Core registry. -/
@[expose] def addwChipDescriptor : SupportedChip p :=
  ⟨.addw, AddwChip.kind, AddwChip.circuit, AddwChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
@[expose] noncomputable def addwViewOf (env : Environment (ZMod p)) : Trace.RowView (ZMod p) :=
  AddwChip.rowView
    ((AddwChip.component (p := p)).rowInput env)
    ((AddwChip.component (p := p)).rowOutput env)

theorem addwViewOf_decodeRow (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    ((addwChipDescriptor (p := p)).decodeRow data physical).view =
      addwViewOf (Environment.fromArray physical data) := rfl

omit [Fact (2 ^ 25 < p)] in
private theorem addwChipDescriptor_table :
    (addwChipDescriptor (p := p)).table =
      (AddwChip.component (p := p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem addwViewOf_state (env : Environment (ZMod p)) :
    (addwViewOf env).state =
      (Eval.eval env (varFromOffset (F := ZMod p) AddwChip.Inputs 0)).state := by
  aluViewState AddwChip.Inputs, AddwChip.component, AddwChip.inputOutputState,
    addwViewOf, AddwChip.rowView

omit [Fact (2 ^ 25 < p)] in
theorem addwViewOf_adapter (env : Environment (ZMod p)) :
    (addwViewOf env).adapter =
      (Eval.eval env
        (varFromOffset (F := ZMod p) AddwChip.Inputs 0)).adapter.toAdapterView := by
  aluViewAdapter AddwChip.Inputs, AddwChip.component, AddwChip.inputOutputAdapter,
    addwViewOf, AddwChip.rowView

omit [Fact (2 ^ 25 < p)] in
theorem addwViewOf_opA0 (env : Environment (ZMod p)) :
    (addwViewOf env).adapter.op_a_0 =
      Expression.eval env
        (varFromOffset (F := ZMod p) AddwChip.Inputs 0).adapter.op_a_0 := by
  rw [addwViewOf_adapter]
  change (Eval.eval env
    (varFromOffset (F := ZMod p) AddwChip.Inputs 0)).adapter.op_a_0 = _
  rw [AddwChip.eval_inputAdapter]
  exact Readers.ALUTypeReader.eval_opA0 env _

omit [Fact (2 ^ 25 < p)] in
private theorem addwViewOf_isReal (env : Environment (ZMod p)) :
    (addwViewOf env).is_real =
      (Eval.eval env (varFromOffset (F := ZMod p) AddwChip.Inputs 0)).is_real := by
  exact congrArg (fun input : AddwChip.Inputs (ZMod p) => input.is_real)
    (eval_varFromOffset_valueFromOffset AddwChip.Inputs 0 env).symm

omit [Fact (2 ^ 25 < p)] in
private theorem addwViewOf_rdWrite (env : Environment (ZMod p)) :
    (addwViewOf env).rdWrite =
      Eval.eval env
        (#v[var { index := size AddwChip.Inputs },
            var { index := size AddwChip.Inputs + 1 },
            var { index := size AddwChip.Inputs + 2 } * 65535,
            var { index := size AddwChip.Inputs + 2 } * 65535] :
          Word (Expression (ZMod p))) := by
  let input : Var AddwChip.Inputs (ZMod p) := varFromOffset AddwChip.Inputs 0
  let offset := size AddwChip.Inputs
  have outputEq : Eval.eval env ((AddwChip.circuit (p := p)).output input offset) =
      (AddwChip.component (p := p)).rowOutput env := rfl
  simp only [addwViewOf, AddwChip.rowView, AddwChip.resultWord]
  rw [← outputEq]
  change AddwChip.resultWord
    (Eval.eval env ((AddwChip.elaborated (p := p)).output input offset)) = _
  rw [AddwChip.directOutput_eq, AddwChip.eval_columns]
  apply Vector.ext; intro i hi
  interval_cases i <;> simp only [offset, AddwChip.resultWord,
    Vector.getElem_mapRange, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
/-- Addw's completed exposed Memory list evaluates to the canonical conditional six-pack. -/
theorem addwChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    (AddwChip.component (p := p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (aluViewMemoryInteractions (addwViewOf env)).map TypedInteraction.raw := by
  memoryValuesPreamble AddwChip.Inputs, AddwChip.main, AddwChip.interactionsWith_memory_eq
  simp only [AddwChip.exposedMemoryInteractions, aluViewMemoryInteractions, List.map_cons,
    List.map_nil, TypedInteraction.pulledIfValue_raw, TypedInteraction.pushedIfValue_raw,
    Channel.eval_pulledIf, Channel.eval_pushedIf, eval_registerMemoryMessage]
  simp only [rtypePriorMessage, rtypeReadBackMessage, rtypeWriteMessage,
    addwViewOf_state, addwViewOf_adapter, addwViewOf_isReal, addwViewOf_rdWrite,
    Circuits.Types.ALUTypeReader.toAdapterView, circuit_norm]

/-- Lift Addw's evaluated conditional six-pack to the typed decoded-row boundary. -/
theorem addwChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = addwChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      aluViewMemoryInteractions (decoded.toChipRow data).view := by
  descriptorSubst addwChipDescriptor (p := p)
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [DecodedInstructionRow.interactionsWith_raw]
  simpa only [DecodedInstructionRow.environment, DecodedInstructionRow.toChipRow,
    addwViewOf_decodeRow, addwChipDescriptor_table] using
    addwChip_memoryInteractionValues_eq (Environment.fromArray physical data)

/-- Addw instantiates the canonical immediate-capable ALU Memory shape. -/
theorem addwChip_aluTypeMemoryInteractionShape :
    ALUTypeMemoryInteractionShape (addwChipDescriptor (p := p)) :=
  addwChip_typedMemoryInteractions_eq

omit [Fact (2 ^ 25 < p)] in
/-- Addw's retained reader through the scalar ALU timestamp contract. -/
theorem AddwChip.aluTypeTimestampContract :
    CircuitALUTypeTimestampContract (p := p) (AddwChip.circuit (p := p))
      AddwChip.rowView := by
  let input : Var AddwChip.Inputs (ZMod p) := varFromOffset AddwChip.Inputs 0
  let offset := size AddwChip.Inputs
  let readerInput := AddwChip.aluTypeReaderInput input offset
  refine .intro (offset + 3) readerInput (AddwChip.aluTypeReader_mem input offset) ?_
  intro _generation env _constraints
  constructor <;>
    simp only [input, offset, readerInput, AddwChip.aluTypeReaderInput, AddwChip.circuit,
      AddwChip.rowView, Circuits.Types.ALUTypeReader.toAdapterView, circuit_norm]

theorem addwChip_viewClockBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = addwChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  descriptorSubst addwChipDescriptor (p := p)
  exact viewClockBounds_of_cpuStateContract (AddwChip.circuit (p := p)) AddwChip.generation AddwChip.rowView
    AddwChip.cpuStateTimeContract data physical guarantees real

theorem addwChip_activeTimestampBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = addwChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ALUTypeTimestampBounds (decoded.toChipRow data).view := by
  descriptorSubst addwChipDescriptor (p := p)
  exact aluTypeTimestampBounds_of_contract AddwChip.circuit AddwChip.generation AddwChip.rowView
    AddwChip.aluTypeTimestampContract data physical constraints guarantees real

/-- The committed decode supplies Addw's register/immediate selector bit. -/
theorem addwChip_immBinary {program : GuestProgram}
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (decode : decodedInROM program (programAccess (decoded.toChipRow data).view).toRow) :
    (decoded.toChipRow data).view.adapter.imm_c = 0 ∨
      (decoded.toChipRow data).view.adapter.imm_c = 1 := by
  simpa only [programAccess, ProgramAccess.toRow] using decode.immediate_flags_binary.2

/-- On Addw's immediate form, the committed operand is a canonical 64-bit word. -/
theorem addwChip_immediate_isU64 {program : GuestProgram}
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (decode : decodedInROM program (programAccess (decoded.toChipRow data).view).toRow)
    (immediate : (decoded.toChipRow data).view.adapter.imm_c = 1) :
    Word.isU64 (decoded.toChipRow data).view.adapter.op_c :=
  decode.immediate_words_isU64.2 (by
    simpa only [programAccess, ProgramAccess.toRow] using immediate)

/-- Descriptor-level form of Addw's physical immediate-consistency binding. -/
theorem addwChip_opCBinding_of_constraints (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = addwChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (immediate : (decoded.toChipRow data).view.adapter.imm_c = 1) :
    (decoded.toChipRow data).view.adapter.op_c_memory.prev_value =
      (decoded.toChipRow data).view.adapter.op_c := by
  descriptorSubst addwChipDescriptor (p := p)
  exact AddwChip.rowViewOpCBinding_of_constraints
    (Environment.fromArray physical data) constraints immediate

end Addw

section Bitwise

variable [Fact (2 ^ 25 < p)]

omit [Fact (2 ^ 25 < p)] in
/-- The immediate-capable Bitwise descriptor in the supported Core registry. -/
@[expose] def bitwiseChipDescriptor : SupportedChip p :=
  ⟨.bitwise, BitwiseChip.kind, BitwiseChip.circuit, BitwiseChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
@[expose] noncomputable def bitwiseViewOf (env : Environment (ZMod p)) : Trace.RowView (ZMod p) :=
  BitwiseChip.physicalView env

private theorem bitwiseViewOf_decodeRow (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    ((bitwiseChipDescriptor (p := p)).decodeRow data physical).view =
      bitwiseViewOf (Environment.fromArray physical data) := rfl

omit [Fact (2 ^ 25 < p)] in
private theorem bitwiseChipDescriptor_table :
    (bitwiseChipDescriptor (p := p)).table =
      (BitwiseChip.component (p := p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem bitwiseViewOf_state (env : Environment (ZMod p)) :
    (bitwiseViewOf env).state =
      (Eval.eval env (varFromOffset (F := ZMod p) BitwiseChip.Inputs 0)).state := by
  aluViewState BitwiseChip.Inputs, BitwiseChip.component, BitwiseChip.inputOutputState,
    bitwiseViewOf, BitwiseChip.physicalView, BitwiseChip.rowView

omit [Fact (2 ^ 25 < p)] in
theorem bitwiseViewOf_adapter (env : Environment (ZMod p)) :
    (bitwiseViewOf env).adapter =
      (Eval.eval env
        (varFromOffset (F := ZMod p) BitwiseChip.Inputs 0)).adapter.toAdapterView := by
  aluViewAdapter BitwiseChip.Inputs, BitwiseChip.component, BitwiseChip.inputOutputAdapter,
    bitwiseViewOf, BitwiseChip.physicalView, BitwiseChip.rowView

omit [Fact (2 ^ 25 < p)] in
private theorem bitwiseViewOf_isReal (env : Environment (ZMod p)) :
    (bitwiseViewOf env).is_real =
      (Eval.eval env (varFromOffset (F := ZMod p) BitwiseChip.Inputs 0)).is_real :=
  BitwiseChip.physicalView_isReal env

omit [Fact (2 ^ 25 < p)] in
private theorem bitwiseViewOf_rdWrite (env : Environment (ZMod p)) :
    (bitwiseViewOf env).rdWrite =
      Eval.eval env
        (#v[var { index := size BitwiseChip.Inputs + 8 } +
              var { index := size BitwiseChip.Inputs + 9 } * 256,
            var { index := size BitwiseChip.Inputs + 10 } +
              var { index := size BitwiseChip.Inputs + 11 } * 256,
            var { index := size BitwiseChip.Inputs + 12 } +
              var { index := size BitwiseChip.Inputs + 13 } * 256,
            var { index := size BitwiseChip.Inputs + 14 } +
              var { index := size BitwiseChip.Inputs + 15 } * 256] :
          Word (Expression (ZMod p))) := by
  let input : Var BitwiseChip.Inputs (ZMod p) := varFromOffset BitwiseChip.Inputs 0
  let offset := size BitwiseChip.Inputs
  have outputEq : Eval.eval env ((BitwiseChip.circuit (p := p)).output input offset) =
      BitwiseChip.physicalCols env := rfl
  simp only [bitwiseViewOf, BitwiseChip.physicalView, BitwiseChip.rowView]
  rw [← outputEq]
  change BitwiseU16Operation.resultWord
      ((Eval.eval env ((BitwiseChip.elaborated (p := p)).output input offset)).bitwise_operation.bitwise_operation.result) = _
  rw [BitwiseChip.directOutput_eq, BitwiseChip.eval_columns]
  apply Vector.ext; intro i hi
  interval_cases i <;> simp only [offset, BitwiseU16Operation.resultWord,
    Vector.getElem_mapRange, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
/-- Bitwise's completed exposed Memory list evaluates to the canonical conditional six-pack. -/
theorem bitwiseChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    (BitwiseChip.component (p := p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (aluViewMemoryInteractions (bitwiseViewOf env)).map TypedInteraction.raw := by
  memoryValuesPreamble BitwiseChip.Inputs, BitwiseChip.main, BitwiseChip.interactionsWith_memory_eq
  simp only [BitwiseChip.exposedMemoryInteractions, aluViewMemoryInteractions, List.map_cons,
    List.map_nil, TypedInteraction.pulledIfValue_raw, TypedInteraction.pushedIfValue_raw,
    Channel.eval_pulledIf, Channel.eval_pushedIf, eval_registerMemoryMessage]
  simp only [rtypePriorMessage, rtypeReadBackMessage, rtypeWriteMessage,
    bitwiseViewOf_state, bitwiseViewOf_adapter, bitwiseViewOf_isReal, bitwiseViewOf_rdWrite,
    Circuits.Types.ALUTypeReader.toAdapterView, circuit_norm]

/-- Lift Bitwise's evaluated conditional six-pack to the typed decoded-row boundary. -/
theorem bitwiseChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = bitwiseChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      aluViewMemoryInteractions (decoded.toChipRow data).view := by
  descriptorSubst bitwiseChipDescriptor (p := p)
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [DecodedInstructionRow.interactionsWith_raw]
  simpa only [DecodedInstructionRow.environment, DecodedInstructionRow.toChipRow,
    bitwiseViewOf_decodeRow, bitwiseChipDescriptor_table] using
    bitwiseChip_memoryInteractionValues_eq (Environment.fromArray physical data)

/-- Bitwise instantiates the canonical immediate-capable ALU Memory shape. -/
theorem bitwiseChip_aluTypeMemoryInteractionShape :
    ALUTypeMemoryInteractionShape (bitwiseChipDescriptor (p := p)) :=
  bitwiseChip_typedMemoryInteractions_eq

omit [Fact (2 ^ 25 < p)] in
/-- Bitwise's retained reader through the scalar ALU timestamp contract. -/
theorem BitwiseChip.aluTypeTimestampContract :
    CircuitALUTypeTimestampContract (p := p) (BitwiseChip.circuit (p := p))
      BitwiseChip.rowView := by
  let input : Var BitwiseChip.Inputs (ZMod p) := varFromOffset BitwiseChip.Inputs 0
  let offset := size BitwiseChip.Inputs
  let readerInput := BitwiseChip.aluTypeReaderInput input offset
  refine .intro (offset + 16) readerInput (BitwiseChip.aluTypeReader_mem input offset) ?_
  intro _generation env _constraints
  constructor <;>
    simp only [input, offset, readerInput, BitwiseChip.aluTypeReaderInput, BitwiseChip.circuit,
      BitwiseChip.rowView, Circuits.Types.ALUTypeReader.toAdapterView, circuit_norm]

theorem bitwiseChip_viewClockBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = bitwiseChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  descriptorSubst bitwiseChipDescriptor (p := p)
  exact viewClockBounds_of_cpuStateContract (BitwiseChip.circuit (p := p)) BitwiseChip.generation BitwiseChip.rowView
    BitwiseChip.cpuStateTimeContract data physical guarantees real

theorem bitwiseChip_activeTimestampBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = bitwiseChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ALUTypeTimestampBounds (decoded.toChipRow data).view := by
  descriptorSubst bitwiseChipDescriptor (p := p)
  exact aluTypeTimestampBounds_of_contract BitwiseChip.circuit BitwiseChip.generation BitwiseChip.rowView
    BitwiseChip.aluTypeTimestampContract data physical constraints guarantees real

/-- The committed decode supplies Bitwise's register/immediate selector bit. -/
theorem bitwiseChip_immBinary {program : GuestProgram}
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (decode : decodedInROM program (programAccess (decoded.toChipRow data).view).toRow) :
    (decoded.toChipRow data).view.adapter.imm_c = 0 ∨
      (decoded.toChipRow data).view.adapter.imm_c = 1 := by
  simpa only [programAccess, ProgramAccess.toRow] using decode.immediate_flags_binary.2

/-- Descriptor-level form of Bitwise's physical immediate-consistency binding. -/
theorem bitwiseChip_opCBinding_of_constraints (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = bitwiseChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (immediate : (decoded.toChipRow data).view.adapter.imm_c = 1) :
    (decoded.toChipRow data).view.adapter.op_c_memory.prev_value =
      (decoded.toChipRow data).view.adapter.op_c := by
  descriptorSubst bitwiseChipDescriptor (p := p)
  exact BitwiseChip.rowViewOpCBinding_of_constraints
    (Environment.fromArray physical data) constraints immediate

end Bitwise

section Lt

variable [Fact (2 ^ 25 < p)]

omit [Fact (2 ^ 25 < p)] in
/-- The immediate-capable Lt descriptor in the supported Core registry. -/
@[expose] def ltChipDescriptor : SupportedChip p :=
  ⟨.lt, LtChip.kind, LtChip.circuit, LtChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
@[expose] noncomputable def ltViewOf (env : Environment (ZMod p)) : Trace.RowView (ZMod p) :=
  LtChip.physicalView env

theorem ltViewOf_decodeRow (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    ((ltChipDescriptor (p := p)).decodeRow data physical).view =
      ltViewOf (Environment.fromArray physical data) := rfl

omit [Fact (2 ^ 25 < p)] in
private theorem ltChipDescriptor_table :
    (ltChipDescriptor (p := p)).table =
      (LtChip.component (p := p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem ltViewOf_state (env : Environment (ZMod p)) :
    (ltViewOf env).state =
      (Eval.eval env (varFromOffset (F := ZMod p) LtChip.Inputs 0)).state := by
  aluViewState LtChip.Inputs, LtChip.component, LtChip.inputOutputState,
    ltViewOf, LtChip.physicalView, LtChip.rowView

omit [Fact (2 ^ 25 < p)] in
theorem ltViewOf_adapter (env : Environment (ZMod p)) :
    (ltViewOf env).adapter =
      (Eval.eval env (varFromOffset (F := ZMod p) LtChip.Inputs 0)).adapter.toAdapterView := by
  aluViewAdapter LtChip.Inputs, LtChip.component, LtChip.inputOutputAdapter,
    ltViewOf, LtChip.physicalView, LtChip.rowView

omit [Fact (2 ^ 25 < p)] in
private theorem ltViewOf_isReal (env : Environment (ZMod p)) :
    (ltViewOf env).is_real =
      (Eval.eval env (varFromOffset (F := ZMod p) LtChip.Inputs 0)).is_real :=
  LtChip.physicalView_isReal env

omit [Fact (2 ^ 25 < p)] in
private theorem ltViewOf_rdWrite (env : Environment (ZMod p)) :
    (ltViewOf env).rdWrite =
      Eval.eval env
        (#v[var { index := size LtChip.Inputs }, 0, 0, 0] :
          Word (Expression (ZMod p))) := by
  let input : Var LtChip.Inputs (ZMod p) := varFromOffset LtChip.Inputs 0
  let offset := size LtChip.Inputs
  have outputEq : Eval.eval env ((LtChip.circuit (p := p)).output input offset) =
      LtChip.physicalCols env := rfl
  simp only [ltViewOf, LtChip.physicalView, LtChip.rowView, LtChip.resultWord]
  rw [← outputEq]
  change LtChip.resultWord
    (Eval.eval env ((LtChip.elaborated (p := p)).output input offset)) = _
  rw [LtChip.directOutput_eq, LtChip.eval_columns]
  apply Vector.ext; intro i hi
  interval_cases i <;> simp only [offset, LtChip.resultWord, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
/-- Lt's completed exposed Memory list evaluates to the canonical conditional six-pack. -/
theorem ltChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    (LtChip.component (p := p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (aluViewMemoryInteractions (ltViewOf env)).map TypedInteraction.raw := by
  memoryValuesPreamble LtChip.Inputs, LtChip.main, LtChip.interactionsWith_memory_eq
  simp only [LtChip.exposedMemoryInteractions, aluViewMemoryInteractions, List.map_cons,
    List.map_nil, TypedInteraction.pulledIfValue_raw, TypedInteraction.pushedIfValue_raw,
    Channel.eval_pulledIf, Channel.eval_pushedIf, eval_registerMemoryMessage]
  simp only [rtypePriorMessage, rtypeReadBackMessage, rtypeWriteMessage,
    ltViewOf_state, ltViewOf_adapter, ltViewOf_isReal, ltViewOf_rdWrite,
    Circuits.Types.ALUTypeReader.toAdapterView, circuit_norm]

/-- Lift Lt's evaluated conditional six-pack to the typed decoded-row boundary. -/
theorem ltChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = ltChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      aluViewMemoryInteractions (decoded.toChipRow data).view := by
  descriptorSubst ltChipDescriptor (p := p)
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [DecodedInstructionRow.interactionsWith_raw]
  simpa only [DecodedInstructionRow.environment, DecodedInstructionRow.toChipRow,
    ltViewOf_decodeRow, ltChipDescriptor_table] using
    ltChip_memoryInteractionValues_eq (Environment.fromArray physical data)

/-- Lt instantiates the canonical immediate-capable ALU Memory shape. -/
theorem ltChip_aluTypeMemoryInteractionShape :
    ALUTypeMemoryInteractionShape (ltChipDescriptor (p := p)) :=
  ltChip_typedMemoryInteractions_eq

omit [Fact (2 ^ 25 < p)] in
/-- Lt's retained reader through the scalar ALU timestamp contract. -/
theorem LtChip.aluTypeTimestampContract :
    CircuitALUTypeTimestampContract (p := p) (LtChip.circuit (p := p)) LtChip.rowView := by
  let input : Var LtChip.Inputs (ZMod p) := varFromOffset LtChip.Inputs 0
  let offset := size LtChip.Inputs
  let readerInput := LtChip.aluTypeReaderInput input offset
  refine .intro (offset + 10) readerInput (LtChip.aluTypeReader_mem input offset) ?_
  intro _generation env _constraints
  constructor <;>
    simp only [input, offset, readerInput, LtChip.aluTypeReaderInput, LtChip.circuit,
      LtChip.rowView, Circuits.Types.ALUTypeReader.toAdapterView, circuit_norm]

theorem ltChip_viewClockBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = ltChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  descriptorSubst ltChipDescriptor (p := p)
  exact viewClockBounds_of_cpuStateContract (LtChip.circuit (p := p)) LtChip.generation LtChip.rowView
    LtChip.cpuStateTimeContract data physical guarantees real

theorem ltChip_activeTimestampBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = ltChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ALUTypeTimestampBounds (decoded.toChipRow data).view := by
  descriptorSubst ltChipDescriptor (p := p)
  exact aluTypeTimestampBounds_of_contract LtChip.circuit LtChip.generation LtChip.rowView
    LtChip.aluTypeTimestampContract data physical constraints guarantees real

/-- The committed decode supplies Lt's register/immediate selector bit. -/
theorem ltChip_immBinary {program : GuestProgram}
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (decode : decodedInROM program (programAccess (decoded.toChipRow data).view).toRow) :
    (decoded.toChipRow data).view.adapter.imm_c = 0 ∨
      (decoded.toChipRow data).view.adapter.imm_c = 1 := by
  simpa only [programAccess, ProgramAccess.toRow] using decode.immediate_flags_binary.2

/-- On Lt's immediate form, the committed operand is a canonical 64-bit word. -/
theorem ltChip_immediate_isU64 {program : GuestProgram}
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (decode : decodedInROM program (programAccess (decoded.toChipRow data).view).toRow)
    (immediate : (decoded.toChipRow data).view.adapter.imm_c = 1) :
    Word.isU64 (decoded.toChipRow data).view.adapter.op_c :=
  decode.immediate_words_isU64.2 (by
    simpa only [programAccess, ProgramAccess.toRow] using immediate)

/-- Descriptor-level form of Lt's physical immediate-consistency binding. -/
theorem ltChip_opCBinding_of_constraints (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = ltChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (immediate : (decoded.toChipRow data).view.adapter.imm_c = 1) :
    (decoded.toChipRow data).view.adapter.op_c_memory.prev_value =
      (decoded.toChipRow data).view.adapter.op_c := by
  descriptorSubst ltChipDescriptor (p := p)
  exact LtChip.rowViewOpCBinding_of_constraints
    (Environment.fromArray physical data) constraints immediate

end Lt

section ShiftLeft

variable [Fact (2 ^ 25 < p)]

omit [Fact (2 ^ 25 < p)] in
/-- The immediate-capable ShiftLeft descriptor in the supported Core registry. -/
@[expose] def shiftLeftChipDescriptor : SupportedChip p :=
  ⟨.shiftLeft, ShiftLeftChip.kind, ShiftLeftChip.circuit, ShiftLeftChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
@[expose] noncomputable def shiftLeftViewOf (env : Environment (ZMod p)) : Trace.RowView (ZMod p) :=
  ShiftLeftChip.physicalView env

theorem shiftLeftViewOf_decodeRow (data : ProverData (ZMod p))
    (physical : Array (ZMod p)) :
    ((shiftLeftChipDescriptor (p := p)).decodeRow data physical).view =
      shiftLeftViewOf (Environment.fromArray physical data) := rfl

omit [Fact (2 ^ 25 < p)] in
private theorem shiftLeftChipDescriptor_table :
    (shiftLeftChipDescriptor (p := p)).table =
      (ShiftLeftChip.component (p := p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem shiftLeftViewOf_state (env : Environment (ZMod p)) :
    (shiftLeftViewOf env).state =
      (Eval.eval env
        (varFromOffset (F := ZMod p) ShiftLeftChip.Inputs 0)).state := by
  aluViewState ShiftLeftChip.Inputs, ShiftLeftChip.component, ShiftLeftChip.inputOutputState,
    shiftLeftViewOf, ShiftLeftChip.physicalView, ShiftLeftChip.rowView

omit [Fact (2 ^ 25 < p)] in
theorem shiftLeftViewOf_adapter (env : Environment (ZMod p)) :
    (shiftLeftViewOf env).adapter =
      (Eval.eval env
        (varFromOffset (F := ZMod p) ShiftLeftChip.Inputs 0)).adapter.toAdapterView := by
  aluViewAdapter ShiftLeftChip.Inputs, ShiftLeftChip.component, ShiftLeftChip.inputOutputAdapter,
    shiftLeftViewOf, ShiftLeftChip.physicalView, ShiftLeftChip.rowView

omit [Fact (2 ^ 25 < p)] in
private theorem shiftLeftViewOf_isReal (env : Environment (ZMod p)) :
    (shiftLeftViewOf env).is_real =
      (Eval.eval env
        (varFromOffset (F := ZMod p) ShiftLeftChip.Inputs 0)).is_real :=
  ShiftLeftChip.physicalView_isReal env

omit [Fact (2 ^ 25 < p)] in
private theorem shiftLeftViewOf_rdWrite (env : Environment (ZMod p)) :
    (shiftLeftViewOf env).rdWrite =
      Eval.eval env
        (#v[var { index := size ShiftLeftChip.Inputs },
            var { index := size ShiftLeftChip.Inputs + 1 },
            var { index := size ShiftLeftChip.Inputs + 2 },
            var { index := size ShiftLeftChip.Inputs + 3 }] :
          Word (Expression (ZMod p))) := by
  let input : Var ShiftLeftChip.Inputs (ZMod p) :=
    varFromOffset ShiftLeftChip.Inputs 0
  let offset := size ShiftLeftChip.Inputs
  have outputEq : Eval.eval env ((ShiftLeftChip.circuit (p := p)).output input offset) =
      ShiftLeftChip.physicalCols env := rfl
  simp only [shiftLeftViewOf, ShiftLeftChip.physicalView, ShiftLeftChip.rowView]
  rw [← outputEq]
  change
    (Eval.eval env ((ShiftLeftChip.elaborated (p := p)).output input offset)).a = _
  rw [ShiftLeftChip.directOutput_eq, ShiftLeftChip.eval_columns]
  apply Vector.ext; intro i hi
  interval_cases i <;> simp only [offset, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
/-- ShiftLeft's activity is the sum of its explicit opcode selectors. -/
theorem shiftLeftGate_eval_eq_isReal (env : Environment (ZMod p)) :
    Expression.eval env (ShiftLeftChip.exposedGate (p := p)
      (varFromOffset ShiftLeftChip.Inputs 0)) = (shiftLeftViewOf env).is_real := by
  rw [shiftLeftViewOf_isReal, ShiftLeftChip.eval_inputIsReal]
  rfl

omit [Fact (2 ^ 25 < p)] in
/-- ShiftLeft's completed Memory list has the canonical ALU shape. -/
theorem shiftLeftChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    (ShiftLeftChip.component (p := p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (aluViewMemoryInteractions (shiftLeftViewOf env)).map TypedInteraction.raw := by
  memoryValuesPreamble ShiftLeftChip.Inputs, ShiftLeftChip.main,
    ShiftLeftChip.interactionsWith_main_memory_eq
  simp only [ShiftLeftChip.exposedMemoryInteractions, aluViewMemoryInteractions, List.map_cons,
    List.map_nil, TypedInteraction.pulledIfValue_raw, TypedInteraction.pushedIfValue_raw,
    Channel.eval_pulledIf, Channel.eval_pushedIf, eval_registerMemoryMessage]
  simp only [CircuitType.eval_expr, eval_sub]
  rw [shiftLeftGate_eval_eq_isReal env]
  simp only [rtypePriorMessage, rtypeReadBackMessage, rtypeWriteMessage,
    shiftLeftViewOf_state, shiftLeftViewOf_adapter, shiftLeftViewOf_isReal,
    shiftLeftViewOf_rdWrite, Circuits.Types.ALUTypeReader.toAdapterView, circuit_norm]
  rfl

/-- Lift ShiftLeft's six memory interactions to the typed decoded-row boundary. -/
theorem shiftLeftChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = shiftLeftChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      aluViewMemoryInteractions (decoded.toChipRow data).view := by
  descriptorSubst shiftLeftChipDescriptor (p := p)
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [DecodedInstructionRow.interactionsWith_raw]
  simpa only [DecodedInstructionRow.environment, DecodedInstructionRow.toChipRow,
    shiftLeftViewOf_decodeRow, shiftLeftChipDescriptor_table] using
    shiftLeftChip_memoryInteractionValues_eq (Environment.fromArray physical data)

/-- ShiftLeft instantiates the canonical immediate-capable ALU Memory shape. -/
theorem shiftLeftChip_aluTypeMemoryInteractionShape :
    ALUTypeMemoryInteractionShape (shiftLeftChipDescriptor (p := p)) :=
  shiftLeftChip_typedMemoryInteractions_eq

omit [Fact (2 ^ 25 < p)] in
/-- ShiftLeft's ALU reader supplies the scalar timestamp contract. -/
theorem ShiftLeftChip.aluTypeTimestampContract :
    CircuitALUTypeTimestampContract (p := p) (ShiftLeftChip.circuit (p := p))
      ShiftLeftChip.rowView := by
  let input : Var ShiftLeftChip.Inputs (ZMod p) :=
    varFromOffset ShiftLeftChip.Inputs 0
  let offset := size ShiftLeftChip.Inputs
  let readerInput := ShiftLeftChip.aluReaderInput input offset
  refine .intro (offset + 31) readerInput
    (ShiftLeftChip.aluReader_mem_subcircuits input offset) ?_
  intro _generation env _
  have inputEq : Eval.eval env input =
      (ShiftLeftChip.component (p := p)).rowInput env :=
    eval_varFromOffset_valueFromOffset ShiftLeftChip.Inputs 0 env
  have outputEq : Eval.eval env
      ((ShiftLeftChip.circuit (p := p)).output input offset) =
      (ShiftLeftChip.component (p := p)).rowOutput env := rfl
  have viewEq :
      ShiftLeftChip.rowView (Eval.eval env input)
          (Eval.eval env ((ShiftLeftChip.circuit (p := p)).output input offset)) =
        shiftLeftViewOf env := by
    rw [inputEq, outputEq]
    rfl
  rw [viewEq]
  constructor <;>
    simp only [input, offset, readerInput, ShiftLeftChip.aluReaderInput,
      shiftLeftViewOf_state, shiftLeftViewOf_adapter,
      Circuits.Types.ALUTypeReader.toAdapterView, circuit_norm]
  simpa only [ShiftLeftChip.exposedGate, Expression.eval, circuit_norm] using
    shiftLeftGate_eval_eq_isReal env

theorem shiftLeftChip_viewClockBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = shiftLeftChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  descriptorSubst shiftLeftChipDescriptor (p := p)
  exact viewClockBounds_of_cpuStateContract
    (ShiftLeftChip.circuit (p := p)) ShiftLeftChip.generation ShiftLeftChip.rowView
    ShiftLeftChip.cpuStateTimeContract data physical guarantees real

theorem shiftLeftChip_activeTimestampBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = shiftLeftChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ALUTypeTimestampBounds (decoded.toChipRow data).view := by
  descriptorSubst shiftLeftChipDescriptor (p := p)
  exact aluTypeTimestampBounds_of_contract ShiftLeftChip.circuit ShiftLeftChip.generation ShiftLeftChip.rowView
    ShiftLeftChip.aluTypeTimestampContract data physical constraints guarantees real

/-- The committed decode supplies ShiftLeft's register/immediate selector bit. -/
theorem shiftLeftChip_immBinary {program : GuestProgram}
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (decode : decodedInROM program (programAccess (decoded.toChipRow data).view).toRow) :
    (decoded.toChipRow data).view.adapter.imm_c = 0 ∨
      (decoded.toChipRow data).view.adapter.imm_c = 1 := by
  simpa only [programAccess, ProgramAccess.toRow] using decode.immediate_flags_binary.2

/-- On ShiftLeft's immediate form, the committed operand is a canonical 64-bit word. -/
theorem shiftLeftChip_immediate_isU64 {program : GuestProgram}
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (decode : decodedInROM program (programAccess (decoded.toChipRow data).view).toRow)
    (immediate : (decoded.toChipRow data).view.adapter.imm_c = 1) :
    Word.isU64 (decoded.toChipRow data).view.adapter.op_c :=
  decode.immediate_words_isU64.2 (by
    simpa only [programAccess, ProgramAccess.toRow] using immediate)

/-- Descriptor-level form of ShiftLeft's physical immediate-consistency binding. -/
theorem shiftLeftChip_opCBinding_of_constraints (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = shiftLeftChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (immediate : (decoded.toChipRow data).view.adapter.imm_c = 1) :
    (decoded.toChipRow data).view.adapter.op_c_memory.prev_value =
      (decoded.toChipRow data).view.adapter.op_c := by
  descriptorSubst shiftLeftChipDescriptor (p := p)
  exact ShiftLeftChip.rowViewOpCBinding_of_constraints
    (Environment.fromArray physical data) constraints immediate

end ShiftLeft

section ShiftRight

variable [Fact (2 ^ 25 < p)]

omit [Fact (2 ^ 25 < p)] in
/-- The immediate-capable ShiftRight descriptor in the supported Core registry. -/
@[expose] def shiftRightChipDescriptor : SupportedChip p :=
  ⟨.shiftRight, ShiftRightChip.kind, ShiftRightChip.circuit, ShiftRightChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
@[expose] noncomputable def shiftRightViewOf (env : Environment (ZMod p)) : Trace.RowView (ZMod p) :=
  ShiftRightChip.physicalView env

theorem shiftRightViewOf_decodeRow (data : ProverData (ZMod p))
    (physical : Array (ZMod p)) :
    ((shiftRightChipDescriptor (p := p)).decodeRow data physical).view =
      shiftRightViewOf (Environment.fromArray physical data) := rfl

omit [Fact (2 ^ 25 < p)] in
private theorem shiftRightChipDescriptor_table :
    (shiftRightChipDescriptor (p := p)).table =
      (ShiftRightChip.component (p := p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem shiftRightViewOf_state (env : Environment (ZMod p)) :
    (shiftRightViewOf env).state =
      (Eval.eval env
        (varFromOffset (F := ZMod p) ShiftRightChip.Inputs 0)).state := by
  aluViewState ShiftRightChip.Inputs, ShiftRightChip.component, ShiftRightChip.inputOutputState,
    shiftRightViewOf, ShiftRightChip.physicalView, ShiftRightChip.rowView

omit [Fact (2 ^ 25 < p)] in
theorem shiftRightViewOf_adapter (env : Environment (ZMod p)) :
    (shiftRightViewOf env).adapter =
      (Eval.eval env
        (varFromOffset (F := ZMod p) ShiftRightChip.Inputs 0)).adapter.toAdapterView := by
  aluViewAdapter ShiftRightChip.Inputs, ShiftRightChip.component, ShiftRightChip.inputOutputAdapter,
    shiftRightViewOf, ShiftRightChip.physicalView, ShiftRightChip.rowView

omit [Fact (2 ^ 25 < p)] in
private theorem shiftRightViewOf_isReal (env : Environment (ZMod p)) :
    (shiftRightViewOf env).is_real =
      (Eval.eval env
        (varFromOffset (F := ZMod p) ShiftRightChip.Inputs 0)).is_real :=
  ShiftRightChip.physicalView_isReal env

omit [Fact (2 ^ 25 < p)] in
private theorem shiftRightViewOf_rdWrite (env : Environment (ZMod p)) :
    (shiftRightViewOf env).rdWrite =
      Eval.eval env
        (#v[var { index := size ShiftRightChip.Inputs },
            var { index := size ShiftRightChip.Inputs + 1 },
            var { index := size ShiftRightChip.Inputs + 2 },
            var { index := size ShiftRightChip.Inputs + 3 }] :
          Word (Expression (ZMod p))) := by
  let input : Var ShiftRightChip.Inputs (ZMod p) :=
    varFromOffset ShiftRightChip.Inputs 0
  let offset := size ShiftRightChip.Inputs
  have outputEq : Eval.eval env ((ShiftRightChip.circuit (p := p)).output input offset) =
      ShiftRightChip.physicalCols env := rfl
  simp only [shiftRightViewOf, ShiftRightChip.physicalView, ShiftRightChip.rowView]
  rw [← outputEq]
  change
    (Eval.eval env ((ShiftRightChip.elaborated (p := p)).output input offset)).a = _
  rw [ShiftRightChip.directOutput_eq, ShiftRightChip.eval_columns]
  apply Vector.ext; intro i hi
  interval_cases i <;> simp only [offset, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
/-- ShiftRight's activity is the sum of its explicit opcode selectors. -/
theorem shiftRightGate_eval_eq_isReal (env : Environment (ZMod p)) :
    Expression.eval env (varFromOffset (F := ZMod p) ShiftRightChip.Inputs 0).is_real = (shiftRightViewOf env).is_real := by
  rw [shiftRightViewOf_isReal, ShiftRightChip.eval_inputIsReal]

omit [Fact (2 ^ 25 < p)] in
/-- ShiftRight's completed Memory list has the canonical ALU shape. -/
theorem shiftRightChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    (ShiftRightChip.component (p := p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (aluViewMemoryInteractions (shiftRightViewOf env)).map TypedInteraction.raw := by
  memoryValuesPreamble ShiftRightChip.Inputs, ShiftRightChip.main,
    ShiftRightChip.interactionsWith_main_memory_eq
  simp only [ShiftRightChip.exposedMemoryInteractions, aluViewMemoryInteractions, List.map_cons,
    List.map_nil, TypedInteraction.pulledIfValue_raw, TypedInteraction.pushedIfValue_raw,
    Channel.eval_pulledIf, Channel.eval_pushedIf, eval_registerMemoryMessage]
  simp only [CircuitType.eval_expr, eval_sub]
  rw [shiftRightGate_eval_eq_isReal env]
  simp only [rtypePriorMessage, rtypeReadBackMessage, rtypeWriteMessage,
    shiftRightViewOf_state, shiftRightViewOf_adapter, shiftRightViewOf_isReal,
    shiftRightViewOf_rdWrite, Circuits.Types.ALUTypeReader.toAdapterView, circuit_norm]
  rfl

/-- Lift ShiftRight's six memory interactions to the typed decoded-row boundary. -/
theorem shiftRightChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = shiftRightChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      aluViewMemoryInteractions (decoded.toChipRow data).view := by
  descriptorSubst shiftRightChipDescriptor (p := p)
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [DecodedInstructionRow.interactionsWith_raw]
  simpa only [DecodedInstructionRow.environment, DecodedInstructionRow.toChipRow,
    shiftRightViewOf_decodeRow, shiftRightChipDescriptor_table] using
    shiftRightChip_memoryInteractionValues_eq (Environment.fromArray physical data)

/-- ShiftRight instantiates the canonical immediate-capable ALU Memory shape. -/
theorem shiftRightChip_aluTypeMemoryInteractionShape :
    ALUTypeMemoryInteractionShape (shiftRightChipDescriptor (p := p)) :=
  shiftRightChip_typedMemoryInteractions_eq

omit [Fact (2 ^ 25 < p)] in
/-- ShiftRight's retained reader through the scalar timestamp contract. -/
theorem ShiftRightChip.aluTypeTimestampContract :
    CircuitALUTypeTimestampContract (p := p) (ShiftRightChip.circuit (p := p))
      ShiftRightChip.rowView := by
  let input : Var ShiftRightChip.Inputs (ZMod p) :=
    varFromOffset ShiftRightChip.Inputs 0
  let offset := size ShiftRightChip.Inputs
  let readerInput := ShiftRightChip.aluReaderInput input offset
  refine .intro (offset + 33) readerInput
    (ShiftRightChip.aluReader_mem_subcircuits input offset) ?_
  intro _generation env _constraints
  constructor <;>
    simp only [input, offset, readerInput, ShiftRightChip.aluReaderInput,
      ShiftRightChip.circuit, ShiftRightChip.rowView,
      Circuits.Types.ALUTypeReader.toAdapterView, circuit_norm]

theorem shiftRightChip_viewClockBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = shiftRightChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  descriptorSubst shiftRightChipDescriptor (p := p)
  exact viewClockBounds_of_cpuStateContract
    (ShiftRightChip.circuit (p := p)) ShiftRightChip.generation ShiftRightChip.rowView
    ShiftRightChip.cpuStateTimeContract data physical guarantees real

theorem shiftRightChip_activeTimestampBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = shiftRightChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ALUTypeTimestampBounds (decoded.toChipRow data).view := by
  descriptorSubst shiftRightChipDescriptor (p := p)
  exact aluTypeTimestampBounds_of_contract ShiftRightChip.circuit ShiftRightChip.generation ShiftRightChip.rowView
    ShiftRightChip.aluTypeTimestampContract data physical constraints guarantees real

/-- The committed decode supplies ShiftRight's register/immediate selector bit. -/
theorem shiftRightChip_immBinary {program : GuestProgram}
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (decode : decodedInROM program (programAccess (decoded.toChipRow data).view).toRow) :
    (decoded.toChipRow data).view.adapter.imm_c = 0 ∨
      (decoded.toChipRow data).view.adapter.imm_c = 1 := by
  simpa only [programAccess, ProgramAccess.toRow] using decode.immediate_flags_binary.2

/-- On ShiftRight's immediate form, the committed operand is a canonical 64-bit word. -/
theorem shiftRightChip_immediate_isU64 {program : GuestProgram}
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (decode : decodedInROM program (programAccess (decoded.toChipRow data).view).toRow)
    (immediate : (decoded.toChipRow data).view.adapter.imm_c = 1) :
    Word.isU64 (decoded.toChipRow data).view.adapter.op_c :=
  decode.immediate_words_isU64.2 (by
    simpa only [programAccess, ProgramAccess.toRow] using immediate)

/-- Descriptor-level form of ShiftRight's physical immediate-consistency binding. -/
theorem shiftRightChip_opCBinding_of_constraints (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = shiftRightChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (immediate : (decoded.toChipRow data).view.adapter.imm_c = 1) :
    (decoded.toChipRow data).view.adapter.op_c_memory.prev_value =
      (decoded.toChipRow data).view.adapter.op_c := by
  descriptorSubst shiftRightChipDescriptor (p := p)
  exact ShiftRightChip.rowViewOpCBinding_of_constraints
    (Environment.fromArray physical data) constraints immediate

end ShiftRight

section AluX0

variable [Fact (2 ^ 25 < p)]

omit [Fact (2 ^ 25 < p)] in
/-- AluX0's descriptor in the supported Core registry. -/
@[expose] def aluX0ChipDescriptor : SupportedChip p :=
  ⟨.aluX0, AluX0Chip.kind, AluX0Chip.circuit, AluX0Chip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
@[expose] noncomputable def aluX0ViewOf (env : Environment (ZMod p)) :
    Trace.RowView (ZMod p) :=
  AluX0Chip.physicalView env

theorem aluX0ViewOf_decodeRow (data : ProverData (ZMod p))
    (physical : Array (ZMod p)) :
    ((aluX0ChipDescriptor (p := p)).decodeRow data physical).view =
      aluX0ViewOf (Environment.fromArray physical data) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem aluX0ChipDescriptor_table :
    (aluX0ChipDescriptor (p := p)).table =
      (AluX0Chip.component (p := p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem aluX0ViewOf_state (env : Environment (ZMod p)) :
    (aluX0ViewOf env).state =
      (Eval.eval env
        (varFromOffset (F := ZMod p) AluX0Chip.Inputs 0)).state := by
  rw [aluX0ViewOf, AluX0Chip.physicalView, AluX0Chip.physicalCols_eq]
  rfl

omit [Fact (2 ^ 25 < p)] in
theorem aluX0ViewOf_adapter (env : Environment (ZMod p)) :
    (aluX0ViewOf env).adapter =
      (Eval.eval env
        (varFromOffset (F := ZMod p) AluX0Chip.Inputs 0)).adapter.toAdapterView := by
  rw [aluX0ViewOf, AluX0Chip.physicalView, AluX0Chip.physicalCols_eq]
  rfl

omit [Fact (2 ^ 25 < p)] in
/-- AluX0's view opcode is the threaded input opcode.  Naming this cheap projection keeps
readiness proofs from asking unification to unfold the completed circuit merely to compare the
identical input/output opcode fields. -/
theorem aluX0ViewOf_opcode (env : Environment (ZMod p)) :
    (aluX0ViewOf env).opcode =
      (Eval.eval env
        (varFromOffset (F := ZMod p) AluX0Chip.Inputs 0)).opcode := by
  rw [aluX0ViewOf, AluX0Chip.physicalView, AluX0Chip.physicalCols_eq]
  rfl

omit [Fact (2 ^ 25 < p)] in
theorem aluX0ViewOf_isReal (env : Environment (ZMod p)) :
    (aluX0ViewOf env).is_real =
      (Eval.eval env
        (varFromOffset (F := ZMod p) AluX0Chip.Inputs 0)).is_real := by
  exact congrArg (fun input : AluX0Chip.Inputs (ZMod p) => input.is_real)
    (eval_varFromOffset_valueFromOffset AluX0Chip.Inputs 0 env).symm

omit [Fact (2 ^ 25 < p)] [Fact (2 ^ 17 < p)] in
private theorem immutableAlu_constraintsHold_append
    (env : Environment (ZMod p)) (left right : Operations (ZMod p)) :
    (left ++ right).ConstraintsHold env ↔
      left.ConstraintsHold env ∧ right.ConstraintsHold env := by
  simp only [Operations.ConstraintsHold, Operations.constraints_append,
    Operations.lookups_append, List.forall_mem_append]
  tauto

omit [Fact (2 ^ 25 < p)] [Fact (2 ^ 17 < p)] in
private theorem immutableAlu_equality_of_constraints
    (env : Environment (ZMod p)) (left right : Expression (ZMod p)) (offset : ℕ) :
    Operations.ConstraintsHold env
        [.subcircuit (@FormalAssertion.toSubcircuit (ZMod p) _ (ProvablePair field field)
          ProvablePair.instance (Gadgets.Equality.circuit field) offset (left, right))] →
      env left = env right := by
  intro constraints
  have difference :
      env (toElements (M := field) left)[0] -
        env (toElements (M := field) right)[0] = 0 := by
    simpa [Operations.ConstraintsHold, FormalAssertion.toSubcircuit,
      Gadgets.Equality.main, Gadgets.allZero, Circuit.forEach.operations_eq,
      FlatOperation.constraints, FlatOperation.lookups, eval_sub, circuit_norm] using
      constraints
  have leftEq : env (toElements (M := field) left)[0] = env left := rfl
  have rightEq : env (toElements (M := field) right)[0] = env right := rfl
  rw [leftEq, rightEq, sub_eq_zero] at difference
  exact difference

omit [Fact (2 ^ 25 < p)] in
/-- AluX0's top-level forcing equality pins `op_a_0` high on every active row. -/
theorem AluX0Chip.opA0_eq_one_of_constraints
    (input : Var AluX0Chip.Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p))
    (constraints : Operations.ConstraintsHold env
      ((AluX0Chip.main input).operations offset))
    (real : (Eval.eval env input).is_real = 1) :
    (Eval.eval env input).adapter.op_a_0 = 1 := by
  let left := input.is_real * (input.adapter.op_a_0 - 1)
  let right : Expression (ZMod p) := 0
  simp only [AluX0Chip.main, Circuit.operations, Circuit.bind_def, assertion,
    assertZero, HasAssertEq.assert_eq, Expression.assertEquals, Channel.pullIf,
    Operations.localLength, immutableAlu_constraintsHold_append] at constraints
  obtain ⟨_, _, _, _, equalityConstraints, _⟩ := constraints
  have difference := immutableAlu_equality_of_constraints env left right _ equalityConstraints
  have gate :
      Expression.eval env input.is_real *
        (Expression.eval env input.adapter.op_a_0 - 1) = 0 := by
    simpa only [left, right, Expression.eval, eval_mul, eval_sub] using difference
  have realEval :
      (Eval.eval env input).is_real = Expression.eval env input.is_real := by
    simp only [circuit_norm]
  have opA0Eval :
      (Eval.eval env input).adapter.op_a_0 =
        Expression.eval env input.adapter.op_a_0 := by
    rw [ProvableStruct.Clean.eval_eq_eval]
    exact Readers.ALUTypeReader.eval_opA0 env input.adapter
  rw [← realEval, ← opA0Eval] at gate
  rw [real, one_mul] at gate
  exact sub_eq_zero.mp gate

omit [Fact (2 ^ 25 < p)] in
/-- AluX0's completed exposed Memory list evaluates to the immutable conditional six-pack. -/
theorem aluX0Chip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    (AluX0Chip.component (p := p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (immutableAluViewMemoryInteractions (aluX0ViewOf env)).map
        TypedInteraction.raw := by
  memoryValuesPreamble AluX0Chip.Inputs, AluX0Chip.main, AluX0Chip.interactionsWith_memory_eq
  simp only [AluX0Chip.exposedMemoryInteractions, immutableAluViewMemoryInteractions,
    List.map_cons, List.map_nil, TypedInteraction.pulledIfValue_raw,
    TypedInteraction.pushedIfValue_raw, Channel.eval_pulledIf, Channel.eval_pushedIf,
    eval_registerMemoryMessage]
  simp only [rtypePriorMessage, rtypeReadBackMessage, aluX0ViewOf_state,
    aluX0ViewOf_adapter, aluX0ViewOf_isReal,
    Circuits.Types.ALUTypeReader.toAdapterView, circuit_norm]

/-- Lift AluX0's evaluated Memory list to the typed decoded-row boundary. -/
theorem aluX0Chip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = aluX0ChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      immutableAluViewMemoryInteractions (decoded.toChipRow data).view := by
  descriptorSubst aluX0ChipDescriptor (p := p)
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [DecodedInstructionRow.interactionsWith_raw]
  simpa only [DecodedInstructionRow.environment, DecodedInstructionRow.toChipRow,
    aluX0ViewOf_decodeRow, aluX0ChipDescriptor_table] using
    aluX0Chip_memoryInteractionValues_eq (Environment.fromArray physical data)

/-- AluX0 instantiates the immutable immediate-capable ALU Memory shape. -/
theorem aluX0Chip_immutableALUTypeMemoryInteractionShape :
    ImmutableALUTypeMemoryInteractionShape (aluX0ChipDescriptor (p := p)) where
  interactions := aluX0Chip_typedMemoryInteractions_eq
  imm_b_eq_zero := by
    intro decoded data hchip
    descriptorSubst aluX0ChipDescriptor (p := p)
    rfl

private def AluX0Chip.immutableAluReaderInput
    (input : Var AluX0Chip.Inputs (ZMod p)) :
    Var Readers.ALUTypeReaderImmutable.Inputs (ZMod p) :=
  ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high,
    input.state.clk_0_16 + input.state.clk_16_24 * 65536, input.state.pc,
    input.opcode⟩

omit [Fact (2 ^ 25 < p)] in
/-- AluX0's retained immutable reader through the scalar timestamp contract. -/
theorem AluX0Chip.immutableAluTypeTimestampContract :
    CircuitImmutableALUTypeTimestampContract (p := p)
      (AluX0Chip.circuit (p := p)) AluX0Chip.rowView := by
  let input : Var AluX0Chip.Inputs (ZMod p) :=
    varFromOffset AluX0Chip.Inputs 0
  let offset := size AluX0Chip.Inputs
  let readerInput := AluX0Chip.immutableAluReaderInput input
  refine .intro offset readerInput ?_ ?_
  · simp only [input, offset, readerInput, AluX0Chip.immutableAluReaderInput,
      AluX0Chip.circuit, AluX0Chip.main, Readers.CPUState.circuit,
      Readers.ALUTypeReaderImmutable.circuit, circuit_norm]
  · intro env
    constructor <;>
      simp only [input, readerInput, AluX0Chip.immutableAluReaderInput,
        AluX0Chip.circuit, AluX0Chip.rowView,
        Circuits.Types.ALUTypeReader.toAdapterView, circuit_norm]

theorem aluX0Chip_viewClockBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = aluX0ChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  descriptorSubst aluX0ChipDescriptor (p := p)
  exact viewClockBounds_of_cpuStateContract (AluX0Chip.circuit (p := p)) AluX0Chip.generation
    AluX0Chip.rowView AluX0Chip.cpuStateTimeContract data physical guarantees real

theorem aluX0Chip_activeTimestampBounds (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = aluX0ChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ALUTypeTimestampBounds (decoded.toChipRow data).view := by
  descriptorSubst aluX0ChipDescriptor (p := p)
  exact immutableAluTypeTimestampBounds_of_contract AluX0Chip.circuit AluX0Chip.generation
    AluX0Chip.rowView AluX0Chip.immutableAluTypeTimestampContract
      data physical guarantees real

end AluX0

end SP1Clean.Soundness
