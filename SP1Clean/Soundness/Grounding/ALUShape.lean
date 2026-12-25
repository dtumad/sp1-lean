/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Soundness.Grounding.ITypeChips
public import SP1Clean.Native.Readers.ALUTypeReader
public import SP1Clean.Native.Readers.ALUTypeReaderImmutable

/-! # Canonical immediate-capable ALU grounding

`Addw`, Bitwise, Lt, ShiftLeft, and ShiftRight share SP1's `ALUTypeReader`.  Their source-C
Memory pull/read-back pair is present exactly on the register form (`imm_c = 0`) and absent on the
immediate form (`imm_c = 1`).  This module states that physical shape once and reduces the two cases
to the already-audited R-type and I-type timed wiring.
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

section Shape

variable [Fact (2 ^ 25 < p)]

/-- The exact six physical Memory interactions of an immediate-capable ALU reader.  Zero-gated
source-C entries remain in this physical list; `consumedMessages`/`producedMessages` erase them. -/
@[expose] noncomputable def aluViewMemoryInteractions (view : Trace.RowView (ZMod p)) :
    List (TypedInteraction (memoryChannel (p := p))) :=
  [TypedInteraction.pulledIfValue memoryChannel view.is_real
      (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory),
   TypedInteraction.pulledIfValue memoryChannel view.is_real
      (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory),
   TypedInteraction.pushedIfValue memoryChannel view.is_real
      (rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3),
   TypedInteraction.pulledIfValue memoryChannel (view.is_real - view.adapter.imm_c)
      (rtypePriorMessage view view.adapter.op_c[0] view.adapter.op_c_memory),
   TypedInteraction.pushedIfValue memoryChannel (view.is_real - view.adapter.imm_c)
      (rtypeReadBackMessage view view.adapter.op_c[0] view.adapter.op_c_memory 2),
   TypedInteraction.pushedIfValue memoryChannel view.is_real (rtypeWriteMessage view)]

/-- Descriptor-level physical shape of an immediate-capable ALU chip. -/
@[expose] def ALUTypeMemoryInteractionShape (chip : SupportedChip p) : Prop :=
  ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      decoded.interactionsWith data memoryChannel =
        aluViewMemoryInteractions (decoded.toChipRow data).view

/-- Canonical ALU Memory shape on a constraint-satisfying physical row. Shift chips need this
honest form because upstream gates some accesses by the opcode-flag sum, which the AIR equates to
the independent `is_real` input but which is not definitionally equal on an arbitrary row. -/
@[expose] def ConstrainedALUTypeMemoryInteractionShape (chip : SupportedChip p) : Prop :=
  ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
    decoded.chip.table.operations.ConstraintsHold (decoded.environment data) →
      decoded.interactionsWith data memoryChannel =
        aluViewMemoryInteractions (decoded.toChipRow data).view

/-- The exact physical six-pack of an immutable ALU reader. All three slots are reads; C is gated
off on immediate instructions, while A is read back at `+4` instead of becoming a destination
write. -/
@[expose] noncomputable def immutableAluViewMemoryInteractions (view : Trace.RowView (ZMod p)) :
    List (TypedInteraction (memoryChannel (p := p))) :=
  [TypedInteraction.pulledIfValue memoryChannel view.is_real
      (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory),
   TypedInteraction.pushedIfValue memoryChannel view.is_real
      (rtypeReadBackMessage view view.adapter.op_a view.adapter.op_a_memory 4),
   TypedInteraction.pulledIfValue memoryChannel view.is_real
      (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory),
   TypedInteraction.pushedIfValue memoryChannel view.is_real
      (rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3),
   TypedInteraction.pulledIfValue memoryChannel (view.is_real - view.adapter.imm_c)
      (rtypePriorMessage view view.adapter.op_c[0] view.adapter.op_c_memory),
   TypedInteraction.pushedIfValue memoryChannel (view.is_real - view.adapter.imm_c)
      (rtypeReadBackMessage view view.adapter.op_c[0] view.adapter.op_c_memory 2)]

/-- Descriptor-level structural contract for an immutable immediate-capable ALU reader. -/
structure ImmutableALUTypeMemoryInteractionShape (chip : SupportedChip p) : Prop where
  interactions : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      decoded.interactionsWith data memoryChannel =
        immutableAluViewMemoryInteractions (decoded.toChipRow data).view
  imm_b_eq_zero : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip → (decoded.toChipRow data).view.adapter.imm_b = 0

/-- An unconditional physical six-pack is, in particular, canonical on satisfying rows. -/
theorem ALUTypeMemoryInteractionShape.constrained {chip : SupportedChip p}
    (shape : ALUTypeMemoryInteractionShape chip) :
    ConstrainedALUTypeMemoryInteractionShape chip := by
  intro decoded data hchip _
  exact shape decoded data hchip

/-- Active register-form ALU rows consume destination, B, and C prior records. -/
theorem consumedMemoryMessages_eq_of_aluType_register {chip : SupportedChip p}
    (shape : ConstrainedALUTypeMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1)
    (register : (decoded.toChipRow data).view.adapter.imm_c = 0) :
    decoded.consumedMemoryMessages data =
      [rtypePriorMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_a
          (decoded.toChipRow data).view.adapter.op_a_memory,
       rtypePriorMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_b[0]
          (decoded.toChipRow data).view.adapter.op_b_memory,
       rtypePriorMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_c[0]
          (decoded.toChipRow data).view.adapter.op_c_memory] := by
  unfold DecodedInstructionRow.consumedMemoryMessages
  rw [shape decoded data hchip constraints]
  unfold aluViewMemoryInteractions
  rw [real, register]
  simp only [sub_zero]
  simp [consumedMessages_pull, consumedMessages_push, consumedMessages_nil]

/-- Active register-form ALU rows produce B/C read-backs and the destination write. -/
theorem producedMemoryMessages_eq_of_aluType_register {chip : SupportedChip p}
    (shape : ConstrainedALUTypeMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1)
    (register : (decoded.toChipRow data).view.adapter.imm_c = 0) :
    decoded.producedMemoryMessages data =
      [rtypeReadBackMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_b[0]
          (decoded.toChipRow data).view.adapter.op_b_memory 3,
       rtypeReadBackMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_c[0]
          (decoded.toChipRow data).view.adapter.op_c_memory 2,
       rtypeWriteMessage (decoded.toChipRow data).view] := by
  unfold DecodedInstructionRow.producedMemoryMessages
  rw [shape decoded data hchip constraints]
  unfold aluViewMemoryInteractions
  rw [real, register]
  simp only [sub_zero]
  simp [producedMessages_pull, producedMessages_push, producedMessages_nil]

/-- Active immediate-form ALU rows consume only destination and source-B prior records. -/
theorem consumedMemoryMessages_eq_of_aluType_immediate {chip : SupportedChip p}
    (shape : ConstrainedALUTypeMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1)
    (immediate : (decoded.toChipRow data).view.adapter.imm_c = 1) :
    decoded.consumedMemoryMessages data =
      [rtypePriorMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_a
          (decoded.toChipRow data).view.adapter.op_a_memory,
       rtypePriorMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_b[0]
          (decoded.toChipRow data).view.adapter.op_b_memory] := by
  unfold DecodedInstructionRow.consumedMemoryMessages
  rw [shape decoded data hchip constraints]
  unfold aluViewMemoryInteractions
  rw [real, immediate]
  simp only [sub_self]
  simp [consumedMessages_pull, consumedMessages_push, consumedMessages_nil]

/-- Active immediate-form ALU rows produce B's read-back and the destination write. -/
theorem producedMemoryMessages_eq_of_aluType_immediate {chip : SupportedChip p}
    (shape : ConstrainedALUTypeMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1)
    (immediate : (decoded.toChipRow data).view.adapter.imm_c = 1) :
    decoded.producedMemoryMessages data =
      [rtypeReadBackMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_b[0]
          (decoded.toChipRow data).view.adapter.op_b_memory 3,
       rtypeWriteMessage (decoded.toChipRow data).view] := by
  unfold DecodedInstructionRow.producedMemoryMessages
  rw [shape decoded data hchip constraints]
  unfold aluViewMemoryInteractions
  rw [real, immediate]
  simp only [sub_self]
  simp [producedMessages_pull, producedMessages_push, producedMessages_nil]

/-- An active immutable register-form ALU row consumes all three register priors. -/
theorem consumedMemoryMessages_eq_of_immutableAlu_register {chip : SupportedChip p}
    (shape : ImmutableALUTypeMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (register : (decoded.toChipRow data).view.adapter.imm_c = 0) :
    decoded.consumedMemoryMessages data =
      [rtypePriorMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_a
          (decoded.toChipRow data).view.adapter.op_a_memory,
       rtypePriorMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_b[0]
          (decoded.toChipRow data).view.adapter.op_b_memory,
       rtypePriorMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_c[0]
          (decoded.toChipRow data).view.adapter.op_c_memory] := by
  unfold DecodedInstructionRow.consumedMemoryMessages
  rw [shape.interactions decoded data hchip]
  unfold immutableAluViewMemoryInteractions
  rw [real, register]
  simp only [sub_zero]
  simp [consumedMessages_pull, consumedMessages_push, consumedMessages_nil]

/-- An active immutable register-form ALU row produces three source read-backs. -/
theorem producedMemoryMessages_eq_of_immutableAlu_register {chip : SupportedChip p}
    (shape : ImmutableALUTypeMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (register : (decoded.toChipRow data).view.adapter.imm_c = 0) :
    decoded.producedMemoryMessages data =
      [rtypeReadBackMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_a
          (decoded.toChipRow data).view.adapter.op_a_memory 4,
       rtypeReadBackMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_b[0]
          (decoded.toChipRow data).view.adapter.op_b_memory 3,
       rtypeReadBackMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_c[0]
          (decoded.toChipRow data).view.adapter.op_c_memory 2] := by
  unfold DecodedInstructionRow.producedMemoryMessages
  rw [shape.interactions decoded data hchip]
  unfold immutableAluViewMemoryInteractions
  rw [real, register]
  simp only [sub_zero]
  simp [producedMessages_pull, producedMessages_push, producedMessages_nil]

/-- An active immutable immediate-form ALU row consumes A and B; C is an immediate. -/
theorem consumedMemoryMessages_eq_of_immutableAlu_immediate {chip : SupportedChip p}
    (shape : ImmutableALUTypeMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (immediate : (decoded.toChipRow data).view.adapter.imm_c = 1) :
    decoded.consumedMemoryMessages data =
      [rtypePriorMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_a
          (decoded.toChipRow data).view.adapter.op_a_memory,
       rtypePriorMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_b[0]
          (decoded.toChipRow data).view.adapter.op_b_memory] := by
  unfold DecodedInstructionRow.consumedMemoryMessages
  rw [shape.interactions decoded data hchip]
  unfold immutableAluViewMemoryInteractions
  rw [real, immediate]
  simp only [sub_self]
  simp [consumedMessages_pull, consumedMessages_push, consumedMessages_nil]

/-- An active immutable immediate-form ALU row produces A and B read-backs. -/
theorem producedMemoryMessages_eq_of_immutableAlu_immediate {chip : SupportedChip p}
    (shape : ImmutableALUTypeMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (immediate : (decoded.toChipRow data).view.adapter.imm_c = 1) :
    decoded.producedMemoryMessages data =
      [rtypeReadBackMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_a
          (decoded.toChipRow data).view.adapter.op_a_memory 4,
       rtypeReadBackMessage (decoded.toChipRow data).view
          (decoded.toChipRow data).view.adapter.op_b[0]
          (decoded.toChipRow data).view.adapter.op_b_memory 3] := by
  unfold DecodedInstructionRow.producedMemoryMessages
  rw [shape.interactions decoded data hchip]
  unfold immutableAluViewMemoryInteractions
  rw [real, immediate]
  simp only [sub_self]
  simp [producedMessages_pull, producedMessages_push, producedMessages_nil]

/-- Exact register pulls for both ALU reader modes. -/
theorem registerOperandPullShape_of_aluTypeShape {chip : SupportedChip p}
    (shape : ConstrainedALUTypeMemoryInteractionShape chip) :
    DecodedInstructionRow.RegisterOperandPullShape chip := by
  constructor
  · intro data physical program state
    dsimp only
    intro ready constraints real index immediate indexEq
    let decoded : DecodedInstructionRow p := ⟨chip, physical⟩
    let view := (decoded.toChipRow data).view
    change view.is_real = 1 at real
    let message := rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory
    let pullB := TypedInteraction.pulledIfValue memoryChannel view.is_real message
    have pullBMem : pullB ∈ decoded.interactionsWith data memoryChannel := by
      rw [shape decoded data rfl constraints]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have pullBActive : pullB.raw.Pull := ⟨rfl, real⟩
    refine ⟨message, ?_, ?_, rfl⟩
    · have member := TypedInteraction.message_mem_consumedMessages pullB _ pullBMem pullBActive
      change message ∈ decoded.consumedMemoryMessages data
      unfold DecodedInstructionRow.consumedMemoryMessages
      simpa only [pullB, TypedInteraction.pulledIfValue_message] using member
    · exact Semantics.MemoryMsg.locOf_register message index indexEq rfl rfl
  · intro data physical program state
    dsimp only
    intro ready constraints real index immediate indexEq
    let decoded : DecodedInstructionRow p := ⟨chip, physical⟩
    let view := (decoded.toChipRow data).view
    change view.is_real = 1 at real
    change view.adapter.imm_c = 0 at immediate
    have consumed := consumedMemoryMessages_eq_of_aluType_register shape decoded data rfl
      constraints real immediate
    let message := rtypePriorMessage view view.adapter.op_c[0] view.adapter.op_c_memory
    refine ⟨message, ?_, ?_, rfl⟩
    · change message ∈ decoded.consumedMemoryMessages data
      rw [consumed]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact Semantics.MemoryMsg.locOf_register message index indexEq rfl rfl

/-- Source-B is always range-grounded; source C is range-grounded on the register form. -/
theorem aluTypeOperandWords_isU64_of_shape {chip : SupportedChip p}
    (shape : ConstrainedALUTypeMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1)
    (guarantees : decoded.chip.table.operations.ChannelGuarantees memoryChannel.toRaw
      (decoded.environment data)) :
    Word.isU64 (decoded.toChipRow data).view.adapter.op_b_memory.prev_value ∧
      ((decoded.toChipRow data).view.adapter.imm_c = 0 →
        Word.isU64 (decoded.toChipRow data).view.adapter.op_c_memory.prev_value) := by
  let view := (decoded.toChipRow data).view
  let pullB := TypedInteraction.pulledIfValue memoryChannel view.is_real
    (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory)
  have pullBMem : pullB ∈ decoded.interactionsWith data memoryChannel := by
    rw [shape decoded data hchip constraints]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have pullBActive : pullB.mult = 1 := by
    simp only [pullB, TypedInteraction.pulledIfValue_mult, view, real]
  have bGuarantee := TypedInteraction.guarantee_of_channelGuarantees
    decoded.chip.table.operations memoryChannel (decoded.environment data) pullB pullBMem
    guarantees ⟨rfl, pullBActive⟩
  constructor
  · simpa only [Channels.memoryChannel, pullB, TypedInteraction.pulledIfValue_message,
      MemoryMsg.isU64, rtypePriorMessage] using bGuarantee.1
  · intro register
    let pullC := TypedInteraction.pulledIfValue memoryChannel
      (view.is_real - view.adapter.imm_c)
      (rtypePriorMessage view view.adapter.op_c[0] view.adapter.op_c_memory)
    have pullCMem : pullC ∈ decoded.interactionsWith data memoryChannel := by
      rw [shape decoded data hchip constraints]
      exact List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have pullCActive : pullC.mult = 1 := by
      simp only [pullC, TypedInteraction.pulledIfValue_mult, view, real, register, sub_zero]
    have cGuarantee := TypedInteraction.guarantee_of_channelGuarantees
      decoded.chip.table.operations memoryChannel (decoded.environment data) pullC pullCMem
      guarantees ⟨rfl, pullCActive⟩
    simpa only [Channels.memoryChannel, pullC, TypedInteraction.pulledIfValue_message,
      MemoryMsg.isU64, rtypePriorMessage] using cGuarantee.1

/-- Byte-derived timestamp bounds for an ALU reader.  The C bound is conditional on the register
form because the immediate form gates that reader slot off. -/
@[expose] def ALUTypeTimestampBounds (view : Trace.RowView (ZMod p)) : Prop :=
  ActiveTimestampBounds view.adapter.op_a_memory.access_timestamp.prev_low
      view.adapter.op_a_memory.access_timestamp.diff_low_limb
      (view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 4) ∧
    ActiveTimestampBounds view.adapter.op_b_memory.access_timestamp.prev_low
      view.adapter.op_b_memory.access_timestamp.diff_low_limb
      (view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 3) ∧
    (view.adapter.imm_c = 0 →
      ActiveTimestampBounds view.adapter.op_c_memory.access_timestamp.prev_low
        view.adapter.op_c_memory.access_timestamp.diff_low_limb
        (view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 2))

/-- Scalar binding from the retained ALU reader to its public row view. -/
structure ALUTypeTimestampBinding
    (readerReal readerImm aPrev aDiff bPrev bDiff cPrev cDiff targetA targetB targetC : ZMod p)
    (view : Trace.RowView (ZMod p)) : Prop where
  real_eq : readerReal = view.is_real
  imm_eq : readerImm = view.adapter.imm_c
  aPrev_eq : aPrev = view.adapter.op_a_memory.access_timestamp.prev_low
  aDiff_eq : aDiff = view.adapter.op_a_memory.access_timestamp.diff_low_limb
  bPrev_eq : bPrev = view.adapter.op_b_memory.access_timestamp.prev_low
  bDiff_eq : bDiff = view.adapter.op_b_memory.access_timestamp.diff_low_limb
  cPrev_eq : cPrev = view.adapter.op_c_memory.access_timestamp.prev_low
  cDiff_eq : cDiff = view.adapter.op_c_memory.access_timestamp.diff_low_limb
  targetA_eq : targetA = view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 4
  targetB_eq : targetB = view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 3
  targetC_eq : targetC = view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 2

/-- Locate the retained ALU reader without exposing a completed chip circuit to consumers. -/
inductive CircuitALUTypeTimestampContract {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p)) : Prop where
  | intro (readerOffset : ℕ) (readerInput : Var Readers.ALUTypeReader.Inputs (ZMod p))
      (reader_mem :
        ⟨readerOffset,
          (Readers.ALUTypeReader.circuit (p := p)).toSubcircuit readerOffset readerInput⟩ ∈
          ((circuit.main (varFromOffset (F := ZMod p) Input 0)).operations
            (size Input)).subcircuits)
      (binding : ∀ generation : WitnessGeneration.Generation (ZMod p) Input,
        ∀ env : Environment (ZMod p),
        ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ConstraintsHold env →
        ALUTypeTimestampBinding
          (Expression.eval env readerInput.is_real)
          (Expression.eval env readerInput.cols.imm_c)
          (Expression.eval env readerInput.cols.op_a_memory.access_timestamp.prev_low)
          (Expression.eval env readerInput.cols.op_a_memory.access_timestamp.diff_low_limb)
          (Expression.eval env readerInput.cols.op_b_memory.access_timestamp.prev_low)
          (Expression.eval env readerInput.cols.op_b_memory.access_timestamp.diff_low_limb)
          (Expression.eval env readerInput.cols.op_c_memory.access_timestamp.prev_low)
          (Expression.eval env readerInput.cols.op_c_memory.access_timestamp.diff_low_limb)
          (Expression.eval env (readerInput.clk_low + 4))
          (Expression.eval env (readerInput.clk_low + 3))
          (Expression.eval env (readerInput.clk_low + 2))
          (view (Eval.eval env (varFromOffset (F := ZMod p) Input 0))
            (Eval.eval env
              (circuit.output (varFromOffset (F := ZMod p) Input 0) (size Input))))) :
      CircuitALUTypeTimestampContract circuit view

/-- Finished Byte guarantees specialize a retained ALU reader to its semantic row. -/
theorem aluTypeTimestampBounds_of_contract {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (contract : CircuitALUTypeTimestampContract circuit view)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ConstraintsHold
      (Environment.fromArray physical data))
    (guarantees : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ChannelGuarantees
      byteChannel.toRaw (Environment.fromArray physical data))
    (real : (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
      (Environment.fromArray physical data)) (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
        (Environment.fromArray physical data))).is_real = 1) :
    ALUTypeTimestampBounds (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
      (Environment.fromArray physical data)) (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
        (Environment.fromArray physical data))) := by
  obtain ⟨readerOffset, readerInput, readerMem, binding⟩ := contract
  let component : Component (ZMod p) := { circuit := circuit, Assumptions := (circuit).Assumptions, generation }
  let env := Environment.fromArray physical data
  have rowGuarantees : component.rowOperations.ChannelGuarantees byteChannel.toRaw env :=
    (Component.channelGuarantees_iff env byteChannel.toRaw).mp guarantees
  have readerGuarantees := channelGuarantees_subcircuit_of_mem byteChannel.toRaw env
    component.rowOperations
    ((Readers.ALUTypeReader.circuit (p := p)).toSubcircuit readerOffset readerInput)
    readerMem rowGuarantees
  have inputEq : Eval.eval env (varFromOffset Input 0) = component.rowInput env :=
    eval_varFromOffset_valueFromOffset Input 0 env
  have outputEq : Eval.eval env
      (circuit.output (varFromOffset Input 0) (size Input)) = component.rowOutput env := by
    simp only [component, Component.rowOutput, circuit_norm]
  have bound := binding generation env constraints
  rw [inputEq, outputEq] at bound
  have readerReal : Expression.eval env readerInput.is_real = 1 := bound.real_eq.trans real
  have timestampBounds := Readers.ALUTypeReader.timestampSpecs_of_byteGuarantees readerInput
    readerOffset env readerGuarantees readerReal
  unfold ALUTypeTimestampBounds
  rwa [bound.imm_eq, bound.aPrev_eq, bound.aDiff_eq, bound.bPrev_eq, bound.bDiff_eq,
    bound.cPrev_eq, bound.cDiff_eq, bound.targetA_eq, bound.targetB_eq,
    bound.targetC_eq] at timestampBounds

/-- Locate a retained immutable ALU reader without unfolding the completed parent circuit. -/
inductive CircuitImmutableALUTypeTimestampContract {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p)) : Prop where
  | intro (readerOffset : ℕ)
      (readerInput : Var Readers.ALUTypeReaderImmutable.Inputs (ZMod p))
      (reader_mem :
        ⟨readerOffset,
          (Readers.ALUTypeReaderImmutable.circuit (p := p)).toSubcircuit
            readerOffset readerInput⟩ ∈
          ((circuit.main (varFromOffset (F := ZMod p) Input 0)).operations
            (size Input)).subcircuits)
      (binding : ∀ env : Environment (ZMod p),
        ALUTypeTimestampBinding
          (Expression.eval env readerInput.is_real)
          (Expression.eval env readerInput.cols.imm_c)
          (Expression.eval env readerInput.cols.op_a_memory.access_timestamp.prev_low)
          (Expression.eval env readerInput.cols.op_a_memory.access_timestamp.diff_low_limb)
          (Expression.eval env readerInput.cols.op_b_memory.access_timestamp.prev_low)
          (Expression.eval env readerInput.cols.op_b_memory.access_timestamp.diff_low_limb)
          (Expression.eval env readerInput.cols.op_c_memory.access_timestamp.prev_low)
          (Expression.eval env readerInput.cols.op_c_memory.access_timestamp.diff_low_limb)
          (Expression.eval env (readerInput.clk_low + 4))
          (Expression.eval env (readerInput.clk_low + 3))
          (Expression.eval env (readerInput.clk_low + 2))
          (view (Eval.eval env (varFromOffset (F := ZMod p) Input 0))
            (Eval.eval env
              (circuit.output (varFromOffset (F := ZMod p) Input 0) (size Input))))) :
      CircuitImmutableALUTypeTimestampContract circuit view

/-- Finished Byte guarantees specialize a retained immutable ALU reader to its semantic row. -/
theorem immutableAluTypeTimestampBounds_of_contract {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (contract : CircuitImmutableALUTypeTimestampContract circuit view)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (guarantees : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ChannelGuarantees
      byteChannel.toRaw (Environment.fromArray physical data))
    (real : (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
      (Environment.fromArray physical data)) (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
        (Environment.fromArray physical data))).is_real = 1) :
    ALUTypeTimestampBounds (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
      (Environment.fromArray physical data)) (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
        (Environment.fromArray physical data))) := by
  obtain ⟨readerOffset, readerInput, readerMem, binding⟩ := contract
  let component : Component (ZMod p) := { circuit := circuit, Assumptions := (circuit).Assumptions, generation }
  let env := Environment.fromArray physical data
  have rowGuarantees : component.rowOperations.ChannelGuarantees byteChannel.toRaw env :=
    (Component.channelGuarantees_iff env byteChannel.toRaw).mp guarantees
  have readerGuarantees := channelGuarantees_subcircuit_of_mem byteChannel.toRaw env
    component.rowOperations
    ((Readers.ALUTypeReaderImmutable.circuit (p := p)).toSubcircuit readerOffset readerInput)
    readerMem rowGuarantees
  have inputEq : Eval.eval env (varFromOffset Input 0) = component.rowInput env :=
    eval_varFromOffset_valueFromOffset Input 0 env
  have outputEq : Eval.eval env
      (circuit.output (varFromOffset Input 0) (size Input)) = component.rowOutput env := by
    simp only [component, Component.rowOutput, circuit_norm]
  have bound := binding env
  rw [inputEq, outputEq] at bound
  have readerReal : Expression.eval env readerInput.is_real = 1 :=
    bound.real_eq.trans real
  have timestampBounds :=
    Readers.ALUTypeReaderImmutable.timestampSpecs_of_byteGuarantees readerInput
      readerOffset env readerGuarantees readerReal
  unfold ALUTypeTimestampBounds
  rwa [bound.imm_eq, bound.aPrev_eq, bound.aDiff_eq, bound.bPrev_eq, bound.bDiff_eq,
    bound.cPrev_eq, bound.cDiff_eq, bound.targetA_eq, bound.targetB_eq,
    bound.targetC_eq] at timestampBounds

/-- Conditional ALU wiring: register rows reuse the six-pack, immediate rows the four-pack. -/
theorem rowWiring_aluType_of_shape {chip : SupportedChip p}
    (shape : ConstrainedALUTypeMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1)
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (commit_eq : (decoded.toChipRow data).view.commit = Trace.CommitEffect.regWrite)
    (immBinary : (decoded.toChipRow data).view.adapter.imm_c = 0 ∨
      (decoded.toChipRow data).view.adapter.imm_c = 1)
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32)
    (write_isU64 : Word.isU64 (decoded.toChipRow data).view.rdWrite) :
    RowWiring (decoded.toChipRow data).view (decoded.ordinaryRowFacts data) := by
  rcases immBinary with register | immediate
  · have consumed := consumedMemoryMessages_eq_of_aluType_register shape decoded data hchip
      constraints real register
    have produced := producedMemoryMessages_eq_of_aluType_register shape decoded data hchip
      constraints real register
    exact rowWiring_rtype_of_decoded decoded data bounds commit_eq opa_lt write_isU64 consumed produced
  · have consumed := consumedMemoryMessages_eq_of_aluType_immediate shape decoded data hchip
      constraints real immediate
    have produced := producedMemoryMessages_eq_of_aluType_immediate shape decoded data hchip
      constraints real immediate
    exact rowWiring_itype_of_decoded decoded data bounds commit_eq immediate opa_lt write_isU64
      consumed produced

/-- Conditional aligned carrier for the two ALU reader modes. -/
theorem rowAligned_aluType_of_shape {chip : SupportedChip p}
    (shape : ConstrainedALUTypeMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) (hchip : decoded.chip = chip)
    (constraints : decoded.chip.table.operations.ConstraintsHold (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1)
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (timestamps : ALUTypeTimestampBounds (decoded.toChipRow data).view)
    (immBinary : (decoded.toChipRow data).view.adapter.imm_c = 0 ∨
      (decoded.toChipRow data).view.adapter.imm_c = 1)
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32)
    (opb_lt : (decoded.toChipRow data).view.adapter.op_b[0].val < 32)
    (opc_lt : (decoded.toChipRow data).view.adapter.imm_c = 0 →
      (decoded.toChipRow data).view.adapter.op_c[0].val < 32) :
    ∃ touches : List (Touch p),
      PreservesAddresses touches ∧ AlignsWith (alignedOf (decoded.ordinaryRowFacts data) touches)
          (decoded.ordinaryRowFacts data) ∧
        (∀ tc ∈ touches,
          TouchOK (StateMsg.timeNat (decoded.ordinaryRowFacts data).statePull) tc.1 tc.2) ∧
        (∀ loc : MemLoc, List.IsChain
          (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
          (touches.filter (fun pq => MemoryMsg.locOf pq.2 = loc))) ∧
        (∀ tc ∈ touches, SP1Clean.Channels.MemoryMsg.ClkBound tc.2) ∧
        (∀ tc ∈ touches, SP1Clean.Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
          (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
            MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) := by
  rcases immBinary with register | immediate
  · refine ⟨rtypeTouches (decoded.toChipRow data).view (decoded.ordinaryRowFacts data), .cons rfl (.cons rfl (.cons rfl .nil)), ?_⟩
    have consumed := consumedMemoryMessages_eq_of_aluType_register shape decoded data hchip
      constraints real register
    have produced := producedMemoryMessages_eq_of_aluType_register shape decoded data hchip
      constraints real register
    obtain ⟨timestampA, timestampB, timestampCOf⟩ := timestamps
    have timestampC := timestampCOf register
    have slots : ∀ tc ∈ rtypeTouches (decoded.toChipRow data).view
        (decoded.ordinaryRowFacts data),
        SP1Clean.Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
          (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
            MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2 := by
      intro tc htc hclk _
      simp only [rtypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
      rcases htc with rfl | rfl | rfl
      · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
          _ _ _ _ _ hclk timestampC rfl rfl rfl
      · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
          _ _ _ _ _ hclk timestampB rfl rfl rfl
      · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
          _ _ _ _ _ hclk timestampA rfl rfl rfl
    refine rowAligned_rtype bounds real opa_lt opb_lt (opc_lt register) rfl ?_ ?_ slots
    · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls, consumed]
      rfl
    · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes]
      exact produced
  · refine ⟨itypeTouches (decoded.toChipRow data).view (decoded.ordinaryRowFacts data), .cons rfl (.cons rfl .nil), ?_⟩
    have consumed := consumedMemoryMessages_eq_of_aluType_immediate shape decoded data hchip
      constraints real immediate
    have produced := producedMemoryMessages_eq_of_aluType_immediate shape decoded data hchip
      constraints real immediate
    obtain ⟨timestampA, timestampB, -⟩ := timestamps
    have slots : ∀ tc ∈ itypeTouches (decoded.toChipRow data).view
        (decoded.ordinaryRowFacts data),
        SP1Clean.Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
          (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
            MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2 := by
      intro tc htc hclk _
      simp only [itypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
      rcases htc with rfl | rfl
      · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
          _ _ _ _ _ hclk timestampB rfl rfl rfl
      · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
          _ _ _ _ _ hclk timestampA rfl rfl rfl
    refine rowAligned_itype bounds real opa_lt opb_lt rfl ?_ ?_ slots
    · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls, consumed]
      rfl
    · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes]
      exact produced

end Shape

end SP1Clean.Soundness
