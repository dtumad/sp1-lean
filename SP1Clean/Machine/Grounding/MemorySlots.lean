/-
Authors: Devon Tuma
-/
module

import ToClean.Gadgets.Equality
public import SP1Clean.Soundness.Grounding.MemoryCell
public import SP1Clean.Soundness.Grounding.ITypeChips
import SP1Clean.Soundness.TypedTimeContracts
import ToClean.Circuit.SubcircuitProjection

/-! # Memory slots and the retained RAM contracts

These contracts recover the original RAM cell, its read timestamp, the
aligned address and the register inputs from the physical interactions.
The wiring proofs then place each read and write in the instruction window.
-/

public section

open Clean

open LeanRV64D

namespace SP1Clean.Soundness

open Sail LeanRV64D LeanRV64D.Functions
open Air.Flat Circuit
open SP1Clean.Semantics
open SP1Clean.Soundness.TimedGrounding
open SP1Clean.Channels (StateMsg MemoryMsg memoryChannel byteChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

section MemoryShape

variable [Fact (2 ^ 25 < p)]

/-- The prior aligned RAM-cell record consumed by a generic `MemoryAccess`. -/
@[expose] def ramPriorMessage (access : Trace.RamAccessView (ZMod p)) : MemoryMsg (ZMod p) :=
  ⟨access.prevHigh, access.prevLow, access.address[0], access.address[1],
    access.address[2], access.priorValue⟩

/-- The current aligned RAM-cell record produced at SP1's `+1` memory slot. -/
@[expose] def ramPushMessage (view : Trace.RowView (ZMod p))
    (access : Trace.RamAccessView (ZMod p)) : MemoryMsg (ZMod p) :=
  ⟨view.state.clk_high,
    view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 1,
    access.address[0], access.address[1], access.address[2], access.newValue⟩

/-- The six Memory interactions of a normal load: RAM pull/push, destination prior, source-B
prior/read-back, and destination write. -/
@[expose] noncomputable def loadMemoryInteractions (view : Trace.RowView (ZMod p))
    (access : Trace.RamAccessView (ZMod p)) :
    List (TypedInteraction (memoryChannel (p := p))) :=
  [TypedInteraction.pulledIfValue memoryChannel view.is_real (ramPriorMessage access),
   TypedInteraction.pushedIfValue memoryChannel view.is_real (ramPushMessage view access),
   TypedInteraction.pulledIfValue memoryChannel view.is_real
      (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory),
   TypedInteraction.pulledIfValue memoryChannel view.is_real
      (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory),
   TypedInteraction.pushedIfValue memoryChannel view.is_real
      (rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3),
   TypedInteraction.pushedIfValue memoryChannel view.is_real (rtypeWriteMessage view)]

/-- The six Memory interactions shared by LoadX0 and stores: RAM pull/push followed by immutable
read/read-back pairs for source A at `+4` and source B at `+3`. -/
@[expose] noncomputable def immutableRamMemoryInteractions (view : Trace.RowView (ZMod p))
    (access : Trace.RamAccessView (ZMod p)) :
    List (TypedInteraction (memoryChannel (p := p))) :=
  [TypedInteraction.pulledIfValue memoryChannel view.is_real (ramPriorMessage access),
   TypedInteraction.pushedIfValue memoryChannel view.is_real (ramPushMessage view access),
   TypedInteraction.pulledIfValue memoryChannel view.is_real
      (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory),
   TypedInteraction.pushedIfValue memoryChannel view.is_real
      (rtypeReadBackMessage view view.adapter.op_a view.adapter.op_a_memory 4),
   TypedInteraction.pulledIfValue memoryChannel view.is_real
      (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory),
   TypedInteraction.pushedIfValue memoryChannel view.is_real
      (rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3)]

/-- Descriptor-level normal-load Memory shape. `access_eq` pins the shared semantic projection to
the exact heterogeneous chip row; `interactions` authenticates it against the evaluated circuit. -/
structure LoadMemoryInteractionShape (chip : SupportedChip p) where
  access : DecodedInstructionRow p → ProverData (ZMod p) → Trace.RamAccessView (ZMod p)
  access_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).ramAccess = some (access decoded data)
  interactions : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      decoded.interactionsWith data memoryChannel =
        loadMemoryInteractions (decoded.toChipRow data).view (access decoded data)

/-- Descriptor-level Memory shape shared by LoadX0 and stores. -/
structure ImmutableRamMemoryInteractionShape (chip : SupportedChip p) where
  access : DecodedInstructionRow p → ProverData (ZMod p) → Trace.RamAccessView (ZMod p)
  access_eq : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      (decoded.toChipRow data).ramAccess = some (access decoded data)
  interactions : ∀ (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p)),
    decoded.chip = chip →
      decoded.interactionsWith data memoryChannel =
        immutableRamMemoryInteractions (decoded.toChipRow data).view (access decoded data)

omit [Fact (2 ^ 25 < p)] [Fact (2 ^ 17 < p)] in
private theorem consumedMessages_loadSix
    (ramPrior ramPush priorA priorB readB writeA : MemoryMsg (ZMod p)) :
    consumedMessages
      [TypedInteraction.pulledIfValue (memoryChannel (p := p)) 1 ramPrior,
       TypedInteraction.pushedIfValue memoryChannel 1 ramPush,
       TypedInteraction.pulledIfValue memoryChannel 1 priorA,
       TypedInteraction.pulledIfValue memoryChannel 1 priorB,
       TypedInteraction.pushedIfValue memoryChannel 1 readB,
       TypedInteraction.pushedIfValue memoryChannel 1 writeA] =
      [ramPrior, priorA, priorB] := by
  simp [consumedMessages, TypedInteraction.pulledIfValue, TypedInteraction.pushedIfValue,
    TypedInteraction.mult, TypedInteraction.message, Channel.pulledIfValue, Channel.pushedIfValue,
    ProvableType.fromElements_toElements]

omit [Fact (2 ^ 25 < p)] [Fact (2 ^ 17 < p)] in
private theorem producedMessages_loadSix
    (ramPrior ramPush priorA priorB readB writeA : MemoryMsg (ZMod p)) :
    producedMessages
      [TypedInteraction.pulledIfValue (memoryChannel (p := p)) 1 ramPrior,
       TypedInteraction.pushedIfValue memoryChannel 1 ramPush,
       TypedInteraction.pulledIfValue memoryChannel 1 priorA,
       TypedInteraction.pulledIfValue memoryChannel 1 priorB,
       TypedInteraction.pushedIfValue memoryChannel 1 readB,
       TypedInteraction.pushedIfValue memoryChannel 1 writeA] =
      [ramPush, readB, writeA] := by
  simp [producedMessages, TypedInteraction.pulledIfValue, TypedInteraction.pushedIfValue,
    TypedInteraction.mult, TypedInteraction.message, Channel.pulledIfValue, Channel.pushedIfValue,
    ProvableType.fromElements_toElements]

omit [Fact (2 ^ 25 < p)] [Fact (2 ^ 17 < p)] in
private theorem consumedMessages_immutableRamSix
    (ramPrior ramPush priorA readA priorB readB : MemoryMsg (ZMod p)) :
    consumedMessages
      [TypedInteraction.pulledIfValue (memoryChannel (p := p)) 1 ramPrior,
       TypedInteraction.pushedIfValue memoryChannel 1 ramPush,
       TypedInteraction.pulledIfValue memoryChannel 1 priorA,
       TypedInteraction.pushedIfValue memoryChannel 1 readA,
       TypedInteraction.pulledIfValue memoryChannel 1 priorB,
       TypedInteraction.pushedIfValue memoryChannel 1 readB] =
      [ramPrior, priorA, priorB] := by
  simp [consumedMessages, TypedInteraction.pulledIfValue, TypedInteraction.pushedIfValue,
    TypedInteraction.mult, TypedInteraction.message, Channel.pulledIfValue, Channel.pushedIfValue,
    ProvableType.fromElements_toElements]

omit [Fact (2 ^ 25 < p)] [Fact (2 ^ 17 < p)] in
private theorem producedMessages_immutableRamSix
    (ramPrior ramPush priorA readA priorB readB : MemoryMsg (ZMod p)) :
    producedMessages
      [TypedInteraction.pulledIfValue (memoryChannel (p := p)) 1 ramPrior,
       TypedInteraction.pushedIfValue memoryChannel 1 ramPush,
       TypedInteraction.pulledIfValue memoryChannel 1 priorA,
       TypedInteraction.pushedIfValue memoryChannel 1 readA,
       TypedInteraction.pulledIfValue memoryChannel 1 priorB,
       TypedInteraction.pushedIfValue memoryChannel 1 readB] =
      [ramPush, readA, readB] := by
  simp [producedMessages, TypedInteraction.pulledIfValue, TypedInteraction.pushedIfValue,
    TypedInteraction.mult, TypedInteraction.message, Channel.pulledIfValue, Channel.pushedIfValue,
    ProvableType.fromElements_toElements]

/-- An active normal load consumes the RAM prior plus destination/source-B register priors. -/
theorem consumedMemoryMessages_eq_of_loadShape {chip : SupportedChip p}
    (shape : LoadMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1) :
    decoded.consumedMemoryMessages data =
      [ramPriorMessage (shape.access decoded data),
       rtypePriorMessage (decoded.toChipRow data).view
        (decoded.toChipRow data).view.adapter.op_a
        (decoded.toChipRow data).view.adapter.op_a_memory,
       rtypePriorMessage (decoded.toChipRow data).view
        (decoded.toChipRow data).view.adapter.op_b[0]
        (decoded.toChipRow data).view.adapter.op_b_memory] := by
  unfold DecodedInstructionRow.consumedMemoryMessages
  rw [shape.interactions decoded data hchip]
  unfold loadMemoryInteractions
  rw [real]
  exact consumedMessages_loadSix _ _ _ _ _ _

/-- An active normal load produces the RAM current cell, source-B read-back, and destination write. -/
theorem producedMemoryMessages_eq_of_loadShape {chip : SupportedChip p}
    (shape : LoadMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1) :
    decoded.producedMemoryMessages data =
      [ramPushMessage (decoded.toChipRow data).view (shape.access decoded data),
       rtypeReadBackMessage (decoded.toChipRow data).view
        (decoded.toChipRow data).view.adapter.op_b[0]
        (decoded.toChipRow data).view.adapter.op_b_memory 3,
       rtypeWriteMessage (decoded.toChipRow data).view] := by
  unfold DecodedInstructionRow.producedMemoryMessages
  rw [shape.interactions decoded data hchip]
  unfold loadMemoryInteractions
  rw [real]
  exact producedMessages_loadSix _ _ _ _ _ _

/-- An active immutable-register RAM row consumes the RAM prior and both register priors. -/
theorem consumedMemoryMessages_eq_of_immutableRamShape {chip : SupportedChip p}
    (shape : ImmutableRamMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1) :
    decoded.consumedMemoryMessages data =
      [ramPriorMessage (shape.access decoded data),
       rtypePriorMessage (decoded.toChipRow data).view
        (decoded.toChipRow data).view.adapter.op_a
        (decoded.toChipRow data).view.adapter.op_a_memory,
       rtypePriorMessage (decoded.toChipRow data).view
        (decoded.toChipRow data).view.adapter.op_b[0]
        (decoded.toChipRow data).view.adapter.op_b_memory] := by
  unfold DecodedInstructionRow.consumedMemoryMessages
  rw [shape.interactions decoded data hchip]
  unfold immutableRamMemoryInteractions
  rw [real]
  exact consumedMessages_immutableRamSix _ _ _ _ _ _

/-- An active immutable-register RAM row produces the RAM current cell and both read-backs. -/
theorem producedMemoryMessages_eq_of_immutableRamShape {chip : SupportedChip p}
    (shape : ImmutableRamMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1) :
    decoded.producedMemoryMessages data =
      [ramPushMessage (decoded.toChipRow data).view (shape.access decoded data),
       rtypeReadBackMessage (decoded.toChipRow data).view
        (decoded.toChipRow data).view.adapter.op_a
        (decoded.toChipRow data).view.adapter.op_a_memory 4,
       rtypeReadBackMessage (decoded.toChipRow data).view
        (decoded.toChipRow data).view.adapter.op_b[0]
        (decoded.toChipRow data).view.adapter.op_b_memory 3] := by
  unfold DecodedInstructionRow.producedMemoryMessages
  rw [shape.interactions decoded data hchip]
  unfold immutableRamMemoryInteractions
  rw [real]
  exact producedMessages_immutableRamSix _ _ _ _ _ _

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- A concrete active pull inherits the Memory channel's word-range guarantee.  This small helper
keeps the three-word load/store lemmas below about the authenticated interaction layout rather
than the mechanics of `TypedInteraction.guarantee_of_channelGuarantees`. -/
private theorem pulledWord_isU64_of_guarantees
    (operations : Operations (ZMod p))
    (env : Environment (ZMod p))
    (message : MemoryMsg (ZMod p))
    (pull : TypedInteraction.pulledIfValue (memoryChannel (p := p)) 1 message ∈
      typedInteractionValuesWith operations memoryChannel env)
    (guarantees : operations.ChannelGuarantees memoryChannel.toRaw env) :
    Word.isU64 message.value := by
  let interaction := TypedInteraction.pulledIfValue (memoryChannel (p := p)) 1 message
  have active : interaction.mult = 1 := by
    simp only [interaction, TypedInteraction.pulledIfValue_mult]
  have guarantee := TypedInteraction.guarantee_of_channelGuarantees
    operations memoryChannel env interaction pull guarantees ⟨rfl, active⟩
  simpa only [Channels.memoryChannel, interaction,
    TypedInteraction.pulledIfValue_message, MemoryMsg.isU64] using guarantee.1

/-- The RAM prior and both register-source words of an active normal-load row are genuine 64-bit
words.  These are bus guarantees authenticated by the exact six-interaction shape, not arithmetic
assumptions smuggled into the chip contract. -/
theorem loadPulledWords_isU64_of_shape {chip : SupportedChip p}
    (shape : LoadMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (guarantees : decoded.chip.table.operations.ChannelGuarantees memoryChannel.toRaw
      (decoded.environment data)) :
    Word.isU64 (shape.access decoded data).priorValue ∧
      Word.isU64 (decoded.toChipRow data).view.adapter.op_a_memory.prev_value ∧
      Word.isU64 (decoded.toChipRow data).view.adapter.op_b_memory.prev_value := by
  let view := (decoded.toChipRow data).view
  have ramMem :
      TypedInteraction.pulledIfValue memoryChannel view.is_real
        (ramPriorMessage (shape.access decoded data)) ∈
        decoded.interactionsWith data memoryChannel := by
    rw [shape.interactions decoded data hchip]
    exact List.mem_cons_self
  have aMem :
      TypedInteraction.pulledIfValue memoryChannel view.is_real
        (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory) ∈
        decoded.interactionsWith data memoryChannel := by
    rw [shape.interactions decoded data hchip]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bMem :
      TypedInteraction.pulledIfValue memoryChannel view.is_real
        (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory) ∈
        decoded.interactionsWith data memoryChannel := by
    rw [shape.interactions decoded data hchip]
    exact List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [real] at ramMem aMem bMem
  exact ⟨
    pulledWord_isU64_of_guarantees decoded.chip.table.operations
      (decoded.environment data) _ ramMem guarantees,
    pulledWord_isU64_of_guarantees decoded.chip.table.operations
      (decoded.environment data) _ aMem guarantees,
    pulledWord_isU64_of_guarantees decoded.chip.table.operations
      (decoded.environment data) _ bMem guarantees⟩

/-- LoadX0 and the four stores have the same three authenticated pull words: the prior RAM cell,
source A, and source B. -/
theorem immutableRamPulledWords_isU64_of_shape {chip : SupportedChip p}
    (shape : ImmutableRamMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (guarantees : decoded.chip.table.operations.ChannelGuarantees memoryChannel.toRaw
      (decoded.environment data)) :
    Word.isU64 (shape.access decoded data).priorValue ∧
      Word.isU64 (decoded.toChipRow data).view.adapter.op_a_memory.prev_value ∧
      Word.isU64 (decoded.toChipRow data).view.adapter.op_b_memory.prev_value := by
  let view := (decoded.toChipRow data).view
  have ramMem :
      TypedInteraction.pulledIfValue memoryChannel view.is_real
        (ramPriorMessage (shape.access decoded data)) ∈
        decoded.interactionsWith data memoryChannel := by
    rw [shape.interactions decoded data hchip]
    exact List.mem_cons_self
  have aMem :
      TypedInteraction.pulledIfValue memoryChannel view.is_real
        (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory) ∈
        decoded.interactionsWith data memoryChannel := by
    rw [shape.interactions decoded data hchip]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bMem :
      TypedInteraction.pulledIfValue memoryChannel view.is_real
        (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory) ∈
        decoded.interactionsWith data memoryChannel := by
    rw [shape.interactions decoded data hchip]
    exact List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
  rw [real] at ramMem aMem bMem
  exact ⟨
    pulledWord_isU64_of_guarantees decoded.chip.table.operations
      (decoded.environment data) _ ramMem guarantees,
    pulledWord_isU64_of_guarantees decoded.chip.table.operations
      (decoded.environment data) _ aMem guarantees,
    pulledWord_isU64_of_guarantees decoded.chip.table.operations
      (decoded.environment data) _ bMem guarantees⟩

/-! ## Retained RAM timestamp contract -/

/-- Scalar binding from one retained `MemoryAccess` reader to the chip-independent row and RAM
views. Only fields consumed by timestamp ordering appear here. -/
structure RamAccessTimestampBinding
    (readerReal compare prevHigh prevLow diffLow diffHigh clkHigh clkLow : ZMod p)
    (view : Trace.RowView (ZMod p)) (access : Trace.RamAccessView (ZMod p)) : Prop where
  real_eq : readerReal = view.is_real
  compare_eq : compare = access.compareLow
  prevHigh_eq : prevHigh = access.prevHigh
  prevLow_eq : prevLow = access.prevLow
  diffLow_eq : diffLow = access.diffLow
  diffHigh_eq : diffHigh = access.diffHigh
  clkHigh_eq : clkHigh = view.state.clk_high
  clkLow_eq : clkLow =
    view.state.clk_0_16 + view.state.clk_16_24 * 65536

/-- Locate the retained generic RAM reader and bind it to the descriptor's optional
`RamAccessView`, without unfolding the completed chip in consumers. -/
inductive CircuitRamAccessTimestampContract {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (ramAccess :
      Input (ZMod p) → Output (ZMod p) → Option (Trace.RamAccessView (ZMod p))) : Prop where
  | intro (readerOffset : ℕ) (readerInput : Var Readers.MemoryAccess.Inputs (ZMod p))
      (reader_mem :
        ⟨readerOffset,
          (Readers.MemoryAccess.circuit (p := p)).toSubcircuit readerOffset readerInput⟩ ∈
          ((circuit.main (varFromOffset (F := ZMod p) Input 0)).operations
            (size Input)).subcircuits)
      (binding : ∀ env : Environment (ZMod p),
        ∀ access : Trace.RamAccessView (ZMod p),
          ramAccess
              (Eval.eval env (varFromOffset (F := ZMod p) Input 0))
              (Eval.eval env
                (circuit.output (varFromOffset (F := ZMod p) Input 0) (size Input))) =
            some access →
          RamAccessTimestampBinding
            (Expression.eval env readerInput.is_real)
            (Expression.eval env readerInput.mem.access_timestamp.compare_low)
            (Expression.eval env readerInput.mem.access_timestamp.prev_high)
            (Expression.eval env readerInput.mem.access_timestamp.prev_low)
            (Expression.eval env readerInput.mem.access_timestamp.diff_low_limb)
            (Expression.eval env readerInput.mem.access_timestamp.diff_high_limb)
            (Expression.eval env readerInput.clk_high)
            (Expression.eval env readerInput.clk_low)
            (view
              (Eval.eval env (varFromOffset (F := ZMod p) Input 0))
              (Eval.eval env
                (circuit.output (varFromOffset (F := ZMod p) Input 0) (size Input))))
            access) :
      CircuitRamAccessTimestampContract circuit view ramAccess

/-- Whole-chip constraints plus finished Byte guarantees specialize the retained generic RAM
reader to `ActiveMemoryTimestampFacts`. The reader's Memory guarantee is deliberately absent. -/
theorem ramAccessTimestampFacts_of_contract {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (ramAccess :
      Input (ZMod p) → Output (ZMod p) → Option (Trace.RamAccessView (ZMod p)))
    (contract : CircuitRamAccessTimestampContract circuit view ramAccess)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ConstraintsHold
      (Environment.fromArray physical data))
    (guarantees : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ChannelGuarantees
      byteChannel.toRaw (Environment.fromArray physical data))
    (access : Trace.RamAccessView (ZMod p))
    (accessEq : ramAccess
      (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
        (Environment.fromArray physical data))
      (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
        (Environment.fromArray physical data)) = some access)
    (real : (view
      (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
        (Environment.fromArray physical data))
      (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
        (Environment.fromArray physical data))).is_real = 1) :
    ActiveMemoryTimestampFacts access.compareLow access.prevHigh access.prevLow
      access.diffLow access.diffHigh
      (view
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
          (Environment.fromArray physical data))
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
          (Environment.fromArray physical data))).state.clk_high
      ((view
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
          (Environment.fromArray physical data))
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
          (Environment.fromArray physical data))).state.clk_0_16 +
        (view
          (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
            (Environment.fromArray physical data))
          (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
            (Environment.fromArray physical data))).state.clk_16_24 * 65536) := by
  obtain ⟨readerOffset, readerInput, readerMem, binding⟩ := contract
  let component : Component (ZMod p) := { circuit := circuit, Assumptions := (circuit).Assumptions, generation }
  let env := Environment.fromArray physical data
  have rowConstraints : component.rowOperations.ConstraintsHold env :=
    (Component.constraintsHold_iff env).mp constraints
  have readerConstraints := Operations.constraintsHold_generalSubcircuit_of_mem env
    component.rowOperations Readers.MemoryAccess.circuit readerInput readerOffset
    readerMem rowConstraints
  have rowGuarantees : component.rowOperations.ChannelGuarantees byteChannel.toRaw env :=
    (Component.channelGuarantees_iff env byteChannel.toRaw).mp guarantees
  have readerGuarantees := channelGuarantees_subcircuit_of_mem byteChannel.toRaw env
    component.rowOperations
    ((Readers.MemoryAccess.circuit (p := p)).toSubcircuit readerOffset readerInput)
    readerMem rowGuarantees
  have inputEq : Eval.eval env (varFromOffset Input 0) = component.rowInput env :=
    eval_varFromOffset_valueFromOffset Input 0 env
  have outputEq : Eval.eval env
      (circuit.output (varFromOffset Input 0) (size Input)) = component.rowOutput env := by
    simp only [component, Component.rowOutput, circuit_norm]
  have bound := binding env access
  rw [inputEq, outputEq] at bound
  have fields := bound accessEq
  have readerReal : Expression.eval env readerInput.is_real = 1 := fields.real_eq.trans real
  have facts := Readers.MemoryAccess.timestampFacts_of_constraintsAndByteGuarantees
    readerInput readerOffset env readerConstraints readerGuarantees readerReal
  rwa [fields.compare_eq, fields.prevHigh_eq, fields.prevLow_eq, fields.diffLow_eq,
    fields.diffHigh_eq, fields.clkHigh_eq, fields.clkLow_eq] at facts

/-! ## Retained address-operation contract -/

/-- The aligned address is outside the register-file encoding. The retained `AddressOperation`
inverse gate is the physical source of this fact for each concrete load/store chip. -/
@[expose] def RamAccessIsRam (access : Trace.RamAccessView (ZMod p)) : Prop :=
  ¬ (access.address[0].val < 32 ∧ access.address[1] = 0 ∧ access.address[2] = 0)

omit [Fact (2 ^ 25 < p)] in
/-- The three retained `AddressOperation` selector gates prove that the evaluated byte-offset
columns are Boolean. This physical projection needs neither operand assumptions nor the operation
`Spec`; store grounding uses it before the parent chip's assumptions are available. -/
theorem AddressOperation.offsetBits_bool_of_constraints
    (input : Var AddressOperation.Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p))
    (constraints : Operations.ConstraintsHold env
      ((AddressOperation.main input).operations offset)) :
    (Expression.eval env input.offset_bit0 = 0 ∨
        Expression.eval env input.offset_bit0 = 1) ∧
      (Expression.eval env input.offset_bit1 = 0 ∨
        Expression.eval env input.offset_bit1 = 1) ∧
      (Expression.eval env input.offset_bit2 = 0 ∨
        Expression.eval env input.offset_bit2 = 1) := by
  have gate0 : Expression.eval env
      (input.offset_bit0 * (input.offset_bit0 - 1) - 0) = 0 := by
    apply constraints.1
    simp only [AddressOperation.main, circuit_norm]
    iterate 2 right
    left
    simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
      Operations.constraints_toFlat, Gadgets.Equality.circuit] using
      Gadgets.Equality.sub_mem_constraints (input.offset_bit0 * (input.offset_bit0 - 1)) 0 _
  have gate1 : Expression.eval env
      (input.offset_bit1 * (input.offset_bit1 - 1) - 0) = 0 := by
    apply constraints.1
    simp only [AddressOperation.main, circuit_norm]
    iterate 3 right
    left
    simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
      Operations.constraints_toFlat, Gadgets.Equality.circuit] using
      Gadgets.Equality.sub_mem_constraints (input.offset_bit1 * (input.offset_bit1 - 1)) 0 _
  have gate2 : Expression.eval env
      (input.offset_bit2 * (input.offset_bit2 - 1) - 0) = 0 := by
    apply constraints.1
    simp only [AddressOperation.main, circuit_norm]
    iterate 4 right
    left
    simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
      Operations.constraints_toFlat, Gadgets.Equality.circuit] using
      Gadgets.Equality.sub_mem_constraints (input.offset_bit2 * (input.offset_bit2 - 1)) 0 _
  simp only [eval_sub, Expression.eval, sub_zero] at gate0 gate1 gate2
  exact ⟨bool_of_mul_pred gate0, bool_of_mul_pred gate1, bool_of_mul_pred gate2⟩

omit [Fact (2 ^ 25 < p)] in
/-- The physical inverse constraint of `AddressOperation` forces at least one upper 16-bit
address limb to be nonzero. This is the precise local fact which separates a load/store RAM access
from the register-file encoding; it uses neither the operation `Spec` nor Memory guarantees. -/
theorem AddressOperation.upperLimbs_not_both_zero_of_constraints
    (input : Var AddressOperation.Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p))
    (constraints : ((AddressOperation.main input).operations offset).ConstraintsHold env) :
    Expression.eval env input.is_real = 1 →
    ¬ (Expression.eval env (var { index := offset + 1 }) = 0 ∧
      Expression.eval env (var { index := offset + 2 }) = 0) := by
  intro real
  have inverseEq : Expression.eval env
      (var { index := offset + 3 } *
        (var { index := offset + 1 } + var { index := offset + 2 }) - input.is_real) = 0 := by
    let inverse : Expression (ZMod p) :=
      var { index := offset + 3 } *
        (var { index := offset + 1 } + var { index := offset + 2 }) - input.is_real
    have inverseDiffEq : Expression.eval env
        ((toElements (M := field) inverse)[0] -
          (toElements (M := field) (0 : Expression (ZMod p)))[0]) = 0 := by
      apply constraints.1
      simp only [AddressOperation.main, circuit_norm]
      iterate 5 right
      simp [inverse, Gadgets.Equality.main,
        Circuit.forEach.operations_eq, circuit_norm]
    have element (x : Expression (ZMod p)) : (toElements (M := field) x)[0] = x := rfl
    rw [element, element] at inverseDiffEq
    simpa only [inverse, eval_sub, Expression.eval, sub_zero] using inverseDiffEq
  intro upperZero
  change env.get (offset + 1) = 0 ∧ env.get (offset + 2) = 0 at upperZero
  simp only [eval_sub, Expression.eval] at inverseEq
  rw [real] at inverseEq
  rw [upperZero.1, upperZero.2] at inverseEq
  simp only [add_zero, mul_zero, zero_sub, neg_eq_zero] at inverseEq
  exact one_ne_zero inverseEq

/-- Locate the retained `AddressOperation` and bind its aligned output to the generic RAM view. -/
inductive CircuitRamAddressContract {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (ramAccess :
      Input (ZMod p) → Output (ZMod p) → Option (Trace.RamAccessView (ZMod p)))
    (selector : Input (ZMod p) → ZMod p) : Prop where
  | intro (addressOffset : ℕ) (addressInput : Var AddressOperation.Inputs (ZMod p))
      (address_mem :
        ⟨addressOffset,
          (AddressOperation.circuit (p := p)).toSubcircuit addressOffset addressInput⟩ ∈
          ((circuit.main (varFromOffset (F := ZMod p) Input 0)).operations
            (size Input)).subcircuits)
      (binding : ∀ env : Environment (ZMod p),
        ∀ access : Trace.RamAccessView (ZMod p),
          ramAccess
              (Eval.eval env (varFromOffset (F := ZMod p) Input 0))
              (Eval.eval env
                (circuit.output (varFromOffset (F := ZMod p) Input 0) (size Input))) =
            some access →
          access.address = Eval.eval env
            (AddressOperation.alignedValue addressInput
              ((AddressOperation.circuit (p := p)).output addressInput addressOffset)))
      (selector_binding : ∀ env : Environment (ZMod p),
        Eval.eval env addressInput.is_real =
          selector (Eval.eval env (varFromOffset (F := ZMod p) Input 0))) :
      CircuitRamAddressContract circuit ramAccess selector

omit [Fact (2 ^ 25 < p)] in
/-- Whole-chip constraints specialize the retained address inverse gate to the public RAM view. -/
theorem ramAccessIsRam_of_addressContract {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (ramAccess :
      Input (ZMod p) → Output (ZMod p) → Option (Trace.RamAccessView (ZMod p)))
    (selector : Input (ZMod p) → ZMod p)
    (contract : CircuitRamAddressContract circuit ramAccess selector)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ConstraintsHold
      (Environment.fromArray physical data))
    (real : selector (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
      (Environment.fromArray physical data)) = 1)
    (access : Trace.RamAccessView (ZMod p))
    (accessEq : ramAccess
      (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
        (Environment.fromArray physical data))
      (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
        (Environment.fromArray physical data)) = some access) :
    RamAccessIsRam access := by
  obtain ⟨addressOffset, addressInput, addressMem, binding, selectorBinding⟩ := contract
  let component : Component (ZMod p) := { circuit := circuit, Assumptions := (circuit).Assumptions, generation }
  let env := Environment.fromArray physical data
  have rowConstraints : component.rowOperations.ConstraintsHold env :=
    (Component.constraintsHold_iff env).mp constraints
  have addressConstraints := Operations.constraintsHold_generalSubcircuit_of_mem env
    component.rowOperations AddressOperation.circuit addressInput addressOffset
    addressMem rowConstraints
  have inputEq : Eval.eval env (varFromOffset Input 0) = component.rowInput env :=
    eval_varFromOffset_valueFromOffset Input 0 env
  have selectorEq := selectorBinding env
  rw [inputEq] at selectorEq
  have addressReal : Expression.eval env addressInput.is_real = 1 := by
    simpa only [CircuitType.eval_expr] using selectorEq.trans real
  have upper :=
    AddressOperation.upperLimbs_not_both_zero_of_constraints
      addressInput addressOffset env addressConstraints addressReal
  have outputEq : Eval.eval env
      (circuit.output (varFromOffset Input 0) (size Input)) = component.rowOutput env := by
    simp only [component, Component.rowOutput, circuit_norm]
  have bound := binding env access
  rw [inputEq, outputEq] at bound
  have addressEq := bound accessEq
  unfold RamAccessIsRam
  intro registerShape
  apply upper
  have upperOne := congrArg (fun address : Vector (ZMod p) 3 => address[1]) addressEq
  have upperTwo := congrArg (fun address : Vector (ZMod p) 3 => address[2]) addressEq
  constructor
  · rw [registerShape.2.1] at upperOne
    simpa only [AddressOperation.alignedValue, AddressOperation.circuit, circuit_norm] using
      upperOne.symm
  · rw [registerShape.2.2] at upperTwo
    simpa only [AddressOperation.alignedValue, AddressOperation.circuit, circuit_norm] using
      upperTwo.symm

/-! ## Shared RAM/I-type timed carrier -/

/-- The canonical cell named by the three-limb aligned RAM address. -/
@[expose] def ramCellOfAccess (access : Trace.RamAccessView (ZMod p)) : RamCell :=
  BitVec.ofNat 61
    ((access.address[0].val + access.address[1].val * 2 ^ 16 +
      access.address[2].val * 2 ^ 32) / 8)

/-- Natural interpretation of SP1's canonical three-limb 48-bit address. -/
@[expose] def address48Nat (address : Vector (ZMod p) 3) : ℕ :=
  address[0].val + address[1].val * 2 ^ 16 + address[2].val * 2 ^ 32

/-- Natural byte offset represented by `AddressOperation`'s three boolean columns. -/
@[expose] def addressOffset (input : AddressOperation.Inputs (ZMod p)) : ℕ :=
  input.offset_bit0.val + 2 * input.offset_bit1.val + 4 * input.offset_bit2.val

omit [Fact (2 ^ 25 < p)] in
/-- The aligned Memory-bus cell and the raw Sail-visible byte address are two views of the same
AIR address: `raw = cellBase + offset`. The proof consumes only the folded semantic
`AddressOperation.Spec`; in particular the newly explicit limb bounds prevent a non-canonical
three-field representation from reaching the machine layer. -/
theorem rawAddress_eq_ramCellBase_add_offset
    (input : AddressOperation.Inputs (ZMod p))
    (cols : Circuits.Types.AddressOperation (ZMod p))
    (access : Trace.RamAccessView (ZMod p))
    (addressEq : access.address = AddressOperation.alignedValue input cols)
    (spec : AddressOperation.Spec input cols) :
    address48Nat cols.addr_operation.value =
      (ramCellOfAccess access).baseAddr.toNat + addressOffset input := by
  have hp : 2 ^ 17 < p := Fact.out
  have bounds := AddressOperation.limbBounds_of_spec spec
  have offsetEq :
      addressOffset input = address48Nat cols.addr_operation.value % 8 := by
    have h := spec.2.2.2.2.2.2.1
    rw [← spec.1] at h
    norm_num [addressOffset, address48Nat, Nat.add_mod] at h ⊢
    omega
  have rawModLow :
      address48Nat cols.addr_operation.value % 8 = cols.addr_operation.value[0].val % 8 := by
    norm_num [address48Nat, Nat.add_mod]
    omega
  have offsetLe : addressOffset input ≤ cols.addr_operation.value[0].val := by
    rw [offsetEq, rawModLow]
    exact Nat.mod_le _ _
  have offsetLt : addressOffset input < 8 := by
    rw [offsetEq]
    exact Nat.mod_lt _ (by norm_num)
  have offsetCast :
      ((addressOffset input : ℕ) : ZMod p) =
        4 * input.offset_bit2 + 2 * input.offset_bit1 + input.offset_bit0 := by
    rcases spec.2.1 with h0 | h0 <;>
      rcases spec.2.2.1 with h1 | h1 <;>
      rcases spec.2.2.2.1 with h2 | h2 <;>
      simp [addressOffset, h0, h1, h2] <;> ring_nf
  have aligned0 :
      (AddressOperation.alignedValue input cols)[0].val =
        cols.addr_operation.value[0].val - addressOffset input := by
    have fieldEq :
        (AddressOperation.alignedValue input cols)[0] =
          cols.addr_operation.value[0] - (addressOffset input : ZMod p) := by
      change cols.addr_operation.value[0] - 4 * input.offset_bit2 -
          2 * input.offset_bit1 - input.offset_bit0 =
        cols.addr_operation.value[0] - (addressOffset input : ZMod p)
      rw [offsetCast]
      ring_nf
    have castEq :
        ((cols.addr_operation.value[0].val - addressOffset input : ℕ) : ZMod p) =
          cols.addr_operation.value[0] - (addressOffset input : ZMod p) := by
      rw [Nat.cast_sub offsetLe, ZMod.natCast_zmod_val]
    rw [fieldEq, ← castEq, ZMod.val_natCast_of_lt]
    omega
  have alignedNat :
      address48Nat access.address =
        address48Nat cols.addr_operation.value - addressOffset input := by
    rw [addressEq]
    change (AddressOperation.alignedValue input cols)[0].val +
        cols.addr_operation.value[1].val * 2 ^ 16 +
        cols.addr_operation.value[2].val * 2 ^ 32 =
      (cols.addr_operation.value[0].val +
          cols.addr_operation.value[1].val * 2 ^ 16 +
          cols.addr_operation.value[2].val * 2 ^ 32) -
        addressOffset input
    rw [aligned0]
    omega
  have alignedMod : address48Nat access.address % 8 = 0 := by
    rw [alignedNat]
    exact Nat.sub_mod_eq_zero_of_mod_eq (offsetEq.symm.trans (Nat.mod_eq_of_lt offsetLt).symm)
  have alignedLt : address48Nat access.address < 2 ^ 48 := by
    have rawLt : address48Nat cols.addr_operation.value < 2 ^ 48 := by
      simp only [address48Nat]
      omega
    rw [alignedNat]
    omega
  have cellNat :
      (ramCellOfAccess access).baseAddr.toNat = address48Nat access.address := by
    have quotientLt : address48Nat access.address / 8 < 2 ^ 61 := by omega
    rw [RamCell.baseAddr_toNat]
    unfold ramCellOfAccess
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      simpa only [address48Nat] using quotientLt)]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero alignedMod)
  rw [cellNat, alignedNat]
  omega

omit [Fact (2 ^ 25 < p)] in
/-- The address used by Sail/Rust (`u64::wrapping_add`) is the raw byte address represented by the
AIR columns, hence the aligned RAM-cell base plus its three-bit offset. -/
theorem effectiveAddress_eq_ramCellBase_add_offset
    (input : AddressOperation.Inputs (ZMod p))
    (cols : Circuits.Types.AddressOperation (ZMod p))
    (access : Trace.RamAccessView (ZMod p))
    (addressEq : access.address = AddressOperation.alignedValue input cols)
    (spec : AddressOperation.Spec input cols)
    (baseBound : Word.isU64 input.b) (immediateBound : Word.isU64 input.cc) :
    (AddressOperation.effectiveAddress input).toNat =
      (ramCellOfAccess access).baseAddr.toNat + addressOffset input := by
  have valid := AddressOperation.validAddress_of_spec spec
  calc
    (AddressOperation.effectiveAddress input).toNat =
        (Word.toNat input.b + Word.toNat input.cc) % 2 ^ 48 :=
      (AddressOperation.addressMod48_eq_effectiveAddress_toNat
        baseBound immediateBound valid).symm
    _ = address48Nat cols.addr_operation.value := by
      rw [← spec.1]
      simp only [address48Nat]
      omega
    _ = (ramCellOfAccess access).baseAddr.toNat + addressOffset input :=
      rawAddress_eq_ramCellBase_add_offset input cols access addressEq spec

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem locOf_ramPriorMessage (access : Trace.RamAccessView (ZMod p))
    (isRam : RamAccessIsRam access) :
    MemoryMsg.locOf (ramPriorMessage access) = MemLoc.ram (ramCellOfAccess access) := by
  unfold RamAccessIsRam at isRam
  simp only [MemoryMsg.locOf, ramPriorMessage]
  exact ite_eq_right isRam

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- Turn membership of the authenticated generic RAM pull into a live Sail-state cell read. -/
theorem ramPriorContent_of_member
    {rf : Semantics.RowFacts p} {state : SailState}
    (access : Trace.RamAccessView (ZMod p)) (isRam : RamAccessIsRam access)
    (pulls : MemoryPullsBound rf state)
    (member : (ramPriorMessage access, StateMsg.timeNat rf.statePull) ∈ rf.memPulls) :
    ramWord64? state (ramCellOfAccess access).baseAddr =
      some (Word.toBitVec64 access.priorValue) := by
  have content := pulls _ member
  rw [locOf_ramPriorMessage access isRam] at content
  simpa only [locContent, ramPriorMessage] using content

/-- The head RAM pull of a normal-load interaction shape authenticates the complete live Sail
cell.  This is the common readiness bridge for LB/LH/LW/LD: the concrete chip only has to select
the relevant byte(s) from the returned canonical word decomposition. -/
theorem ramPriorContent_of_loadShape {chip : SupportedChip p}
    {state : SailState}
    (shape : LoadMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (isRam : RamAccessIsRam (shape.access decoded data))
    (pulls : MemoryPullsBound (decoded.ordinaryRowFacts data) state) :
    ramWord64? state (ramCellOfAccess (shape.access decoded data)).baseAddr =
      some (Word.toBitVec64 (shape.access decoded data).priorValue) := by
  apply ramPriorContent_of_member (shape.access decoded data) isRam pulls
  rw [DecodedInstructionRow.ordinaryRowFacts_memPulls,
    consumedMemoryMessages_eq_of_loadShape shape decoded data hchip real]
  simp only [List.map_cons, List.map_nil, List.mem_cons]
  left
  rfl

/-- Immutable-RAM rows (LoadX0 and stores) expose the same authenticated prior cell at the head of
their six-message Memory layout. -/
theorem ramPriorContent_of_immutableRamShape {chip : SupportedChip p}
    {state : SailState}
    (shape : ImmutableRamMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (isRam : RamAccessIsRam (shape.access decoded data))
    (pulls : MemoryPullsBound (decoded.ordinaryRowFacts data) state) :
    ramWord64? state (ramCellOfAccess (shape.access decoded data)).baseAddr =
      some (Word.toBitVec64 (shape.access decoded data).priorValue) := by
  apply ramPriorContent_of_member (shape.access decoded data) isRam pulls
  rw [DecodedInstructionRow.ordinaryRowFacts_memPulls,
    consumedMemoryMessages_eq_of_immutableRamShape shape decoded data hchip real]
  simp only [List.map_cons, List.map_nil, List.mem_cons]
  left
  rfl

/-- Pointwise byte form of `ramPriorContent_of_loadShape`. -/
theorem ramPriorByte_of_loadShape {chip : SupportedChip p}
    {state : SailState}
    (shape : LoadMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (isRam : RamAccessIsRam (shape.access decoded data))
    (pulls : MemoryPullsBound (decoded.ordinaryRowFacts data) state) (i : Fin 8) :
    state.mem.get?
        ((ramCellOfAccess (shape.access decoded data)).baseAddr.toNat + i.val) =
      some (Word.toBytes (Word.toBitVec64 (shape.access decoded data).priorValue))[i] :=
  byte_of_ramWord64?_eq_some
    (ramPriorContent_of_loadShape shape decoded data hchip real isRam pulls) i

/-- Pointwise byte form of `ramPriorContent_of_immutableRamShape`. -/
theorem ramPriorByte_of_immutableRamShape {chip : SupportedChip p}
    {state : SailState}
    (shape : ImmutableRamMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (isRam : RamAccessIsRam (shape.access decoded data))
    (pulls : MemoryPullsBound (decoded.ordinaryRowFacts data) state) (i : Fin 8) :
    state.mem.get?
        ((ramCellOfAccess (shape.access decoded data)).baseAddr.toNat + i.val) =
      some (Word.toBytes (Word.toBitVec64 (shape.access decoded data).priorValue))[i] :=
  byte_of_ramWord64?_eq_some
    (ramPriorContent_of_immutableRamShape shape decoded data hchip real isRam pulls) i

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem locOf_ramPushMessage (view : Trace.RowView (ZMod p))
    (access : Trace.RamAccessView (ZMod p)) (isRam : RamAccessIsRam access) :
    MemoryMsg.locOf (ramPushMessage view access) = MemLoc.ram (ramCellOfAccess access) := by
  unfold RamAccessIsRam at isRam
  simp only [MemoryMsg.locOf, ramPushMessage]
  exact ite_eq_right isRam

omit [Fact (2 ^ 17 < p)] in
/-- The generic RAM push occupies SP1's `+1` cell-write slot. -/
theorem timeNat_ramPushMessage {view : Trace.RowView (ZMod p)}
    (bounds : ViewClockBounds view) (access : Trace.RamAccessView (ZMod p)) :
    MemoryMsg.timeNat (ramPushMessage view access) =
      StateMsg.timeNat (statePullOfView view) + 1 := by
  exact clkNat_add_delta_of_cpuState_bounds _ _ _ _ 1 (by simp [ZMod.val_one])
    (by omega) bounds.clk0 bounds.clk1

end MemoryShape

end SP1Clean.Soundness
