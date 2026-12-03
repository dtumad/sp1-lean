import SP1Clean.Soundness.Grounding.MemoryCell
import SP1Clean.Soundness.Grounding.ITypeChips
import SP1Clean.Soundness.TypedTimeContracts

/-! # Load/store grounding over the generic RAM-access projection

The nine Core memory chips all compose the same upstream `MemoryAccess` block and differ only in
their byte-selection/read-modify-write arithmetic. This module owns their shared whole-machine
surface:

* the exact aligned RAM pull/push messages derived from `Trace.RamAccessView`;
* the normal-load and immutable-register six-message layouts;
* the corresponding ordinary-row pull/push lists;
* the retained `MemoryAccess` timestamp contract; and
* the common RAM/register timed carrier and wiring.

The per-family grounding modules authenticate these abstractions against each chip's
`interactionsWith_memory_eq` theorem. No generated operation circuit or operation-level
faithfulness anchor enters this boundary.
-/

open LeanRV64D

namespace SP1Clean.Soundness

open Sail LeanRV64D LeanRV64D.Functions
open Air.Flat Circuit
open SP1Clean.Soundness.Target
open SP1Clean.Soundness.TimedGrounding
open SP1Clean.Semantics
open SP1Clean.Channels (StateMsg MemoryMsg memoryChannel byteChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

section MemoryShape

variable [Fact (2 ^ 25 < p)]

/-- The prior aligned RAM-cell record consumed by a generic `MemoryAccess`. -/
def ramPriorMessage (access : Trace.RamAccessView (ZMod p)) : MemoryMsg (ZMod p) :=
  ⟨access.prevHigh, access.prevLow, access.address[0], access.address[1],
    access.address[2], access.priorValue⟩

/-- The current aligned RAM-cell record produced at SP1's `+1` memory slot. -/
def ramPushMessage (view : Trace.RowView (ZMod p))
    (access : Trace.RamAccessView (ZMod p)) : MemoryMsg (ZMod p) :=
  ⟨view.state.clk_high,
    view.state.clk_0_16 + view.state.clk_16_24 * 65536 + 1,
    access.address[0], access.address[1], access.address[2], access.newValue⟩

/-- The six Memory interactions of a normal load: RAM pull/push, destination prior, source-B
prior/read-back, and destination write. -/
noncomputable def loadMemoryInteractions (view : Trace.RowView (ZMod p))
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
noncomputable def immutableRamMemoryInteractions (view : Trace.RowView (ZMod p))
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
  have readerConstraints := constraintsHold_generalSubcircuit_of_mem env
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
def RamAccessIsRam (access : Trace.RamAccessView (ZMod p)) : Prop :=
  ¬ (access.address[0].val < 32 ∧ access.address[1] = 0 ∧ access.address[2] = 0)

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem memoryEqualityConstraint_mem
    (x y : Expression (ZMod p)) (offset : ℕ) :
    x - y ∈
      ((Gadgets.Equality.main (M := field) (x, y)).operations offset).constraints := by
  simp [Gadgets.Equality.main, Circuit.forEach.operations_eq, circuit_norm]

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
      memoryEqualityConstraint_mem (input.offset_bit0 * (input.offset_bit0 - 1)) 0 _
  have gate1 : Expression.eval env
      (input.offset_bit1 * (input.offset_bit1 - 1) - 0) = 0 := by
    apply constraints.1
    simp only [AddressOperation.main, circuit_norm]
    iterate 3 right
    left
    simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
      Operations.constraints_toFlat, Gadgets.Equality.circuit] using
      memoryEqualityConstraint_mem (input.offset_bit1 * (input.offset_bit1 - 1)) 0 _
  have gate2 : Expression.eval env
      (input.offset_bit2 * (input.offset_bit2 - 1) - 0) = 0 := by
    apply constraints.1
    simp only [AddressOperation.main, circuit_norm]
    iterate 4 right
    left
    simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
      Operations.constraints_toFlat, Gadgets.Equality.circuit] using
      memoryEqualityConstraint_mem (input.offset_bit2 * (input.offset_bit2 - 1)) 0 _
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
  have addressConstraints := constraintsHold_generalSubcircuit_of_mem env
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
def ramCellOfAccess (access : Trace.RamAccessView (ZMod p)) : RamCell :=
  BitVec.ofNat 61
    ((access.address[0].val + access.address[1].val * 2 ^ 16 +
      access.address[2].val * 2 ^ 32) / 8)

/-- Natural interpretation of SP1's canonical three-limb 48-bit address. -/
def address48Nat (address : Vector (ZMod p) 3) : ℕ :=
  address[0].val + address[1].val * 2 ^ 16 + address[2].val * 2 ^ 32

/-- Natural byte offset represented by `AddressOperation`'s three boolean columns. -/
def addressOffset (input : AddressOperation.Inputs (ZMod p)) : ℕ :=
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
      some (wordBytes (Word.toBitVec64 (shape.access decoded data).priorValue))[i] :=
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
      some (wordBytes (Word.toBitVec64 (shape.access decoded data).priorValue))[i] :=
  byte_of_ramWord64?_eq_some
    (ramPriorContent_of_immutableRamShape shape decoded data hchip real isRam pulls) i

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem locOf_ramPushMessage (view : Trace.RowView (ZMod p))
    (access : Trace.RamAccessView (ZMod p)) (isRam : RamAccessIsRam access) :
    MemoryMsg.locOf (ramPushMessage view access) = MemLoc.ram (ramCellOfAccess access) := by
  unfold RamAccessIsRam at isRam
  simp only [MemoryMsg.locOf, ramPushMessage]
  exact ite_eq_right isRam

/-- The generic RAM push occupies SP1's `+1` cell-write slot. -/
theorem timeNat_ramPushMessage {view : Trace.RowView (ZMod p)}
    (bounds : ViewClockBounds view) (access : Trace.RamAccessView (ZMod p)) :
    MemoryMsg.timeNat (ramPushMessage view access) =
      StateMsg.timeNat (statePullOfView view) + 1 := by
  exact clkNat_add_delta_of_cpuState_bounds _ _ _ _ 1 (by simp [ZMod.val_one])
    (by omega) bounds.clk0 bounds.clk1

/-! ## Shared load/store wiring -/

/-- Wiring for a register-writing load with one unchanged RAM-cell read-back. The generic RAM push
is classified as a pre-effect read-back at `+1`; the source-B read-back and destination write use
the ordinary I-type `+3`/`+4` slots. -/
theorem rowWiring_loadRam {view : Trace.RowView (ZMod p)}
    {access : Trace.RamAccessView (ZMod p)} {rf : Semantics.RowFacts p}
    (bounds : ViewClockBounds view)
    (commit_eq : view.commit = Trace.CommitEffect.regWrite)
    (imm_c_eq : view.adapter.imm_c = 1)
    (isRam : RamAccessIsRam access)
    (unchanged : access.newValue = access.priorValue)
    (opa_lt : view.adapter.op_a.val < 32)
    (write_isU64 : Word.isU64 view.rdWrite)
    (statePull_eq : rf.statePull = statePullOfView view)
    (statePush_eq : rf.statePush = statePushOfView view)
    (pulls_eq : rf.memPulls =
      [(ramPriorMessage access, StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
          StateMsg.timeNat rf.statePull)])
    (pushes_eq : rf.memPushes =
      [ramPushMessage view access,
       rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3,
       rtypeWriteMessage view]) :
    RowWiring view rf where
  statePull_eq := statePull_eq
  statePush_eq := statePush_eq
  time8 := by
    rw [statePull_eq, statePush_eq]
    exact timeNat_statePushOfView_eight bounds
  readTime := by
    intro mp hmp
    rw [pulls_eq] at hmp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
    rcases hmp with rfl | rfl | rfl <;> rfl
  opA_pull := by
    intro index indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opB_pull := by
    intro index _immediate indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opC_pull := by
    intro _ immediate _
    rw [imm_c_eq] at immediate
    exact absurd immediate one_ne_zero
  write_push := by
    intro _ index indexEq
    refine ⟨rtypeWriteMessage view, ?_, ?_, rfl⟩
    · rw [pushes_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  push_classified := by
    intro message messageMem
    rw [pushes_eq] at messageMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at messageMem
    rcases messageMem with rfl | rfl | rfl
    · left
      refine ⟨(ramPriorMessage access, StateMsg.timeNat rf.statePull), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pulls_eq]
        exact List.mem_cons_self
      · rw [locOf_ramPushMessage view access isRam, locOf_ramPriorMessage access isRam]
      · simpa only [ramPushMessage, ramPriorMessage] using unchanged
      · rw [timeNat_ramPushMessage bounds access, ← statePull_eq]
        omega
      · rw [timeNat_ramPushMessage bounds access, ← statePull_eq]
        omega
      · intro _ _
        rw [commit_eq]
        rfl
    · left
      refine ⟨(rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
        StateMsg.timeNat rf.statePull), ?_, rfl, rfl, ?_, ?_, ?_⟩
      · rw [pulls_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [timeNat_rtypeReadBackMessage bounds _ _ val_3_zmod_p (by omega),
          ← statePull_eq]
        omega
      · rw [timeNat_rtypeReadBackMessage bounds _ _ val_3_zmod_p (by omega),
          ← statePull_eq]
        omega
      · intro _ _
        rw [commit_eq]
        rfl
    · refine Or.inr (Or.inl ?_)
      have indexEq : ((BitVec.ofNat 5 view.adapter.op_a.val).toNat : ZMod p) =
          view.adapter.op_a := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show view.adapter.op_a.val < 2 ^ 5 by omega)]
        exact ZMod.natCast_zmod_val _
      refine ⟨by rw [commit_eq]; rfl, write_isU64, ?_, rfl, ?_⟩
      · exact ⟨BitVec.ofNat 5 view.adapter.op_a.val,
          MemoryMsg.locOf_register _ _ indexEq rfl rfl, indexEq⟩
      · rw [timeNat_rtypeWriteMessage bounds, ← statePull_eq]
  push_clkBound := by
    intro message messageMem
    rw [pushes_eq] at messageMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at messageMem
    rcases messageMem with rfl | rfl | rfl
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 1
        (by simp [ZMod.val_one]) (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 3 val_3_zmod_p
        (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p
        (by omega) bounds.clk0 bounds.clk1
  ram_frame := by
    intro program state state' effect _ cell value _ prior
    rw [locContent_ram_congr (effect.mem.1 (by rw [commit_eq]; rfl)) cell]
    exact prior

/-- Wiring for LoadX0: the RAM cell and both register operands are read back unchanged, and the
architectural row commits neither a register write nor a memory write. -/
theorem rowWiring_immutableLoadRam {view : Trace.RowView (ZMod p)}
    {access : Trace.RamAccessView (ZMod p)} {rf : Semantics.RowFacts p}
    (bounds : ViewClockBounds view)
    (commit_eq : view.commit = Trace.CommitEffect.noWrite)
    (imm_c_eq : view.adapter.imm_c = 1)
    (isRam : RamAccessIsRam access)
    (unchanged : access.newValue = access.priorValue)
    (opa_lt : view.adapter.op_a.val < 32)
    (statePull_eq : rf.statePull = statePullOfView view)
    (statePush_eq : rf.statePush = statePushOfView view)
    (pulls_eq : rf.memPulls =
      [(ramPriorMessage access, StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
          StateMsg.timeNat rf.statePull)])
    (pushes_eq : rf.memPushes =
      [ramPushMessage view access,
       rtypeReadBackMessage view view.adapter.op_a view.adapter.op_a_memory 4,
       rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3]) :
    RowWiring view rf where
  statePull_eq := statePull_eq
  statePush_eq := statePush_eq
  time8 := by
    rw [statePull_eq, statePush_eq]
    exact timeNat_statePushOfView_eight bounds
  readTime := by
    intro mp hmp
    rw [pulls_eq] at hmp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
    rcases hmp with rfl | rfl | rfl <;> rfl
  opA_pull := by
    intro index indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opB_pull := by
    intro index _immediate indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opC_pull := by
    intro _ immediate _
    rw [imm_c_eq] at immediate
    exact absurd immediate one_ne_zero
  write_push := by
    intro writes
    rw [commit_eq] at writes
    exact Bool.noConfusion writes
  push_classified := by
    intro message messageMem
    rw [pushes_eq] at messageMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at messageMem
    rcases messageMem with rfl | rfl | rfl
    · left
      refine ⟨(ramPriorMessage access, StateMsg.timeNat rf.statePull), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pulls_eq]
        exact List.mem_cons_self
      · rw [locOf_ramPushMessage view access isRam, locOf_ramPriorMessage access isRam]
      · simpa only [ramPushMessage, ramPriorMessage] using unchanged
      · rw [timeNat_ramPushMessage bounds access, ← statePull_eq]
        omega
      · rw [timeNat_ramPushMessage bounds access, ← statePull_eq]
        omega
      · intro _ _
        rw [commit_eq]
        rfl
    · refine Or.inr (Or.inr (Or.inl ?_))
      refine ⟨by rw [commit_eq]; rfl,
        (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull), ?_, ?_, rfl, rfl, ?_⟩
      · rw [pulls_eq]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · have indexEq : ((BitVec.ofNat 5 view.adapter.op_a.val).toNat : ZMod p) =
            view.adapter.op_a := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show view.adapter.op_a.val < 2 ^ 5 by omega)]
          exact ZMod.natCast_zmod_val _
        exact ⟨BitVec.ofNat 5 view.adapter.op_a.val, MemoryMsg.locOf_register _ _ indexEq rfl rfl⟩
      · rw [timeNat_rtypeReadBackMessage bounds _ _ val_4_zmod_p (by omega), ← statePull_eq]
    · left
      refine ⟨(rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
        StateMsg.timeNat rf.statePull), ?_, rfl, rfl, ?_, ?_, ?_⟩
      · rw [pulls_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [timeNat_rtypeReadBackMessage bounds _ _ val_3_zmod_p (by omega),
          ← statePull_eq]
        omega
      · rw [timeNat_rtypeReadBackMessage bounds _ _ val_3_zmod_p (by omega),
          ← statePull_eq]
        omega
      · intro _ _
        rw [commit_eq]
        rfl
  push_clkBound := by
    intro message messageMem
    rw [pushes_eq] at messageMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at messageMem
    rcases messageMem with rfl | rfl | rfl
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 1
        (by simp [ZMod.val_one]) (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p
        (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 3 val_3_zmod_p
        (by omega) bounds.clk0 bounds.clk1
  ram_frame := by
    intro program state state' effect _ cell value _ prior
    rw [locContent_ram_congr (effect.mem.1 (by rw [commit_eq]; rfl)) cell]
    exact prior

/-- Wiring for a store: both register accesses are immutable read-backs, while the RAM push is the
authenticated full-cell image of the committed byte-addressed store. -/
theorem rowWiring_storeRam {view : Trace.RowView (ZMod p)}
    {access : Trace.RamAccessView (ZMod p)} {rf : Semantics.RowFacts p}
    {write : Trace.MemWrite (ZMod p)}
    (bounds : ViewClockBounds view)
    (commit_eq : view.commit = Trace.CommitEffect.store write)
    (imm_c_eq : view.adapter.imm_c = 1)
    (isRam : RamAccessIsRam access)
    (inCell : write.InCell (ramCellOfAccess access))
    (update : RamCellUpdate write (ramCellOfAccess access)
      (Word.toBitVec64 access.priorValue) (Word.toBitVec64 access.newValue))
    (opa_lt : view.adapter.op_a.val < 32)
    (opb_lt : view.adapter.op_b[0].val < 32)
    (new_isU64 : Word.isU64 access.newValue)
    (statePull_eq : rf.statePull = statePullOfView view)
    (statePush_eq : rf.statePush = statePushOfView view)
    (pulls_eq : rf.memPulls =
      [(ramPriorMessage access, StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
          StateMsg.timeNat rf.statePull)])
    (pushes_eq : rf.memPushes =
      [ramPushMessage view access,
       rtypeReadBackMessage view view.adapter.op_a view.adapter.op_a_memory 4,
       rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3]) :
    RowWiring view rf where
  statePull_eq := statePull_eq
  statePush_eq := statePush_eq
  time8 := by
    rw [statePull_eq, statePush_eq]
    exact timeNat_statePushOfView_eight bounds
  readTime := by
    intro mp hmp
    rw [pulls_eq] at hmp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
    rcases hmp with rfl | rfl | rfl <;> rfl
  opA_pull := by
    intro index indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opB_pull := by
    intro index _immediate indexEq
    refine ⟨(rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
      StateMsg.timeNat rf.statePull), ?_, ?_, rfl⟩
    · rw [pulls_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact MemoryMsg.locOf_register _ index indexEq rfl rfl
  opC_pull := by
    intro _ immediate _
    rw [imm_c_eq] at immediate
    exact absurd immediate one_ne_zero
  write_push := by
    intro writes
    rw [commit_eq] at writes
    exact Bool.noConfusion writes
  push_classified := by
    intro message messageMem
    rw [pushes_eq] at messageMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at messageMem
    rcases messageMem with rfl | rfl | rfl
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      refine ⟨ramCellOfAccess access, ?_, locOf_ramPushMessage view access isRam, ?_, ?_⟩
      · simpa only [MemoryMsg.isU64, ramPushMessage] using new_isU64
      · rw [timeNat_ramPushMessage bounds access, ← statePull_eq]
      · intro program state state' effect pulls
        apply ramCellPost_of_update effect (by rw [commit_eq]; rfl) pulls ?_ update
        refine ⟨(ramPriorMessage access, StateMsg.timeNat rf.statePull), ?_,
          locOf_ramPriorMessage access isRam, rfl⟩
        rw [pulls_eq]
        exact List.mem_cons_self
    · refine Or.inr (Or.inr (Or.inl ?_))
      refine ⟨by rw [commit_eq]; rfl,
        (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull), ?_, ?_, rfl, rfl, ?_⟩
      · rw [pulls_eq]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · have indexEq : ((BitVec.ofNat 5 view.adapter.op_a.val).toNat : ZMod p) =
            view.adapter.op_a := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show view.adapter.op_a.val < 2 ^ 5 by omega)]
          exact ZMod.natCast_zmod_val _
        exact ⟨BitVec.ofNat 5 view.adapter.op_a.val, MemoryMsg.locOf_register _ _ indexEq rfl rfl⟩
      · rw [timeNat_rtypeReadBackMessage bounds _ _ val_4_zmod_p (by omega), ← statePull_eq]
    · left
      refine ⟨(rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
        StateMsg.timeNat rf.statePull), ?_, rfl, rfl, ?_, ?_, ?_⟩
      · rw [pulls_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [timeNat_rtypeReadBackMessage bounds _ _ val_3_zmod_p (by omega),
          ← statePull_eq]
        omega
      · rw [timeNat_rtypeReadBackMessage bounds _ _ val_3_zmod_p (by omega),
          ← statePull_eq]
        omega
      · intro cell ramLoc
        have indexEq : ((BitVec.ofNat 5 view.adapter.op_b[0].val).toNat : ZMod p) =
            view.adapter.op_b[0] := by
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show view.adapter.op_b[0].val < 2 ^ 5 by omega)]
          exact ZMod.natCast_zmod_val _
        rw [MemoryMsg.locOf_register _ _ indexEq rfl rfl] at ramLoc
        contradiction
  push_clkBound := by
    intro message messageMem
    rw [pushes_eq] at messageMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at messageMem
    rcases messageMem with rfl | rfl | rfl
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 1
        (by simp [ZMod.val_one]) (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p
        (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 3 val_3_zmod_p
        (by omega) bounds.clk0 bounds.clk1
  ram_frame := by
    intro program state state' effect pulls cell value pushValues prior
    apply ramFrame_of_update effect (by rw [commit_eq]; rfl) pulls ?_ ?_ inCell update
      cell value pushValues prior
    · refine ⟨(ramPriorMessage access, StateMsg.timeNat rf.statePull), ?_,
        locOf_ramPriorMessage access isRam, rfl⟩
      rw [pulls_eq]
      exact List.mem_cons_self
    · refine ⟨ramPushMessage view access, ?_,
        locOf_ramPushMessage view access isRam, rfl⟩
      rw [pushes_eq]
      exact List.mem_cons_self

/-- Specialize the shared load wiring to an authenticated decoded-row interaction shape. -/
theorem rowWiring_loadRam_of_shape {chip : SupportedChip p}
    (shape : LoadMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (commit_eq :
      (decoded.toChipRow data).view.commit = Trace.CommitEffect.regWrite)
    (imm_c_eq : (decoded.toChipRow data).view.adapter.imm_c = 1)
    (isRam : RamAccessIsRam (shape.access decoded data))
    (unchanged :
      (shape.access decoded data).newValue = (shape.access decoded data).priorValue)
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32)
    (write_isU64 : Word.isU64 (decoded.toChipRow data).view.rdWrite) :
    RowWiring (decoded.toChipRow data).view (decoded.ordinaryRowFacts data) := by
  refine rowWiring_loadRam bounds commit_eq imm_c_eq isRam unchanged opa_lt write_isU64
    rfl rfl ?_ ?_
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls,
      consumedMemoryMessages_eq_of_loadShape shape decoded data hchip real]
    simp only [List.map_cons, List.map_nil, DecodedInstructionRow.ordinaryRowFacts_statePull]
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes,
      producedMemoryMessages_eq_of_loadShape shape decoded data hchip real]

/-- Specialize the shared LoadX0 wiring to an authenticated immutable RAM interaction shape. -/
theorem rowWiring_immutableLoadRam_of_shape {chip : SupportedChip p}
    (shape : ImmutableRamMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (commit_eq :
      (decoded.toChipRow data).view.commit = Trace.CommitEffect.noWrite)
    (imm_c_eq : (decoded.toChipRow data).view.adapter.imm_c = 1)
    (isRam : RamAccessIsRam (shape.access decoded data))
    (unchanged :
      (shape.access decoded data).newValue = (shape.access decoded data).priorValue)
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32) :
    RowWiring (decoded.toChipRow data).view (decoded.ordinaryRowFacts data) := by
  refine rowWiring_immutableLoadRam bounds commit_eq imm_c_eq isRam unchanged opa_lt
    rfl rfl ?_ ?_
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls,
      consumedMemoryMessages_eq_of_immutableRamShape shape decoded data hchip real]
    simp only [List.map_cons, List.map_nil, DecodedInstructionRow.ordinaryRowFacts_statePull]
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes,
      producedMemoryMessages_eq_of_immutableRamShape shape decoded data hchip real]

/-- Specialize the shared genuine-store wiring to an authenticated decoded-row interaction shape. -/
theorem rowWiring_storeRam_of_shape {chip : SupportedChip p}
    (shape : ImmutableRamMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (write : Trace.MemWrite (ZMod p))
    (commit_eq :
      (decoded.toChipRow data).view.commit = Trace.CommitEffect.store write)
    (imm_c_eq : (decoded.toChipRow data).view.adapter.imm_c = 1)
    (isRam : RamAccessIsRam (shape.access decoded data))
    (inCell : write.InCell (ramCellOfAccess (shape.access decoded data)))
    (update : RamCellUpdate write (ramCellOfAccess (shape.access decoded data))
      (Word.toBitVec64 (shape.access decoded data).priorValue)
      (Word.toBitVec64 (shape.access decoded data).newValue))
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32)
    (opb_lt : (decoded.toChipRow data).view.adapter.op_b[0].val < 32)
    (new_isU64 : Word.isU64 (shape.access decoded data).newValue) :
    RowWiring (decoded.toChipRow data).view (decoded.ordinaryRowFacts data) := by
  refine rowWiring_storeRam bounds commit_eq imm_c_eq isRam inCell update opa_lt opb_lt
    new_isU64 rfl rfl ?_ ?_
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls,
      consumedMemoryMessages_eq_of_immutableRamShape shape decoded data hchip real]
    simp only [List.map_cons, List.map_nil, DecodedInstructionRow.ordinaryRowFacts_statePull]
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes,
      producedMemoryMessages_eq_of_immutableRamShape shape decoded data hchip real]

/-- The three touches of a memory instruction in increasing effect-slot order: RAM at `+1`,
source B at `+3`, and the destination/source-A slot at `+4`. -/
def ramItypeTouches (view : Trace.RowView (ZMod p))
    (access : Trace.RamAccessView (ZMod p)) (rf : Semantics.RowFacts p)
    (aPush : MemoryMsg (ZMod p)) : List (Touch p) :=
  [((ramPriorMessage access, StateMsg.timeNat rf.statePull),
      ramPushMessage view access),
   ((rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
       StateMsg.timeNat rf.statePull + 3),
      rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3),
   ((rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
       StateMsg.timeNat rf.statePull), aPush)]

/-- Common aligned carrier for all nine Core memory chips.

The caller chooses the `+4` A-slot push (a destination write for ordinary loads, a read-back for
LoadX0/stores) and proves only its register location, time, and clock bound. The RAM and B-slot
facts are shared. -/
theorem rowAligned_ramItype {view : Trace.RowView (ZMod p)}
    {access : Trace.RamAccessView (ZMod p)} {rf : Semantics.RowFacts p}
    (aPush : MemoryMsg (ZMod p))
    (bounds : ViewClockBounds view)
    (_real : view.is_real = 1)
    (isRam : RamAccessIsRam access)
    (opa_lt : view.adapter.op_a.val < 32)
    (opb_lt : view.adapter.op_b[0].val < 32)
    (statePull_eq : rf.statePull = statePullOfView view)
    (pulls_eq : rf.memPulls =
      [(ramPriorMessage access, StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory,
          StateMsg.timeNat rf.statePull),
       (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory,
          StateMsg.timeNat rf.statePull)])
    (pushes_perm :
      [ramPushMessage view access,
       rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3,
       aPush].Perm rf.memPushes)
    (aPushLoc : MemoryMsg.locOf aPush =
      MemLoc.reg (BitVec.ofNat 5 view.adapter.op_a.val))
    (aPushTime : MemoryMsg.timeNat aPush = StateMsg.timeNat rf.statePull + 4)
    (aPushClk : Channels.MemoryMsg.ClkBound aPush)
    (hslots : ∀ tc ∈ ramItypeTouches view access rf aPush,
      Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
        (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
          MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) :
    AlignsWith (alignedOf rf (ramItypeTouches view access rf aPush)) rf ∧
      (∀ tc ∈ ramItypeTouches view access rf aPush,
        TouchOK (StateMsg.timeNat rf.statePull) tc.1 tc.2) ∧
      (∀ loc : MemLoc, List.IsChain
        (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
        ((ramItypeTouches view access rf aPush).filter
          (fun pq => MemoryMsg.locOf pq.2 = loc))) ∧
      (∀ tc ∈ ramItypeTouches view access rf aPush,
        Channels.MemoryMsg.ClkBound tc.2) ∧
      (∀ tc ∈ ramItypeTouches view access rf aPush,
        Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
          (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
            MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) := by
  have hidxA : ((BitVec.ofNat 5 view.adapter.op_a.val).toNat : ZMod p) =
      view.adapter.op_a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show view.adapter.op_a.val < 2 ^ 5 by omega)]
    exact ZMod.natCast_zmod_val _
  have hidxB : ((BitVec.ofNat 5 view.adapter.op_b[0].val).toNat : ZMod p) =
      view.adapter.op_b[0] := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show view.adapter.op_b[0].val < 2 ^ 5 by omega)]
    exact ZMod.natCast_zmod_val _
  have hlocRamPrior := locOf_ramPriorMessage access isRam
  have hlocRamPush := locOf_ramPushMessage view access isRam
  have hlocPriorA : MemoryMsg.locOf
      (rtypePriorMessage view view.adapter.op_a view.adapter.op_a_memory) =
      MemLoc.reg (BitVec.ofNat 5 view.adapter.op_a.val) :=
    MemoryMsg.locOf_register _ _ hidxA rfl rfl
  have hlocPriorB : MemoryMsg.locOf
      (rtypePriorMessage view view.adapter.op_b[0] view.adapter.op_b_memory) =
      MemLoc.reg (BitVec.ofNat 5 view.adapter.op_b[0].val) :=
    MemoryMsg.locOf_register _ _ hidxB rfl rfl
  have hlocReadB : MemoryMsg.locOf
      (rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3) =
      MemLoc.reg (BitVec.ofNat 5 view.adapter.op_b[0].val) :=
    MemoryMsg.locOf_register _ _ hidxB rfl rfl
  have tr : MemoryMsg.timeNat (ramPushMessage view access) =
      StateMsg.timeNat rf.statePull + 1 := by
    rw [statePull_eq]
    exact timeNat_ramPushMessage bounds access
  have tb : MemoryMsg.timeNat
      (rtypeReadBackMessage view view.adapter.op_b[0] view.adapter.op_b_memory 3) =
      StateMsg.timeNat rf.statePull + 3 := by
    rw [statePull_eq]
    exact timeNat_rtypeReadBackMessage bounds _ _ val_3_zmod_p (by omega)
  refine ⟨?_, ?_, ?_, ?_, hslots⟩
  · refine alignsWith_alignedOf_general rf (ramItypeTouches view access rf aPush)
      pushes_perm ?_ ?_ ?_
    · rw [pulls_eq]
      simp only [ramItypeTouches, List.map_cons, List.map_nil]
      exact List.Perm.cons _ (List.Perm.swap _ _ [])
    · intro mp hmp
      rw [pulls_eq] at hmp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
      rcases hmp with rfl | rfl | rfl <;> rfl
    · intro mp hmp
      rw [pulls_eq] at hmp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
      rcases hmp with rfl | rfl | rfl
      · refine ⟨_, List.mem_cons_self, rfl, ?_, ?_⟩
        · exact le_rfl
        · dsimp only
          rw [hlocRamPrior, readWindow_ram]
          simp only [Nat.add_zero]
          exact Nat.le_refl _
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          rfl, ?_, ?_⟩
        · exact le_rfl
        · dsimp only
          rw [hlocPriorA, readWindow_reg]
          omega
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, ?_, ?_⟩
        · dsimp only
          omega
        · dsimp only
          rw [hlocPriorB, readWindow_reg]
  · intro tc htc
    simp only [ramItypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_, Or.inr ?_⟩
      · dsimp only
        rw [hlocRamPush, hlocRamPrior]
      · exact le_rfl
      · dsimp only
        rw [hlocRamPrior, readWindow_ram]
        simp only [Nat.add_zero]
        exact Nat.le_refl _
      · dsimp only
        rw [tr, hlocRamPush, writeOffset_ram]
    · refine ⟨?_, ?_, ?_, Or.inl ⟨rfl, tb⟩⟩
      · dsimp only
        rw [hlocReadB, hlocPriorB]
      · dsimp only
        omega
      · dsimp only
        rw [hlocPriorB, readWindow_reg]
    · refine ⟨?_, ?_, ?_, Or.inr ?_⟩
      · dsimp only
        rw [aPushLoc, hlocPriorA]
      · exact le_rfl
      · dsimp only
        rw [hlocPriorA, readWindow_reg]
        omega
      · dsimp only
        rw [aPushTime, aPushLoc, writeOffset_reg]
  · have hpair : List.Pairwise
        (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
        (ramItypeTouches view access rf aPush) := by
      simp only [ramItypeTouches]
      refine List.Pairwise.cons ?_
        (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · dsimp only
          rw [tr, tb]
          omega
        · dsimp only
          rw [tr, aPushTime]
          omega
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl
        dsimp only
        rw [tb, aPushTime]
        omega
      · intro x hx
        simp only [List.not_mem_nil] at hx
    intro loc
    exact (List.Pairwise.sublist List.filter_sublist hpair).isChain
  · intro tc htc
    simp only [ramItypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl | rfl
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 1
        (by simp [ZMod.val_one]) (by omega) bounds.clk0 bounds.clk1
    · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 3 val_3_zmod_p
        (by omega) bounds.clk0 bounds.clk1
    · exact aPushClk

/-- The three independent timestamp facts used by a normal load: its generic RAM reader and the
destination/source-B register readers. -/
def LoadMemoryTimestampBounds (view : Trace.RowView (ZMod p))
    (access : Trace.RamAccessView (ZMod p)) : Prop :=
  ActiveMemoryTimestampFacts access.compareLow access.prevHigh access.prevLow
      access.diffLow access.diffHigh view.state.clk_high
      (view.state.clk_0_16 + view.state.clk_16_24 * 65536) ∧
    ITypeTimestampBounds view

/-- LoadX0 and stores use the same scalar timestamp facts; their I-type reader merely re-posts A
instead of committing a destination write. -/
abbrev ImmutableRamTimestampBounds (view : Trace.RowView (ZMod p))
    (access : Trace.RamAccessView (ZMod p)) : Prop :=
  LoadMemoryTimestampBounds view access

/-- Combine the retained RAM reader and ordinary I-type reader contracts into the timestamp
surface consumed by normal load rows. -/
theorem loadMemoryTimestampBounds_of_contracts {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (access : Input (ZMod p) → Output (ZMod p) → Trace.RamAccessView (ZMod p))
    (ramContract : CircuitRamAccessTimestampContract circuit view
      (fun input output => some (access input output)))
    (itypeContract : CircuitITypeTimestampContract circuit view)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ConstraintsHold
      (Environment.fromArray physical data))
    (guarantees : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ChannelGuarantees
      byteChannel.toRaw (Environment.fromArray physical data))
    (real : (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
      (Environment.fromArray physical data)) (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
        (Environment.fromArray physical data))).is_real = 1) :
    LoadMemoryTimestampBounds
      (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
        (Environment.fromArray physical data))
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
          (Environment.fromArray physical data)))
      (access (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
        (Environment.fromArray physical data))
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
          (Environment.fromArray physical data))) := by
  constructor
  · exact ramAccessTimestampFacts_of_contract circuit generation view
      (fun input output => some (access input output)) ramContract data physical
      constraints guarantees _ rfl real
  · exact itypeTimestampBounds_of_contract circuit generation view itypeContract data physical
      guarantees real

/-- Immutable I-type twin of `loadMemoryTimestampBounds_of_contracts`, used by `LoadX0` and all
four stores. -/
theorem immutableRamTimestampBounds_of_contracts {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (access : Input (ZMod p) → Output (ZMod p) → Trace.RamAccessView (ZMod p))
    (ramContract : CircuitRamAccessTimestampContract circuit view
      (fun input output => some (access input output)))
    (itypeContract : CircuitImmutableITypeTimestampContract circuit view)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ConstraintsHold
      (Environment.fromArray physical data))
    (guarantees : ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).operations.ChannelGuarantees
      byteChannel.toRaw (Environment.fromArray physical data))
    (real : (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
      (Environment.fromArray physical data)) (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
        (Environment.fromArray physical data))).is_real = 1) :
    ImmutableRamTimestampBounds
      (view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
        (Environment.fromArray physical data))
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
          (Environment.fromArray physical data)))
      (access (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput
        (Environment.fromArray physical data))
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput
          (Environment.fromArray physical data))) := by
  constructor
  · exact ramAccessTimestampFacts_of_contract circuit generation view
      (fun input output => some (access input output)) ramContract data physical
      constraints guarantees _ rfl real
  · exact immutableItypeTimestampBounds_of_contract circuit generation view itypeContract data physical
      guarantees real

/-- Construct the aligned timed carrier of any exact normal-load row. -/
theorem rowAligned_loadRam_of_shape {chip : SupportedChip p}
    (shape : LoadMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (timestamps : LoadMemoryTimestampBounds (decoded.toChipRow data).view
      (shape.access decoded data))
    (isRam : RamAccessIsRam (shape.access decoded data))
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32)
    (opb_lt : (decoded.toChipRow data).view.adapter.op_b[0].val < 32) :
    AlignsWith
        (alignedOf (decoded.ordinaryRowFacts data)
          (ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
            (decoded.ordinaryRowFacts data)
            (rtypeWriteMessage (decoded.toChipRow data).view)))
        (decoded.ordinaryRowFacts data) ∧
      (∀ tc ∈ ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeWriteMessage (decoded.toChipRow data).view),
        TouchOK (StateMsg.timeNat (decoded.ordinaryRowFacts data).statePull) tc.1 tc.2) ∧
      (∀ loc : MemLoc, List.IsChain
        (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
        ((ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeWriteMessage (decoded.toChipRow data).view)).filter
            (fun pq => MemoryMsg.locOf pq.2 = loc))) ∧
      (∀ tc ∈ ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeWriteMessage (decoded.toChipRow data).view),
        Channels.MemoryMsg.ClkBound tc.2) ∧
      (∀ tc ∈ ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeWriteMessage (decoded.toChipRow data).view),
        Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
          (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
            MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) := by
  let view := (decoded.toChipRow data).view
  let access := shape.access decoded data
  let rf := decoded.ordinaryRowFacts data
  have consumed := consumedMemoryMessages_eq_of_loadShape shape decoded data hchip real
  have produced := producedMemoryMessages_eq_of_loadShape shape decoded data hchip real
  obtain ⟨ramTimestamp, timestampA, timestampB⟩ := timestamps
  have hslots : ∀ tc ∈ ramItypeTouches view access rf (rtypeWriteMessage view),
      Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
        (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
          MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2 := by
    intro tc htc hclk hhigh
    simp only [ramItypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl | rfl
    · exact memoryTimeNat_lt_of_memoryAccessFacts
        (ramPriorMessage access) (ramPushMessage view access)
        access.compareLow access.prevHigh access.prevLow access.diffLow access.diffHigh
        view.state.clk_high
        (view.state.clk_0_16 + view.state.clk_16_24 * 65536)
        hclk (by simpa only [ramPriorMessage] using hhigh) ramTimestamp rfl rfl rfl rfl
    · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
        _ _ _ _ _ hclk timestampB rfl rfl rfl
    · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
        _ _ _ _ _ hclk timestampA rfl rfl rfl
  have hidxA : ((BitVec.ofNat 5 view.adapter.op_a.val).toNat : ZMod p) =
      view.adapter.op_a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show view.adapter.op_a.val < 2 ^ 5 by omega)]
    exact ZMod.natCast_zmod_val _
  refine rowAligned_ramItype (rtypeWriteMessage view) bounds real isRam opa_lt opb_lt
    rfl ?_ ?_ (MemoryMsg.locOf_register _ _ hidxA rfl rfl) ?_ ?_ hslots
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls, consumed]
    rfl
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes, produced]
  · exact timeNat_rtypeWriteMessage bounds
  · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p
      (by omega) bounds.clk0 bounds.clk1

/-- Construct the aligned timed carrier shared by LoadX0 and the four stores. -/
theorem rowAligned_immutableRam_of_shape {chip : SupportedChip p}
    (shape : ImmutableRamMemoryInteractionShape chip)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip)
    (real : (decoded.toChipRow data).view.is_real = 1)
    (bounds : ViewClockBounds (decoded.toChipRow data).view)
    (timestamps : ImmutableRamTimestampBounds (decoded.toChipRow data).view
      (shape.access decoded data))
    (isRam : RamAccessIsRam (shape.access decoded data))
    (opa_lt : (decoded.toChipRow data).view.adapter.op_a.val < 32)
    (opb_lt : (decoded.toChipRow data).view.adapter.op_b[0].val < 32) :
    AlignsWith
        (alignedOf (decoded.ordinaryRowFacts data)
          (ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
            (decoded.ordinaryRowFacts data)
            (rtypeReadBackMessage (decoded.toChipRow data).view
              (decoded.toChipRow data).view.adapter.op_a
              (decoded.toChipRow data).view.adapter.op_a_memory 4)))
        (decoded.ordinaryRowFacts data) ∧
      (∀ tc ∈ ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeReadBackMessage (decoded.toChipRow data).view
            (decoded.toChipRow data).view.adapter.op_a
            (decoded.toChipRow data).view.adapter.op_a_memory 4),
        TouchOK (StateMsg.timeNat (decoded.ordinaryRowFacts data).statePull) tc.1 tc.2) ∧
      (∀ loc : MemLoc, List.IsChain
        (fun a b : Touch p => MemoryMsg.timeNat a.2 < MemoryMsg.timeNat b.2)
        ((ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeReadBackMessage (decoded.toChipRow data).view
            (decoded.toChipRow data).view.adapter.op_a
            (decoded.toChipRow data).view.adapter.op_a_memory 4)).filter
              (fun pq => MemoryMsg.locOf pq.2 = loc))) ∧
      (∀ tc ∈ ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeReadBackMessage (decoded.toChipRow data).view
            (decoded.toChipRow data).view.adapter.op_a
            (decoded.toChipRow data).view.adapter.op_a_memory 4),
        Channels.MemoryMsg.ClkBound tc.2) ∧
      (∀ tc ∈ ramItypeTouches (decoded.toChipRow data).view (shape.access decoded data)
          (decoded.ordinaryRowFacts data)
          (rtypeReadBackMessage (decoded.toChipRow data).view
            (decoded.toChipRow data).view.adapter.op_a
            (decoded.toChipRow data).view.adapter.op_a_memory 4),
        Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
          (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
            MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2) := by
  let view := (decoded.toChipRow data).view
  let access := shape.access decoded data
  let rf := decoded.ordinaryRowFacts data
  let aPush := rtypeReadBackMessage view view.adapter.op_a view.adapter.op_a_memory 4
  have consumed := consumedMemoryMessages_eq_of_immutableRamShape shape decoded data hchip real
  have produced := producedMemoryMessages_eq_of_immutableRamShape shape decoded data hchip real
  obtain ⟨ramTimestamp, timestampA, timestampB⟩ := timestamps
  have hslots : ∀ tc ∈ ramItypeTouches view access rf aPush,
      Channels.MemoryMsg.ClkBound (tc : Touch p).1.1 →
        (tc : Touch p).1.1.clk_high.val < 2 ^ 24 →
          MemoryMsg.timeNat (tc : Touch p).1.1 < MemoryMsg.timeNat tc.2 := by
    intro tc htc hclk hhigh
    simp only [ramItypeTouches, List.mem_cons, List.not_mem_nil, or_false] at htc
    rcases htc with rfl | rfl | rfl
    · exact memoryTimeNat_lt_of_memoryAccessFacts
        (ramPriorMessage access) (ramPushMessage view access)
        access.compareLow access.prevHigh access.prevLow access.diffLow access.diffHigh
        view.state.clk_high
        (view.state.clk_0_16 + view.state.clk_16_24 * 65536)
        hclk (by simpa only [ramPriorMessage] using hhigh) ramTimestamp rfl rfl rfl rfl
    · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
        _ _ _ _ _ hclk timestampB rfl rfl rfl
    · exact TimeExtraction.memoryTimeNat_lt_of_activeTimestampBounds
        _ _ _ _ _ hclk timestampA rfl rfl rfl
  have hidxA : ((BitVec.ofNat 5 view.adapter.op_a.val).toNat : ZMod p) =
      view.adapter.op_a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show view.adapter.op_a.val < 2 ^ 5 by omega)]
    exact ZMod.natCast_zmod_val _
  refine rowAligned_ramItype aPush bounds real isRam opa_lt opb_lt rfl ?_ ?_
    (MemoryMsg.locOf_register _ _ hidxA rfl rfl) ?_ ?_ hslots
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPulls, consumed]
    rfl
  · rw [DecodedInstructionRow.ordinaryRowFacts_memPushes, produced]
    exact List.Perm.cons _ (List.Perm.swap _ _ [])
  · exact timeNat_rtypeReadBackMessage bounds _ _ val_4_zmod_p (by omega)
  · exact Channels.MemoryMsg.clkBound_of_cpuState_bounds _ _ _ 4 val_4_zmod_p
      (by omega) bounds.clk0 bounds.clk1

/-! ## Concrete Memory interaction shapes -/

/-! ### Per-chip boilerplate macros

The nine memory grounding modules instantiate the same generic transports, so their proof *bodies* are
byte-identical modulo the chip's name. Each macro takes the descriptor root (`loadByte`,
`storeWord`, …) and derives the `…ChipDescriptor_table` / `…Chip_viewOf_decoded` / `…Chip_*_env`
lemma names from it; the irregular LoadByte lemmas (`loadByteViewOf_decoded` and friends, named
before the `…Chip_` convention settled) keep their spelled-out bodies. Macros are not
declarations, so no statement, name, or axiom set moves. -/

/-- Rewrite a chip descriptor's component-level `Assumptions` to its folded row-input form. -/
scoped macro "chipAssumptionsIff " r:ident : tactic => do
  let tbl := Lean.mkIdent (.mkSimple (r.getId.toString ++ "ChipDescriptor_table"))
  `(tactic|
    (rw [$tbl:ident]
     unfold Component.CircuitAssumptions
     rw [$(Lean.mkIdent `circuitRowInputOf_eq_component):ident]
     rfl))

/-- Discharge an interaction-shape bundle's `access_eq` field at a literal chip descriptor. -/
scoped macro "chipShapeAccessEq" : tactic =>
  `(tactic|
    (intro decoded data hchip
     obtain ⟨chip, physical⟩ := decoded
     have hchip' : chip = _ := hchip
     subst hchip'
     rfl))

/-- Transport a chip's environment-level `ViewClockBounds` to the decoded-row boundary. -/
scoped macro "chipViewClockBounds " r:ident : tactic => do
  let s := r.getId.toString
  let tbl := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_table"))
  let vof := Lean.mkIdent (.mkSimple (s ++ "Chip_viewOf_decoded"))
  let bounds := Lean.mkIdent (.mkSimple (s ++ "Chip_viewClockBounds_env"))
  let (decoded, data) := (Lean.mkIdent `decoded, Lean.mkIdent `data)
  let (hchip, guarantees, real) :=
    (Lean.mkIdent `hchip, Lean.mkIdent `guarantees, Lean.mkIdent `real)
  `(tactic|
    (obtain ⟨chip, physical⟩ := $decoded
     have hchip' : chip = _ := $hchip
     subst hchip'
     rw [$tbl:ident] at $guarantees:ident
     rw [$vof:ident] at $real:ident ⊢
     exact $bounds:ident $data physical $guarantees $real))

/-- Transport a chip's environment-level memory timestamp bounds to the decoded-row boundary. -/
scoped macro "chipTimestampBounds " r:ident : tactic => do
  let s := r.getId.toString
  let tbl := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_table"))
  let vof := Lean.mkIdent (.mkSimple (s ++ "Chip_viewOf_decoded"))
  let raof := Lean.mkIdent (.mkSimple (s ++ "Chip_ramAccessOf_decoded"))
  let bounds := Lean.mkIdent (.mkSimple (s ++ "Chip_timestampBounds_env"))
  let (decoded, data, hchip) := (Lean.mkIdent `decoded, Lean.mkIdent `data, Lean.mkIdent `hchip)
  let (constraints, guarantees, real) :=
    (Lean.mkIdent `constraints, Lean.mkIdent `guarantees, Lean.mkIdent `real)
  `(tactic|
    (obtain ⟨chip, physical⟩ := $decoded
     have hchip' : chip = _ := $hchip
     subst hchip'
     rw [$tbl:ident] at $constraints:ident $guarantees:ident
     rw [$vof:ident] at $real:ident ⊢
     rw [$raof:ident]
     exact $bounds:ident $data physical $constraints $guarantees $real))

/-- Transport a chip's environment-level `RamAccessIsRam` to the decoded-row boundary. -/
scoped macro "chipIsRam " r:ident : tactic => do
  let s := r.getId.toString
  let tbl := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_table"))
  let vof := Lean.mkIdent (.mkSimple (s ++ "Chip_viewOf_decoded"))
  let raof := Lean.mkIdent (.mkSimple (s ++ "Chip_ramAccessOf_decoded"))
  let isRam := Lean.mkIdent (.mkSimple (s ++ "Chip_isRam_env"))
  let (decoded, data, hchip) := (Lean.mkIdent `decoded, Lean.mkIdent `data, Lean.mkIdent `hchip)
  let (constraints, real) := (Lean.mkIdent `constraints, Lean.mkIdent `real)
  `(tactic|
    (obtain ⟨chip, physical⟩ := $decoded
     have hchip' : chip = _ := $hchip
     subst hchip'
     rw [$tbl:ident] at $constraints:ident
     rw [$vof:ident] at $real:ident
     rw [$raof:ident]
     exact $isRam:ident $data physical $constraints $real))

/-- Fold a decoded row's view down to the chip's opaque `circuitRowViewOf` projection. -/
scoped macro "chipViewOfDecoded " r:ident : tactic => do
  let s := r.getId.toString
  let tbl := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_table"))
  let vw := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_view"))
  `(tactic|
    (rw [DecodedInstructionRow.toChipRow_view]
     simp only [$tbl:ident, $vw:ident]
     unfold $(Lean.mkIdent `circuitRowViewOf):ident
     rfl))

/-- RAM companion of `chipViewOfDecoded`. -/
scoped macro "chipRamAccessOfDecoded " r:ident : tactic => do
  let s := r.getId.toString
  let tbl := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_table"))
  let ra := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_ramAccess"))
  `(tactic|
    (unfold $(Lean.mkIdent `decodedRamAccess):ident
     rw [DecodedInstructionRow.toChipRow_ramAccess]
     simp only [$tbl:ident, $ra:ident, Option.getD_some]
     unfold $(Lean.mkIdent `circuitRamAccessOf):ident
     rfl))

/-- Read a chip's `ViewClockBounds` off its retained CPU-state time contract. -/
scoped macro "chipViewClockBoundsEnv " r:ident : tactic => do
  let s := r.getId.toString
  let ns := Lean.Name.mkSimple (s.capitalize ++ "Chip")
  let (circ, rv) := (Lean.mkIdent (ns ++ `circuit), Lean.mkIdent (ns ++ `rowView))
  let generation := Lean.mkIdent (ns ++ `generation)
  let contract := Lean.mkIdent (ns ++ `cpuStateTimeContract)
  let (data, physical) := (Lean.mkIdent `data, Lean.mkIdent `physical)
  let (guarantees, real) := (Lean.mkIdent `guarantees, Lean.mkIdent `real)
  `(tactic|
    (rw [$(Lean.mkIdent `circuitRowViewOf_eq):ident] at $real:ident ⊢
     exact viewClockBounds_of_cpuStateContract $circ $generation $rv $contract $data $physical
       $guarantees $real))

/-- Read a chip's `RamAccessIsRam` off its retained address contract; `sel` is the chip's
`is_real` selector, spelled either as a named projection or as an explicit lambda. -/
scoped macro "chipIsRamEnv " r:ident sel:term : tactic => do
  let s := r.getId.toString
  let ns := Lean.Name.mkSimple (s.capitalize ++ "Chip")
  let generation := Lean.mkIdent (ns ++ `generation)
  let (circ, rv) := (Lean.mkIdent (ns ++ `circuit), Lean.mkIdent (ns ++ `rowView))
  let rav := Lean.mkIdent (ns ++ `ramAccessView)
  let contract := Lean.mkIdent (ns ++ `ramAddressContract)
  let (data, physical) := (Lean.mkIdent `data, Lean.mkIdent `physical)
  let (constraints, real) := (Lean.mkIdent `constraints, Lean.mkIdent `real)
  `(tactic|
    (rw [$(Lean.mkIdent `circuitRowViewOf_eq):ident] at $real:ident
     rw [$(Lean.mkIdent `circuitRamAccessOf_eq):ident]
     exact ramAccessIsRam_of_addressContract $circ $generation
       (fun input cols => some ($rav input cols))
       $sel $contract $data $physical $constraints
       (by simpa only [$rv:ident] using $real) _ rfl))

/-- Discharge a normal load's `Assumptions` from its folded base/immediate/RAM premises. -/
scoped macro "chipLoadAssumptionsEnv " r:ident : tactic => do
  let s := r.getId.toString
  let ns := Lean.Name.mkSimple (s.capitalize ++ "Chip")
  let (assumptions, rv) := (Lean.mkIdent (ns ++ `Assumptions), Lean.mkIdent (ns ++ `rowView))
  let rav := Lean.mkIdent (ns ++ `ramAccessView)
  let opB := Lean.mkIdent (ns ++ `Inputs ++ `op_b_val)
  let opC := Lean.mkIdent (ns ++ `Inputs ++ `op_c_imm)
  let (base, immediate, ram) :=
    (Lean.mkIdent `base, Lean.mkIdent `immediate, Lean.mkIdent `ram)
  `(tactic|
    (rw [$(Lean.mkIdent `circuitRowViewOf_eq_typed):ident] at $base:ident $immediate:ident
     rw [$(Lean.mkIdent `circuitRamAccessOf_eq_typed):ident] at $ram:ident
     unfold $assumptions:ident
     refine ⟨?_, ?_, ?_⟩
     · simpa only [$opB:ident, $rv:ident, Circuits.Types.ITypeReader.toAdapterView] using $base
     · simpa only [$opC:ident, $rv:ident, Circuits.Types.ITypeReader.toAdapterView] using $immediate
     · simpa only [$rav:ident] using $ram))

/-- Peel a chip's exposed Memory interaction list down to `layout`'s message constructors. The
per-chip closing `simp only` over the message projections stays at the call site: its lemma list
is what differs between the register-writing loads, `LoadX0`, and the stores. -/
scoped macro "chipMemoryValues " field:ident r:ident layout:ident : tactic => do
  let s := r.getId.toString
  let ns := Lean.Name.mkSimple (s.capitalize ++ "Chip")
  let inputs := Lean.mkIdent (ns ++ `Inputs)
  let (main, iwm) :=
    (Lean.mkIdent (ns ++ `main), Lean.mkIdent (ns ++ `interactionsWith_memory_eq))
  let emi := Lean.mkIdent (ns ++ `exposedMemoryInteractions)
  let env := Lean.mkIdent `env
  `(tactic|
    (rw [Operations.interactionValuesWith_eq_map, Component.interactionsWith_eq]
     change List.map (AbstractInteraction.eval $env)
         ((($main (varFromOffset $inputs 0)).operations
           (size $inputs)).interactionsWith (memoryChannel (p := $field)).toRaw) = _
     rw [$iwm:ident]
     simp only [$emi:ident, $layout:ident, List.map_cons, List.map_nil,
       TypedInteraction.pulledIfValue_raw, TypedInteraction.pushedIfValue_raw,
       Channel.eval_pulledIf, Channel.eval_pushedIf, eval_registerMemoryMessage]))

/-- Lift a chip's evaluated Memory list to the folded decoded-row boundary against `layout`. -/
scoped macro "chipTypedMemoryInteractions " field:ident r:ident layout:ident : tactic => do
  let s := r.getId.toString
  let ns := Lean.Name.mkSimple (s.capitalize ++ "Chip")
  let generation := Lean.mkIdent (ns ++ `generation)
  let (circ, inputs) := (Lean.mkIdent (ns ++ `circuit), Lean.mkIdent (ns ++ `Inputs))
  let desc := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor"))
  let tbl := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_table"))
  let vw := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_view"))
  let ra := Lean.mkIdent (.mkSimple (s ++ "ChipDescriptor_ramAccess"))
  let values := Lean.mkIdent (.mkSimple (s ++ "Chip_memoryInteractionValues_eq"))
  let (decoded, data, hchip) := (Lean.mkIdent `decoded, Lean.mkIdent `data, Lean.mkIdent `hchip)
  `(tactic|
    (apply $(Lean.mkIdent `typedMemoryInteractions_of_values):ident $desc $layout ?_
       $decoded $data $hchip
     intro env
     have inputEq : Eval.eval env (varFromOffset $inputs 0) =
         ({ circuit := $circ (p := $field), Assumptions := ($circ (p := $field)).Assumptions, generation := $generation } : Component (ZMod $field)).rowInput env :=
       eval_varFromOffset_valueFromOffset $inputs 0 env
     have outputEq : Eval.eval env
         (($circ (p := $field)).output (varFromOffset $inputs 0) (size $inputs)) =
         ({ circuit := $circ (p := $field), Assumptions := ($circ (p := $field)).Assumptions, generation := $generation } : Component (ZMod $field)).rowOutput env := by
       simp only [Component.rowOutput, circuit_norm]
     simp only [$tbl:ident, $vw:ident, $ra:ident, Option.getD_some]
     rw [← inputEq, ← outputEq]
     exact $values:ident env))

/-- An inert default used only to totalize the descriptor-independent shape projection. Concrete
memory descriptors immediately rewrite their registered projection to `some`; no theorem treats
this value as an authenticated RAM access. -/
def zeroRamAccess : Trace.RamAccessView (ZMod p) :=
  ⟨0, 0, 0, 0, 0, #v[0, 0, 0], #v[0, 0, 0, 0], #v[0, 0, 0, 0]⟩

noncomputable def decodedRamAccess (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p)) : Trace.RamAccessView (ZMod p) :=
  (decoded.toChipRow data).ramAccess.getD zeroRamAccess

/-- Opaque typed input of a completed circuit. This is the safe projection boundary for facts that
depend only on the committed input: its explicit result type prevents `whnf` from normalizing the
completed output merely to discover a field of the input. -/
@[irreducible] noncomputable def circuitRowInputOf {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (env : Environment (ZMod p)) : Input (ZMod p) :=
  ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput env

/-- Opaque typed output paired with `circuitRowInputOf`. -/
@[irreducible] noncomputable def circuitRowOutputOf {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (env : Environment (ZMod p)) : Output (ZMod p) :=
  ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput env

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem circuitRowInputOf_eq_component {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (env : Environment (ZMod p)) :
    circuitRowInputOf circuit generation env =
      ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput env := by
  unfold circuitRowInputOf
  rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem circuitRowOutputOf_eq_component {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (env : Environment (ZMod p)) :
    circuitRowOutputOf circuit generation env =
      ({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput env := by
  unfold circuitRowOutputOf
  rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem circuitRowInputOf_eq_eval {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (env : Environment (ZMod p)) :
    circuitRowInputOf circuit generation env =
      Eval.eval env (varFromOffset (F := ZMod p) Input 0) := by
  rw [circuitRowInputOf_eq_component]
  exact (eval_varFromOffset_valueFromOffset Input 0 env).symm

/-- Transport a semantic row fact from a literal supported-chip descriptor to the opaque typed
input/output projections. Keeping `kind` and `circuit` as variables prevents dependent unification
from reducing a completed concrete circuit. -/
theorem chipSpec_of_literalDescriptor
    (kind : ChipKind p)
    (circuit : @GeneralFormalCircuit (ZMod p) kind.Inputs kind.Cols inferInstance
      kind.provableInputs kind.provableCols)
    (generation : @WitnessGeneration.Generation (ZMod p) inferInstance kind.Inputs kind.provableInputs)
    (specEq : @GeneralFormalCircuit.Spec (ZMod p) kind.Inputs kind.Cols inferInstance
      kind.provableInputs kind.provableCols circuit = kind.chipSpec)
    (id : InstructionChipId)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (h : ((⟨id, kind, circuit, generation, specEq⟩ : SupportedChip p).decodeRow
      data physical).chipSpec data) :
    kind.chipSpec
      (@circuitRowInputOf p inferInstance kind.Inputs kind.Cols
        kind.provableInputs kind.provableCols circuit generation
        (Environment.fromArray physical data))
      (@circuitRowOutputOf p inferInstance kind.Inputs kind.Cols
        kind.provableInputs kind.provableCols circuit generation
        (Environment.fromArray physical data))
      data := by
  let : ProvableType kind.Inputs := kind.provableInputs
  let : ProvableType kind.Cols := kind.provableCols
  rw [circuitRowInputOf_eq_component, circuitRowOutputOf_eq_component]
  exact h

/-- `advanceReady` companion to `chipSpec_of_literalDescriptor`. -/
theorem advanceReady_of_literalDescriptor
    (kind : ChipKind p)
    (circuit : @GeneralFormalCircuit (ZMod p) kind.Inputs kind.Cols inferInstance
      kind.provableInputs kind.provableCols)
    (generation : @WitnessGeneration.Generation (ZMod p) inferInstance kind.Inputs kind.provableInputs)
    (specEq : @GeneralFormalCircuit.Spec (ZMod p) kind.Inputs kind.Cols inferInstance
      kind.provableInputs kind.provableCols circuit = kind.chipSpec)
    (id : InstructionChipId)
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (program : GuestProgram) (state : SailState)
    (h : kind.advanceReady
      (@circuitRowInputOf p inferInstance kind.Inputs kind.Cols
        kind.provableInputs kind.provableCols circuit generation
        (Environment.fromArray physical data))
      (@circuitRowOutputOf p inferInstance kind.Inputs kind.Cols
        kind.provableInputs kind.provableCols circuit generation
        (Environment.fromArray physical data))
      program state) :
    ((⟨id, kind, circuit, generation, specEq⟩ : SupportedChip p).decodeRow
      data physical).kind.advanceReady
      ((⟨id, kind, circuit, generation, specEq⟩ : SupportedChip p).decodeRow
        data physical).inputs
      ((⟨id, kind, circuit, generation, specEq⟩ : SupportedChip p).decodeRow
        data physical).cols
      program state := by
  let : ProvableType kind.Inputs := kind.provableInputs
  let : ProvableType kind.Cols := kind.provableCols
  rw [circuitRowInputOf_eq_component, circuitRowOutputOf_eq_component] at h
  exact h

/-- Opaque evaluation spelling shared by concrete memory chips. Keeping a completed chip's output
folded is essential at the dependent decoder boundary: unification must not normalize the whole
`GeneralFormalCircuit` merely to compare two row-view expressions. -/
@[irreducible] noncomputable def circuitRowViewOf {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (env : Environment (ZMod p)) : Trace.RowView (ZMod p) :=
  view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput env)
    (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput env)

/-- Opaque evaluated RAM projection paired with `circuitRowViewOf`. -/
@[irreducible] noncomputable def circuitRamAccessOf {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (access : Input (ZMod p) → Output (ZMod p) → Trace.RamAccessView (ZMod p))
    (env : Environment (ZMod p)) : Trace.RamAccessView (ZMod p) :=
  access (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput env)
    (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput env)

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem circuitRowViewOf_eq {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (env : Environment (ZMod p)) :
    circuitRowViewOf circuit generation view env =
      view (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput env)
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput env) := by
  unfold circuitRowViewOf
  rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
theorem circuitRamAccessOf_eq {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (access : Input (ZMod p) → Output (ZMod p) → Trace.RamAccessView (ZMod p))
    (env : Environment (ZMod p)) :
    circuitRamAccessOf circuit generation access env =
      access (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowInput env)
        (({ circuit := circuit, Assumptions := (circuit).Assumptions, generation } : Component (ZMod p)).rowOutput env) := by
  unfold circuitRamAccessOf
  rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- Rewrite a folded row view to the opaque typed input/output projections without exposing the
completed circuit. -/
theorem circuitRowViewOf_eq_typed {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (view : Input (ZMod p) → Output (ZMod p) → Trace.RowView (ZMod p))
    (env : Environment (ZMod p)) :
    circuitRowViewOf circuit generation view env =
      view (circuitRowInputOf circuit generation env) (circuitRowOutputOf circuit generation env) := by
  rw [circuitRowViewOf_eq, circuitRowInputOf_eq_component, circuitRowOutputOf_eq_component]

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- RAM-access companion to `circuitRowViewOf_eq_typed`. -/
theorem circuitRamAccessOf_eq_typed {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (generation : WitnessGeneration.Generation (ZMod p) Input)
    (access : Input (ZMod p) → Output (ZMod p) → Trace.RamAccessView (ZMod p))
    (env : Environment (ZMod p)) :
    circuitRamAccessOf circuit generation access env =
      access (circuitRowInputOf circuit generation env) (circuitRowOutputOf circuit generation env) := by
  rw [circuitRamAccessOf_eq, circuitRowInputOf_eq_component, circuitRowOutputOf_eq_component]

/-- Lift a descriptor-level equality for evaluated Memory interactions to the exact typed
decoded-row boundary. The proof rewrites only the folded `view`/`ramAccess` decoder interfaces, so
concrete memory chips never unfold the large dependent `decodeRow` term. -/
theorem typedMemoryInteractions_of_values (chip : SupportedChip p)
    (layout : Trace.RowView (ZMod p) → Trace.RamAccessView (ZMod p) →
      List (TypedInteraction (memoryChannel (p := p))))
    (values : ∀ env : Environment (ZMod p),
      chip.table.operations.interactionValuesWith memoryChannel.toRaw env =
        (layout
          (chip.kind.view (chip.table.rowInput env) (chip.table.rowOutput env))
          ((chip.kind.ramAccess
            (chip.table.rowInput env) (chip.table.rowOutput env)).getD
              zeroRamAccess)).map TypedInteraction.raw)
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = chip) :
    decoded.interactionsWith data memoryChannel =
      layout (decoded.toChipRow data).view (decodedRamAccess decoded data) := by
  rw [DecodedInstructionRow.toChipRow_view]
  unfold decodedRamAccess
  rw [DecodedInstructionRow.toChipRow_ramAccess]
  obtain ⟨actualChip, physical⟩ := decoded
  have hchip' : actualChip = chip := hchip
  subst hchip'
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [DecodedInstructionRow.interactionsWith_raw]
  simpa only [DecodedInstructionRow.environment] using
    values (Environment.fromArray physical data)

end MemoryShape
end SP1Clean.Soundness
