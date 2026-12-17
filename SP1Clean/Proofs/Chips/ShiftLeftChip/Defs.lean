module

import ToClean.Gadgets.Equality
import SP1Clean.Semantics.Specs.Chips.ShiftLeft
public import SP1Clean.Proofs.Chips.ShiftLeftChip.Populate
public import SP1Clean.Proofs.Operations.ShiftLeftOperation.Core
public import SP1Clean.Circuits.Gadgets.U16MSB
public import SP1Clean.Native.Readers.CPUState.ChannelProjection
public import SP1Clean.Native.Readers.ALUTypeReader
public import SP1Clean.Native.Readers.RegisterWrite
public import SP1Clean.Circuits.Channels.Channels
public import Clean.Circuit.Basic
public import Clean.Circuit.Subcircuit
public import Clean.Circuit.Channel
import Clean.Utils.Tactics.ProvableStructDeriving
import ToClean.Circuit.InteractionRecovery

/-! # The ShiftLeft chip row as a GeneralFormalCircuit

SLL/SLLW share shift-amount bits, power encodings, a byte-shift selector, limb decomposition and
sign extension. The public RV64 contract lives in `Semantics/Specs/Chips/ShiftLeft.lean`.

The circuit composes CPU, ALU reader, register-write and shift assertions. Opcode selectors are
explicit inputs, activity is their sum, and Clean's witness IR generates the shift columns.
Released Rust comparisons check complete rows, assertions and interactions.
-/

public section

namespace SP1Clean.ShiftLeftChip

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- The two physical ALU reader operands are canonical 64-bit words. Lives here (not in `Formal`) so
the per-op `Soundness/<Op>.lean` split files can import it without a cycle through `Formal`. -/
@[expose] def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_val

/-! ### Folded witness prefix -/

/-- Witness variables grouped in their physical allocation order. -/
structure WitnessVars (F : Type) where
  /-- The four output limbs. -/
  a : Word (Expression F)
  /-- The low six bits of the shift amount. -/
  cBits : Vector (Expression F) 6
  /-- Partial powers of two for a shift inside a limb. -/
  v : Vector (Expression F) 3
  /-- One-hot selectors for the whole-limb shift. -/
  shiftU16 : Word (Expression F)
  /-- Low parts of the split input limbs. -/
  lowerLimb : Word (Expression F)
  /-- High parts of the split input limbs. -/
  higherLimb : Word (Expression F)
  /-- Recombined limbs before the whole-limb shift. -/
  limbResult : Word (Expression F)
  /-- Sign of the word result. -/
  sllwMsb : Vector (Expression F) 1
  /-- Immediate flag for the word variant. -/
  sllwImm : Vector (Expression F) 1

/-- Allocate the shift witness in the same order as the exported row. -/
@[expose, circuit_norm] def witnessPrefix (input : Var Inputs (ZMod p)) :
    Circuit (ZMod p) (WitnessVars (ZMod p)) := fun offset =>
  let a := varFromOffset (Vector · 4) offset
  let c_bits := varFromOffset (Vector · 6) (offset + 4)
  let v := varFromOffset (Vector · 3) (offset + 4 + 6)
  let shift_u16 := varFromOffset (Vector · 4) (offset + 4 + 6 + 3)
  let lower_limb := varFromOffset (Vector · 4) (offset + 4 + 6 + 3 + 4)
  let higher_limb := varFromOffset (Vector · 4) (offset + 4 + 6 + 3 + 4 + 4)
  let limb_result := varFromOffset (Vector · 4) (offset + 4 + 6 + 3 + 4 + 4 + 4)
  let sllw_msb := varFromOffset (Vector · 1) (offset + 4 + 6 + 3 + 4 + 4 + 4 + 4)
  let sllw_imm := varFromOffset (Vector · 1) (offset + 4 + 6 + 3 + 4 + 4 + 4 + 4 + 1)
  (⟨a, c_bits, v, shift_u16, lower_limb, higher_limb, limb_result, sllw_msb, sllw_imm⟩,
    [ .witness 4 (populateAIR input.adapter.op_b_memory.prev_value
        input.adapter.op_c_memory.prev_value[0] #v[input.isSll, input.isSllw]),
      .witness 6 (cBitsIR input.adapter.op_c_memory.prev_value[0]),
      .witness 3 (vPowersIR input.adapter.op_c_memory.prev_value[0]),
      .witness 4 (shiftU16IR input.adapter.op_c_memory.prev_value[0] #v[input.isSll, input.isSllw]),
      .witness 4 (lowerLimbIR input.adapter.op_b_memory.prev_value
        input.adapter.op_c_memory.prev_value[0]),
      .witness 4 (higherLimbIR input.adapter.op_b_memory.prev_value
        input.adapter.op_c_memory.prev_value[0]),
      .witness 4 (limbResultIR input.adapter.op_b_memory.prev_value
        input.adapter.op_c_memory.prev_value[0]),
      .witness 1 (sllwMsbIR input.adapter.op_b_memory.prev_value
        input.adapter.op_c_memory.prev_value[0] #v[input.isSll, input.isSllw]),
      .witness 1 (sllwImmIR input.isSllw input.adapter.imm_c) ])

omit [Fact (2 ^ 17 < p)] in
private theorem witnessListSubcircuitsConsistent
    (offset : ℕ) (c0 : WitgenIR (ZMod p) 4) (c1 : WitgenIR (ZMod p) 6)
    (c2 : WitgenIR (ZMod p) 3) (c3 c4 c5 c6 : WitgenIR (ZMod p) 4)
    (c7 : WitgenIR (ZMod p) 1) (c8 : WitgenIR (ZMod p) 1) :
    Operations.SubcircuitsConsistent offset
      [.witness 4 c0, .witness 6 c1, .witness 3 c2, .witness 4 c3,
       .witness 4 c4, .witness 4 c5, .witness 4 c6, .witness 1 c7,
       .witness 1 c8] := by
  simp only [Operations.SubcircuitsConsistent, Operations.forAll, true_and]

omit [Fact (2 ^ 17 < p)] in
private theorem witnessListChannelsLawful
    (c0 : WitgenIR (ZMod p) 4) (c1 : WitgenIR (ZMod p) 6)
    (c2 : WitgenIR (ZMod p) 3) (c3 c4 c5 c6 : WitgenIR (ZMod p) 4)
    (c7 : WitgenIR (ZMod p) 1) (c8 : WitgenIR (ZMod p) 1) :
    Operations.ChannelsLawful
      [.witness 4 c0, .witness 6 c1, .witness 3 c2, .witness 4 c3,
       .witness 4 c4, .witness 4 c5, .witness 4 c6, .witness 1 c7,
       .witness 1 c8] [] := by
  simp only [Operations.ChannelsLawful,
    Operations.subcircuitChannelsWithGuarantees_witness,
    Operations.subcircuitChannelsWithGuarantees_nil, List.nil_subset, true_and,
    Operations.InChannelsOrGuarantees, Operations.forAllNoOffset,
    Operations.SubcircuitChannelsLawful, Operations.subcircuits_witness,
    Operations.subcircuits_nil, List.not_mem_nil, false_implies]
  exact ⟨fun _ => trivial, fun _ => trivial⟩

omit [Fact (2 ^ 17 < p)] in
private theorem witnessPrefixSubcircuitsConsistent
    (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((witnessPrefix input).operations offset).SubcircuitsConsistent offset := by
  unfold witnessPrefix Circuit.operations
  exact witnessListSubcircuitsConsistent offset _ _ _ _ _ _ _ _ _

omit [Fact (2 ^ 17 < p)] in
private theorem witnessPrefixChannelsLawful (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((witnessPrefix input).operations offset).ChannelsLawful [] := by
  unfold witnessPrefix Circuit.operations
  exact witnessListChannelsLawful _ _ _ _ _ _ _ _ _

/-- The witness segment has a fixed width and emits no channel interactions. -/
instance witnessPrefixExplicit (input : Var Inputs (ZMod p)) :
    ExplicitCircuit (witnessPrefix input) where
  output offset := (witnessPrefix input offset).1
  localLength _ := 31
  operations offset := (witnessPrefix input offset).2
  output_eq _ := rfl
  localLength_eq _ := by rfl
  operations_eq _ := rfl
  subcircuitsConsistent := by exact witnessPrefixSubcircuitsConsistent input
  channelsWithGuarantees _ := []
  channelsLawful := by exact witnessPrefixChannelsLawful input

/-- The ALU-reader input expressed over the opaque witness-prefix result. -/
@[expose, circuit_norm] def postWitnessReaderInput (input : Var Inputs (ZMod p))
    (witnesses : WitnessVars (ZMod p)) : Var Readers.ALUTypeReader.Inputs (ZMod p) :=
  let gate := input.isSll + input.isSllw
  ⟨input.adapter, gate, gate, input.state.clk_high,
    input.state.clk_0_16 + input.state.clk_16_24 * 65536, input.state.pc,
    input.isSll * (6 : Expression (ZMod p)) +
      input.isSllw * (21 : Expression (ZMod p)),
    witnesses.a[0], witnesses.a[1], witnesses.a[2], witnesses.a[3]⟩

/-- The post-witness circuit body. Naming this pure composition keeps the large assertion tail folded
while structural consumers select the early reader boundary. -/
@[expose, circuit_norm] def postWitness (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p)) :
    Circuit (ZMod p) (Var Columns (ZMod p)) := do
  let a := witnesses.a
  let c_bits := witnesses.cBits
  let v := witnesses.v
  let shift_u16 := witnesses.shiftU16
  let lower_limb := witnesses.lowerLimb
  let higher_limb := witnesses.higherLimb
  let limb_result := witnesses.limbResult
  let sllw_msb := witnesses.sllwMsb
  let is_sll := input.isSll; let is_sllw := input.isSllw
  let is_sllw_imm := witnesses.sllwImm[0]
  let gate := is_sll + is_sllw
  assertion U16MSBOperation.circuit ⟨a[1], ⟨sllw_msb[0]⟩, is_sllw⟩
  let _ ← Readers.ALUTypeReader.circuit (postWitnessReaderInput input witnesses)
  -- The write follows shift placement so the result's derived limb bounds discharge its range
  -- requirement. The access occurs four ticks after the row's base clock.
  assertion Readers.RegisterWrite.circuit
    ⟨input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 4,
     input.adapter.op_a, a, gate⟩
  -- Keep the activity constraint shallow for Clean's channel-law proof.
  assertZero (input.is_real * (input.is_real - 1))
  -- shorthands for the committed column expressions (pure lets — no operations emitted)
  let b0 := c_bits[0]; let b1 := c_bits[1]; let b2 := c_bits[2]
  let b3 := c_bits[3]; let b4 := c_bits[4]; let b5 := c_bits[5]
  let bitShift := b0 * 1 + b1 * 2 + b2 * 4 + b3 * 8
  let shamt := bitShift + b4 * 16 + b5 * 32
  let e32 := (input.adapter.op_c_memory.prev_value[0] - shamt) * Expression.const ((64 : ZMod p)⁻¹)
  -- The selector booleans complete the parent constraints; the shift tail is bundled below.
  is_sll * (is_sll - 1) === 0
  is_sllw * (is_sllw - 1) === 0
  let cols : Var Columns (ZMod p) :=
    ⟨input.state, input.adapter, a, c_bits, v[0], v[1], v[2], shift_u16,
      lower_limb, higher_limb, limb_result, ⟨sllw_msb[0]⟩, is_sll, is_sllw, is_sllw_imm⟩
  assertion ShiftLeftCore.circuit cols
  -- ## The nine byte-range pulls (gated by `gate = is_sll + is_sllw`); **raw** value (`toRaw` (gated post-#398))
  byteChannel.pullIf gate
    (⟨6, e32, Expression.const ((10 : ℕ) : ZMod p), 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, lower_limb[0], 16 - bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, higher_limb[0], bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, lower_limb[1], 16 - bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, higher_limb[1], bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, lower_limb[2], 16 - bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, higher_limb[2], bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, lower_limb[3], 16 - bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, higher_limb[3], bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  return cols

/-- Generate the shift columns, compose the reader and shift assertions, and emit the nine
activity-gated byte-range pulls. Soundness covers arbitrary satisfying assignments. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) (Var Columns (ZMod p)) := do
  let _ ← Readers.CPUState.circuit
    ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]], 8, input.is_real⟩
  let witnesses ← witnessPrefix input
  postWitness input witnesses

omit [Fact (2 ^ 17 < p)] in
private theorem subcircuitMem_bind_left {F α β} [FiniteField F]
    {subOffset : ℕ} {sub : Subcircuit F subOffset}
    (left : Circuit F α) (right : α → Circuit F β) (offset : ℕ)
    (mem : ⟨subOffset, sub⟩ ∈ (left.operations offset).subcircuits) :
    ⟨subOffset, sub⟩ ∈ ((left >>= right).operations offset).subcircuits := by
  rw [Circuit.bind_operations_eq, Operations.subcircuits_append, List.mem_append]
  exact Or.inl mem

omit [Fact (2 ^ 17 < p)] in
private theorem subcircuitMem_bind_right {F α β} [FiniteField F]
    {subOffset : ℕ} {sub : Subcircuit F subOffset}
    (left : Circuit F α) (right : α → Circuit F β) (offset : ℕ)
    (mem : ⟨subOffset, sub⟩ ∈
      ((right (left.output offset)).operations (offset + left.localLength offset)).subcircuits) :
    ⟨subOffset, sub⟩ ∈ ((left >>= right).operations offset).subcircuits := by
  rw [Circuit.bind_operations_eq, Operations.subcircuits_append, List.mem_append]
  exact Or.inr mem

omit [Fact (2 ^ 17 < p)] in
private theorem subcircuitMem_bind_right_zero {F α β} [FiniteField F]
    {subOffset : ℕ} {sub : Subcircuit F subOffset}
    (left : Circuit F α) (right : α → Circuit F β) (offset : ℕ)
    (hlen : left.localLength offset = 0)
    (mem : ⟨subOffset, sub⟩ ∈
      ((right (left.output offset)).operations offset).subcircuits) :
    ⟨subOffset, sub⟩ ∈ ((left >>= right).operations offset).subcircuits := by
  rw [Circuit.bind_operations_eq, Operations.subcircuits_append, List.mem_append]
  exact Or.inr (by simpa only [hlen, Nat.add_zero] using mem)

omit [Fact (2 ^ 17 < p)] in
private theorem constraintMem_bind_left {F α β} [FiniteField F]
    {e : Expression F} (left : Circuit F α) (right : α → Circuit F β) (offset : ℕ)
    (mem : e ∈ (left.operations offset).constraints) :
    e ∈ ((left >>= right).operations offset).constraints := by
  rw [Circuit.bind_operations_eq, Operations.constraints_append, List.mem_append]
  exact Or.inl mem

omit [Fact (2 ^ 17 < p)] in
private theorem constraintMem_bind_right {F α β} [FiniteField F]
    {e : Expression F} (left : Circuit F α) (right : α → Circuit F β) (offset : ℕ)
    (mem : e ∈
      ((right (left.output offset)).operations
        (offset + left.localLength offset)).constraints) :
    e ∈ ((left >>= right).operations offset).constraints := by
  rw [Circuit.bind_operations_eq, Operations.constraints_append, List.mem_append]
  exact Or.inr mem

omit [Fact (2 ^ 17 < p)] in
private theorem equalityAssertionConstraint_mem
    (x y : Expression (ZMod p)) (offset : ℕ) :
    x - y ∈ ((x === y).operations offset).constraints := by
  simpa only [HasAssertEq.assert_eq, Expression.assertEquals,
    assertion, subcircuitWithAssertion, Circuit.operations, Operations.constraints_subcircuit,
    Operations.constraints_nil, List.append_nil, FormalAssertion.toSubcircuit,
    Operations.toNested_toFlat, Operations.constraints_toFlat,
    Gadgets.Equality.circuit] using Gadgets.Equality.sub_mem_constraints x y offset

omit [Fact (2 ^ 17 < p)] in
private theorem equalityAssertionLocalLength_eq
    (x y : Expression (ZMod p)) (offset : ℕ) :
    (x === y).localLength offset = 0 := by
  simp only [circuit_norm]

private theorem aluReader_mem_postWitness (input : Var Inputs (ZMod p))
    (witnesses : WitnessVars (ZMod p)) (offset : ℕ) :
    ⟨offset, Readers.ALUTypeReader.circuit.toSubcircuit offset
      (postWitnessReaderInput input witnesses)⟩ ∈
        ((postWitness input witnesses).operations offset).subcircuits := by
  unfold postWitness
  apply subcircuitMem_bind_right
  apply subcircuitMem_bind_left
  simp only [subcircuitWithAssertion, Circuit.operations,
    Operations.subcircuits_subcircuit, Operations.subcircuits_nil, List.mem_singleton,
    circuit_norm, Nat.add_zero]

/-- The exact ALU-reader input assembled after the folded 31-cell witness prefix. This is a
structural chip interface used by grounding proofs; it does not duplicate the reader's semantics. -/
@[expose] def aluReaderInput (input : Var Inputs (ZMod p)) (offset : ℕ) :
    Var Readers.ALUTypeReader.Inputs (ZMod p) :=
  let gate := input.isSll + input.isSllw
  ⟨input.adapter, gate, gate, input.state.clk_high,
    input.state.clk_0_16 + input.state.clk_16_24 * 65536, input.state.pc,
    input.isSll * 6 + input.isSllw * 21,
    var ⟨offset⟩, var ⟨offset + 1⟩, var ⟨offset + 2⟩, var ⟨offset + 3⟩⟩

omit [Fact (2 ^ 17 < p)] in
private theorem witnessPrefixLocalLength_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    (witnessPrefix input).localLength offset = 31 := by
  rfl

omit [Fact (2 ^ 17 < p)] in
private theorem postWitnessReaderInput_witnessPrefixOutput
    (input : Var Inputs (ZMod p)) (offset : ℕ) :
    postWitnessReaderInput input ((witnessPrefix input).output offset) =
      aluReaderInput input offset := by
  rfl

omit [Fact (2 ^ 17 < p)] in
private theorem constraints_formalAssertion
    {Input : TypeMap} [ProvableType Input]
    (circuit : FormalAssertion (ZMod p) Input) (offset : ℕ)
    (input : Var Input (ZMod p)) :
    FlatOperation.constraints
        (circuit.toSubcircuit offset input).ops.toFlat =
      ((circuit.main input).operations offset).constraints := by
  simp only [FormalAssertion.toSubcircuit]
  rw [Operations.toNested_toFlat, Operations.constraints_toFlat]

omit [Fact (2 ^ 17 < p)] in
private theorem constraints_generalFormalCircuit
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (ZMod p) Input Output)
    (offset : ℕ) (input : Var Input (ZMod p)) :
    FlatOperation.constraints
        (circuit.toSubcircuit offset input).ops.toFlat =
      ((circuit.main input).operations offset).constraints := by
  simp only [GeneralFormalCircuit.toSubcircuit,
    GeneralFormalCircuit.toWithHint,
    GeneralFormalCircuit.WithHint.toSubcircuit]
  rw [Operations.toNested_toFlat, Operations.constraints_toFlat]

private theorem postWitness_constraints_decompose
    (env : Environment (ZMod p)) (input : Var Inputs (ZMod p))
    (witnesses : WitnessVars (ZMod p)) (offset : ℕ) :
    List.Forall (· = 0)
        (List.map (Expression.eval env)
          ((postWitness input witnesses).operations offset).constraints) ↔
      (List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((U16MSBOperation.main
              ⟨witnesses.a[1], ⟨witnesses.sllwMsb[0]⟩,
                input.isSllw⟩).operations offset).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Readers.ALUTypeReader.main
              (postWitnessReaderInput input witnesses)).operations offset).constraints) ∧
       (ProvableStruct.eval env input).is_real *
          ((ProvableStruct.eval env input).is_real - 1) = 0 ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Gadgets.Equality.main (M := field)
              (input.isSll * (input.isSll - 1),
                0)).operations offset).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Gadgets.Equality.main (M := field)
              (input.isSllw * (input.isSllw - 1),
                0)).operations offset).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((ShiftLeftCore.main
              ((postWitness input witnesses).output offset)).operations
                offset).constraints)) := by
  simp only [postWitness, circuit_norm, List.map_append,
    List.forall_append, List.forall_cons,
    constraints_formalAssertion, constraints_generalFormalCircuit,
    U16MSBOperation.circuit, Readers.ALUTypeReader.circuit,
    Readers.RegisterWrite.circuit, Readers.RegisterWrite.main,
    ShiftLeftCore.circuit]

private theorem cpuCircuitLocalLength_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    (Readers.CPUState.circuit
      ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]],
        8, input.is_real⟩).localLength offset = 0 := by
  simp only [circuit_norm]

/-- Channel projections of the whole chip can discard the witness-only prefix before inspecting
the post-witness body.  This is the structural normalization boundary for consumers that must not
force the 31-cell witness generator chain while merely classifying interactions. -/
theorem interactionsWith_main_decompose (input : Var Inputs (ZMod p)) (offset : ℕ)
    (channel : RawChannel (ZMod p)) :
    ((main input).operations offset).interactionsWith channel =
      ((Readers.CPUState.circuit
        ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]],
          8, input.is_real⟩).operations offset).interactionsWith channel ++
      ((postWitness input ((witnessPrefix input).output offset)).operations
        (offset + 31)).interactionsWith channel := by
  unfold main
  rw [Circuit.bind_operations_eq, Operations.interactionsWith_append]
  simp only [cpuCircuitLocalLength_eq, Nat.add_zero]
  rw [Circuit.bind_operations_eq, Operations.interactionsWith_append]
  have witnessInteractions :
      ((witnessPrefix input).operations offset).interactionsWith channel = [] := by
    unfold witnessPrefix Circuit.operations
    simp only [Operations.interactionsWith_witness, Operations.interactionsWith_nil]
  rw [witnessInteractions, List.nil_append, witnessPrefixLocalLength_eq]

private theorem postWitness_stateInteractions_eq (input : Var Inputs (ZMod p))
    (witnesses : WitnessVars (ZMod p)) (offset : ℕ) :
    ((postWitness input witnesses).operations offset).interactionsWith stateChannel.toRaw = [] := by
  have heq (n : ℕ) (inp : Var (ProvablePair field field) (ZMod p))
      (ops : Operations (ZMod p)) :=
    @InteractionRecovery.interactionsWith_assertionSubcircuit_eq_nil
      (ZMod p) _ (ProvablePair field field) ProvablePair.instance
      (Gadgets.Equality.circuit field) stateChannel.toRaw n inp ops
      List.not_mem_nil List.not_mem_nil
  unfold postWitness
  simp only [Circuit.bind_operations_eq, Circuit.pure_operations_eq, Circuit.operations,
    subcircuitWithAssertion, assertion, assertZero, HasAssertEq.assert_eq,
    Expression.assertEquals, Channel.pullIf, Circuit.localLength, Operations.localLength,
    FormalAssertion.toSubcircuit_localLength, GeneralFormalCircuit.toSubcircuit_localLength,
    U16MSBOperation.circuit_localLength, Readers.ALUTypeReader.circuit_localLength,
    Readers.RegisterWrite.circuit_localLength, ShiftLeftCore.circuit_localLength,
    Gadgets.Equality.localLength_eq, Nat.add_zero]
  simp only [heq, Operations.interactionsWith_append,
    ShiftLeftCore.interactionsWith_subcircuit_eq_nil,
    InteractionRecovery.interactionsWith_assertionSubcircuit_eq_nil,
    InteractionRecovery.interactionsWith_generalSubcircuit_eq_nil,
    U16MSBOperation.circuit, U16MSBOperation.channelsWithGuarantees_eq,
    Readers.ALUTypeReader.circuit,
    FormalCircuitBase.channelsWithGuarantees, Readers.RegisterWrite.circuit,
    Readers.ALUTypeReader.channelsWithGuarantees_eq,
    Readers.RegisterWrite.channelsWithGuarantees_eq,
    List.mem_cons, List.not_mem_nil, or_false,
    Channels.stateChannel_eq_byteChannel_false, Channels.stateChannel_eq_programChannel_false,
    Channels.stateChannel_eq_memoryChannel_false, not_false_eq_true,
    Operations.interactionsWith_assert, Operations.interactionsWith_interact,
    Operations.interactionsWith_nil, ChannelInteraction.toRaw_channel,
    Channels.byteChannel_eq_stateChannel_false, ite_false, List.append_nil]

/-- `CPUState` contributes the whole chip's exact State-channel interaction list. -/
theorem interactionsWith_main_state_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).interactionsWith stateChannel.toRaw =
      (Readers.CPUState.stateInteractions
        ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]],
          8, input.is_real⟩).map ChannelInteraction.toRaw := by
  rw [interactionsWith_main_decompose, postWitness_stateInteractions_eq]
  simp only [Circuit.operations, subcircuitWithAssertion,
    Readers.CPUState.interactionsWith_state_subcircuit,
    Operations.interactionsWith_nil, List.append_nil]

/-- ShiftLeft's State pair written directly over the chip inputs. -/
@[expose] def exposedStateInteractions (input : Var Inputs (ZMod p)) :
    List (ChannelInteraction (stateChannel (p := p))) :=
  [ stateChannel.pulledIf input.is_real
      ⟨input.state.clk_high,
        input.state.clk_0_16 + input.state.clk_16_24 * 65536,
        input.state.pc[0], input.state.pc[1], input.state.pc[2]⟩,
    stateChannel.pushedIf input.is_real
      ⟨input.state.clk_high,
        input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 8,
        input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]⟩ ]

/-- Direct-input form of ShiftLeft's exact State projection. -/
theorem interactionsWith_main_state_exposed_eq
    (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).interactionsWith stateChannel.toRaw =
      (exposedStateInteractions input).map ChannelInteraction.toRaw := by
  rw [interactionsWith_main_state_eq]
  simp only [Readers.CPUState.stateInteractions,
    Readers.CPUState.currentMsg, Readers.CPUState.nextMsg,
    exposedStateInteractions, List.map_cons, List.map_nil,
    Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ]

/-- The reader activity is the sum of the committed input selectors. -/
@[expose] def exposedGate (input : Var Inputs (ZMod p)) : Expression (ZMod p) :=
  input.isSll + input.isSllw

/-- The selected Program opcode `SLL·6 + SLLW·21`. -/
@[expose] def exposedOpcode (input : Var Inputs (ZMod p)) : Expression (ZMod p) :=
  input.isSll * 6 + input.isSllw * 21

/-- Exact Byte-channel list emitted by ShiftLeft's native composition: the CPU clock checks,
the SLLW-MSB check, the three register timestamp pairs, and the nine shift-range checks. -/
@[expose] def exposedByteInteractions (input : Var Inputs (ZMod p)) (offset : ℕ) :
    List (ChannelInteraction (byteChannel (p := p))) :=
  let a : Word (Expression (ZMod p)) :=
    Vector.mapRange 4 fun i => var { index := offset + i }
  let cBits : Vector (Expression (ZMod p)) 6 :=
    Vector.mapRange 6 fun i => var { index := offset + 4 + i }
  let lowerLimb : Word (Expression (ZMod p)) :=
    Vector.mapRange 4 fun i => var { index := offset + 17 + i }
  let higherLimb : Word (Expression (ZMod p)) :=
    Vector.mapRange 4 fun i => var { index := offset + 21 + i }
  let sllwMsb : Expression (ZMod p) := var { index := offset + 29 }
  let isSllw : Expression (ZMod p) := input.isSllw
  let gate : Expression (ZMod p) := exposedGate input
  let clkLow : Expression (ZMod p) :=
    input.state.clk_0_16 + input.state.clk_16_24 * 65536
  let bitShift : Expression (ZMod p) :=
    cBits[0] * (1 : Expression (ZMod p)) +
      cBits[1] * (2 : Expression (ZMod p)) +
      cBits[2] * (4 : Expression (ZMod p)) +
      cBits[3] * (8 : Expression (ZMod p))
  let shiftHigh : Expression (ZMod p) :=
    (input.adapter.op_c_memory.prev_value[0] -
      (bitShift + cBits[4] * (16 : Expression (ZMod p)) +
        cBits[5] * (32 : Expression (ZMod p)))) *
        Expression.const ((64 : ZMod p)⁻¹)
  [ byteChannel.pulledIf input.is_real
      ⟨6, (input.state.clk_0_16 - 1) * (8 : ZMod p)⁻¹,
        Expression.const ((13 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf input.is_real
      ⟨3, 0, input.state.clk_16_24, 0⟩,
    byteChannel.pulledIf isSllw
      ⟨6, (2 : Expression (ZMod p)) * a[1] - sllwMsb * 65536,
        Expression.const ((16 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf gate
      ⟨6, input.adapter.op_a_memory.access_timestamp.diff_low_limb,
        Expression.const ((16 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf gate
      ⟨3, 0,
        (clkLow + 4 -
          input.adapter.op_a_memory.access_timestamp.prev_low - 1 -
          input.adapter.op_a_memory.access_timestamp.diff_low_limb) *
            (65536 : ZMod p)⁻¹, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, input.adapter.op_b_memory.access_timestamp.diff_low_limb,
        Expression.const ((16 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf gate
      ⟨3, 0,
        (clkLow + 3 -
          input.adapter.op_b_memory.access_timestamp.prev_low - 1 -
          input.adapter.op_b_memory.access_timestamp.diff_low_limb) *
            (65536 : ZMod p)⁻¹, 0⟩,
    byteChannel.pulledIf (gate - input.adapter.imm_c)
      ⟨6, input.adapter.op_c_memory.access_timestamp.diff_low_limb,
        Expression.const ((16 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf (gate - input.adapter.imm_c)
      ⟨3, 0,
        (clkLow + 2 -
          input.adapter.op_c_memory.access_timestamp.prev_low - 1 -
          input.adapter.op_c_memory.access_timestamp.diff_low_limb) *
            (65536 : ZMod p)⁻¹, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, shiftHigh, Expression.const ((10 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf gate
      ⟨6, lowerLimb[0], 16 - bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, higherLimb[0], bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, lowerLimb[1], 16 - bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, higherLimb[1], bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, lowerLimb[2], 16 - bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, higherLimb[2], bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, lowerLimb[3], 16 - bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, higherLimb[3], bitShift, 0⟩ ]

private def shiftRangeByteInteractionsRaw
    (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p)) :
    List (AbstractInteraction (ZMod p)) :=
  let gate : Expression (ZMod p) :=
    input.isSll + input.isSllw
  let bitShift : Expression (ZMod p) :=
    witnesses.cBits[0] * (1 : Expression (ZMod p)) +
      witnesses.cBits[1] * (2 : Expression (ZMod p)) +
      witnesses.cBits[2] * (4 : Expression (ZMod p)) +
      witnesses.cBits[3] * (8 : Expression (ZMod p))
  let shiftHigh : Expression (ZMod p) :=
    (input.adapter.op_c_memory.prev_value[0] -
      (bitShift +
        witnesses.cBits[4] * (16 : Expression (ZMod p)) +
        witnesses.cBits[5] * (32 : Expression (ZMod p)))) *
          Expression.const ((64 : ZMod p)⁻¹)
  [ (byteChannel.pulledIf gate
      ⟨6, shiftHigh, Expression.const ((10 : ℕ) : ZMod p), 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.lowerLimb[0], 16 - bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.higherLimb[0], bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.lowerLimb[1], 16 - bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.higherLimb[1], bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.lowerLimb[2], 16 - bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.higherLimb[2], bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.lowerLimb[3], 16 - bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.higherLimb[3], bitShift, 0⟩).toRaw ]

private theorem postWitness_byteInteractions_eq
    (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p))
    (offset : ℕ) :
    ((postWitness input witnesses).operations offset).interactionsWith
        byteChannel.toRaw =
      (U16MSBOperation.byteInteractions
        ⟨witnesses.a[1], ⟨witnesses.sllwMsb[0]⟩, input.isSllw⟩).map ChannelInteraction.toRaw ++
      (Readers.ALUTypeReader.byteInteractions (postWitnessReaderInput input witnesses)).map
          ChannelInteraction.toRaw ++
        shiftRangeByteInteractionsRaw input witnesses := by
  have heq := fun (n : ℕ)
      (inp : Var (ProvablePair field field) (ZMod p))
      (ops : Operations (ZMod p)) =>
    @InteractionRecovery.interactionsWith_assertionSubcircuit_eq_nil
      (ZMod p) _ (ProvablePair field field) ProvablePair.instance
      (Gadgets.Equality.circuit field) byteChannel.toRaw n inp ops
      List.not_mem_nil List.not_mem_nil
  simp only [postWitness, Circuit.operations, Circuit.bind_def,
    Circuit.pure_def, subcircuitWithAssertion, assertion, assertZero,
    HasAssertEq.assert_eq, Expression.assertEquals,
    Operations.localLength]
  simp only [Operations.interactionsWith_append,
    U16MSBOperation.interactionsWith_byte_subcircuit,
    Readers.ALUTypeReader.interactionsWith_byte_subcircuit,
    Readers.RegisterWrite.interactionsWith_byte_subcircuit,
    ShiftLeftCore.interactionsWith_subcircuit_eq_nil,
    heq,
    Operations.interactionsWith_assert,
    Operations.interactionsWith_nil,
    List.nil_append]
  simp only [shiftRangeByteInteractionsRaw, circuit_norm,
    List.cons_append, List.nil_append]

/-- The exact Byte interaction list of the whole folded ShiftLeft chip. -/
theorem interactionsWith_main_byte_eq
    (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).interactionsWith byteChannel.toRaw =
      (exposedByteInteractions input offset).map
        ChannelInteraction.toRaw := by
  rw [interactionsWith_main_decompose,
    Readers.CPUState.interactionsWith_byte,
    postWitness_byteInteractions_eq]
  simp only [Readers.CPUState.byteInteractions, U16MSBOperation.byteInteractions,
    Readers.ALUTypeReader.byteInteractions, Readers.RegisterAccessCols.byteInteractions,
    shiftRangeByteInteractionsRaw,
    exposedByteInteractions, postWitnessReaderInput, witnessPrefix,
    Circuit.output, exposedGate, ProvableType.varFromOffset_fields,
    Vector.getElem_mapRange,
    List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, Nat.reduceAdd, Nat.add_assoc]

/-- ShiftLeft's exact Memory-channel interaction list.  This structural definition lives beside
`main`; the semantic `circuit` bundle merely exposes it. -/
@[expose] def exposedMemoryInteractions (input : Var Inputs (ZMod p)) (offset : ℕ) :
    List (ChannelInteraction (memoryChannel (p := p))) :=
  [ memoryChannel.pulledIf (exposedGate input)
      ⟨input.state.clk_high, input.adapter.op_a_memory.access_timestamp.prev_low,
       input.adapter.op_a, 0, 0, input.adapter.op_a_memory.prev_value⟩,
    memoryChannel.pulledIf (exposedGate input)
      ⟨input.state.clk_high, input.adapter.op_b_memory.access_timestamp.prev_low,
       input.adapter.op_b, 0, 0, input.adapter.op_b_memory.prev_value⟩,
    memoryChannel.pushedIf (exposedGate input)
      ⟨input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 3,
       input.adapter.op_b, 0, 0, input.adapter.op_b_memory.prev_value⟩,
    memoryChannel.pulledIf (exposedGate input - input.adapter.imm_c)
      ⟨input.state.clk_high, input.adapter.op_c_memory.access_timestamp.prev_low,
       input.adapter.op_c[0], 0, 0, input.adapter.op_c_memory.prev_value⟩,
    memoryChannel.pushedIf (exposedGate input - input.adapter.imm_c)
      ⟨input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 2,
       input.adapter.op_c[0], 0, 0, input.adapter.op_c_memory.prev_value⟩,
    memoryChannel.pushedIf (exposedGate input)
      ⟨input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 4,
       input.adapter.op_a, 0, 0, Vector.mapRange 4 fun i => var { index := offset + i }⟩ ]

private theorem postWitness_memoryInteractions_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((postWitness input ((witnessPrefix input).output offset)).operations
        (offset + 31)).interactionsWith memoryChannel.toRaw =
      (exposedMemoryInteractions input offset).map ChannelInteraction.toRaw := by
  unfold postWitness
  simp only [Circuit.bind_operations_eq, Circuit.pure_operations_eq, Circuit.operations,
    subcircuitWithAssertion, assertion, assertZero, HasAssertEq.assert_eq,
    Expression.assertEquals, Channel.pullIf, Circuit.localLength, Operations.localLength,
    FormalAssertion.toSubcircuit_localLength, GeneralFormalCircuit.toSubcircuit_localLength,
    U16MSBOperation.circuit_localLength, Readers.ALUTypeReader.circuit_localLength,
    Readers.RegisterWrite.circuit_localLength, ShiftLeftCore.circuit_localLength,
    Gadgets.Equality.localLength_eq, Nat.add_zero]
  simp only [Soundness.aluTypeReader_memoryInteractions_subcircuit,
    Soundness.registerWrite_memoryInteractions_subcircuit,
    ShiftLeftCore.interactionsWith_subcircuit_eq_nil,
    InteractionRecovery.interactionsWith_assertionSubcircuit_eq_nil,
    U16MSBOperation.circuit, U16MSBOperation.channelsWithGuarantees_eq,
    Gadgets.Equality.channelsWithGuarantees_eq, Gadgets.Equality.channelsWithRequirements_eq,
    FormalCircuitBase.channelsWithGuarantees_def, List.mem_cons, List.not_mem_nil, or_false,
    Channels.memoryChannel_eq_byteChannel_false, not_false_eq_true,
    Operations.interactionsWith_assert, Operations.interactionsWith_interact,
    Operations.interactionsWith_nil, ChannelInteraction.toRaw_channel,
    Channels.byteChannel_eq_memoryChannel_false, ite_false, List.append_nil,
    Soundness.aluTypeMemoryInteractions, Soundness.registerWriteMemoryInteractions,
    List.cons_append, List.nil_append]
  simp only [exposedMemoryInteractions, exposedGate, witnessPrefix, Circuit.output,
    Vector.mapRange, List.map_cons, List.map_nil]
  rfl

/-- The exact Memory interaction list of the whole folded ShiftLeft chip. -/
theorem interactionsWith_main_memory_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).interactionsWith memoryChannel.toRaw =
      (exposedMemoryInteractions input offset).map ChannelInteraction.toRaw := by
  rw [interactionsWith_main_decompose, postWitness_memoryInteractions_eq]
  have cpuNil :
      ((Readers.CPUState.circuit
        ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]],
          8, input.is_real⟩).operations offset).interactionsWith memoryChannel.toRaw = [] := by
    change Operations.interactionsWith memoryChannel.toRaw
      [.subcircuit ((Readers.CPUState.circuit (p := p)).toSubcircuit offset
        ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]],
          8, input.is_real⟩)] = []
    exact InteractionRecovery.interactionsWith_generalSubcircuit_eq_nil
      Readers.CPUState.circuit memoryChannel.toRaw _ []
      (by
        change memoryChannel.toRaw ∉ [byteChannel.toRaw, stateChannel.toRaw]
        simp only [List.mem_cons, List.not_mem_nil, or_false,
          Channels.memoryChannel_eq_byteChannel_false,
          Channels.memoryChannel_eq_stateChannel_false, not_false_eq_true])
      (by change memoryChannel.toRaw ∉ []; exact List.not_mem_nil)
  rw [cpuNil, List.nil_append]

/-- The exact Program fetch emitted by ShiftLeft's ALU adapter. -/
@[expose] def exposedProgramInteractions (input : Var Inputs (ZMod p)) :
    List (ChannelInteraction (programChannel (p := p))) :=
  [ programChannel.pulledIf (exposedGate input)
      ⟨input.state.pc[0], input.state.pc[1], input.state.pc[2], exposedOpcode input,
       input.adapter.op_a, #v[input.adapter.op_b, 0, 0, 0], input.adapter.op_c,
       input.adapter.op_a_0, 0, input.adapter.imm_c⟩ ]

private theorem postWitness_programInteractions_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((postWitness input ((witnessPrefix input).output offset)).operations
        (offset + 31)).interactionsWith programChannel.toRaw =
      (exposedProgramInteractions input).map ChannelInteraction.toRaw := by
  unfold postWitness
  simp only [Circuit.bind_operations_eq, Circuit.pure_operations_eq, Circuit.operations,
    subcircuitWithAssertion, assertion, assertZero, HasAssertEq.assert_eq,
    Expression.assertEquals, Channel.pullIf, Circuit.localLength, Operations.localLength,
    FormalAssertion.toSubcircuit_localLength, GeneralFormalCircuit.toSubcircuit_localLength,
    U16MSBOperation.circuit_localLength, Readers.ALUTypeReader.circuit_localLength,
    Readers.RegisterWrite.circuit_localLength, ShiftLeftCore.circuit_localLength,
    Gadgets.Equality.localLength_eq, Nat.add_zero]
  simp only [Operations.interactionsWith_append,
    Soundness.aluTypeReader_programInteractions_subcircuit,
    ShiftLeftCore.interactionsWith_subcircuit_eq_nil,
    InteractionRecovery.interactionsWith_assertionSubcircuit_eq_nil,
    U16MSBOperation.circuit, U16MSBOperation.channelsWithGuarantees_eq,
    Readers.RegisterWrite.circuit, Readers.RegisterWrite.channelsWithGuarantees_eq,
    Gadgets.Equality.channelsWithGuarantees_eq, Gadgets.Equality.channelsWithRequirements_eq,
    FormalCircuitBase.channelsWithGuarantees_def, List.mem_cons, List.not_mem_nil, or_false,
    Channels.programChannel_eq_byteChannel_false,
    Channels.programChannel_eq_memoryChannel_false, not_false_eq_true,
    Operations.interactionsWith_assert, Operations.interactionsWith_interact,
    Operations.interactionsWith_nil, ChannelInteraction.toRaw_channel,
    Channels.byteChannel_eq_programChannel_false, ite_false, List.append_nil,
    Soundness.aluTypeProgramMessage, List.nil_append]
  simp only [postWitnessReaderInput, exposedProgramInteractions, exposedGate, exposedOpcode,
    witnessPrefix, Circuit.output, List.map_cons, List.map_nil]

/-- The exact Program interaction of the whole folded ShiftLeft chip. -/
theorem interactionsWith_main_program_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).interactionsWith programChannel.toRaw =
      (exposedProgramInteractions input).map ChannelInteraction.toRaw := by
  rw [interactionsWith_main_decompose, postWitness_programInteractions_eq]
  have cpuNil :
      ((Readers.CPUState.circuit
        ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]],
          8, input.is_real⟩).operations offset).interactionsWith programChannel.toRaw = [] := by
    change Operations.interactionsWith programChannel.toRaw
      [.subcircuit ((Readers.CPUState.circuit (p := p)).toSubcircuit offset
        ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]],
          8, input.is_real⟩)] = []
    exact InteractionRecovery.interactionsWith_generalSubcircuit_eq_nil
      Readers.CPUState.circuit programChannel.toRaw _ []
      (by
        change programChannel.toRaw ∉ [byteChannel.toRaw, stateChannel.toRaw]
        simp only [List.mem_cons, List.not_mem_nil, or_false,
          Channels.programChannel_eq_byteChannel_false,
          Channels.programChannel_eq_stateChannel_false, not_false_eq_true])
      (by change programChannel.toRaw ∉ []; exact List.not_mem_nil)
  rw [cpuNil, List.nil_append]

/-- The composed ALU reader occurs at the exact post-witness offset in the whole chip. -/
theorem aluReader_mem_subcircuits (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ⟨offset + 31, Readers.ALUTypeReader.circuit.toSubcircuit (offset + 31)
      (aluReaderInput input offset)⟩ ∈ ((main input).operations offset).subcircuits := by
  unfold main
  apply subcircuitMem_bind_right
  apply subcircuitMem_bind_right
  simpa only [cpuCircuitLocalLength_eq, witnessPrefixLocalLength_eq,
    postWitnessReaderInput_witnessPrefixOutput, Nat.add_zero] using
    aluReader_mem_postWitness input ((witnessPrefix input).output offset) (offset + 31)

private theorem sllBool_mem_postWitness
    (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p)) (offset : ℕ) :
    input.isSll * (input.isSll - 1) - 0 ∈
      ((postWitness input witnesses).operations offset).constraints := by
  unfold postWitness
  iterate 4 apply constraintMem_bind_right
  apply constraintMem_bind_left
  exact equalityAssertionConstraint_mem
    (input.isSll * (input.isSll - 1))
    (0 : Expression (ZMod p)) _

private theorem sllwBool_mem_postWitness
    (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p)) (offset : ℕ) :
    input.isSllw * (input.isSllw - 1) - 0 ∈
      ((postWitness input witnesses).operations offset).constraints := by
  unfold postWitness
  iterate 5 apply constraintMem_bind_right
  apply constraintMem_bind_left
  exact equalityAssertionConstraint_mem
    (input.isSllw * (input.isSllw - 1))
    (0 : Expression (ZMod p)) _

private theorem core_mem_postWitness
    (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p)) (offset : ℕ) :
    ⟨offset, ShiftLeftCore.circuit.toSubcircuit offset
      ((postWitness input witnesses).output offset)⟩ ∈
      ((postWitness input witnesses).operations offset).subcircuits := by
  unfold postWitness
  iterate 4 apply subcircuitMem_bind_right
  apply subcircuitMem_bind_right_zero (hlen := equalityAssertionLocalLength_eq _ _ _)
  apply subcircuitMem_bind_right_zero (hlen := equalityAssertionLocalLength_eq _ _ _)
  apply subcircuitMem_bind_left
  simp only [assertion, Circuit.operations, Operations.subcircuits_subcircuit,
    Operations.subcircuits_nil, List.mem_singleton, circuit_norm, Nat.add_zero]

/-- The exact row passed to the folded arithmetic core after the witness prefix. -/
@[expose] def coreInput (input : Var Inputs (ZMod p)) (offset : ℕ) :
    Var Columns (ZMod p) :=
  (postWitness input ((witnessPrefix input).output offset)).output (offset + 31)

@[circuit_norm] theorem coreInput_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    coreInput input offset =
      (⟨input.state, input.adapter,
        varFromOffset (Vector · 4) offset,
        varFromOffset (Vector · 6) (offset + 4),
        var { index := offset + 10 }, var { index := offset + 11 },
        var { index := offset + 12 },
        varFromOffset (Vector · 4) (offset + 13),
        varFromOffset (Vector · 4) (offset + 17),
        varFromOffset (Vector · 4) (offset + 21),
        varFromOffset (Vector · 4) (offset + 25),
        ⟨var { index := offset + 29 }⟩,
        input.isSll, input.isSllw,
        var { index := offset + 30 }⟩ : Var Columns (ZMod p)) := rfl

private theorem constraints_main_bind_decompose
    (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).constraints =
      ((Readers.CPUState.circuit
        ⟨input.state,
          #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]],
          8, input.is_real⟩).operations offset).constraints ++
      ((postWitness input ((witnessPrefix input).output offset)).operations
        (offset + 31)).constraints := by
  unfold main
  rw [Circuit.bind_operations_eq, Operations.constraints_append]
  simp only [cpuCircuitLocalLength_eq, Nat.add_zero]
  rw [Circuit.bind_operations_eq, Operations.constraints_append]
  have witnessConstraints :
      ((witnessPrefix input).operations offset).constraints = [] := by
    unfold witnessPrefix Circuit.operations
    simp only [Operations.constraints_witness,
      Operations.constraints_nil]
  rw [witnessConstraints, List.nil_append,
    witnessPrefixLocalLength_eq]

/-- Folded decomposition of every native ShiftLeft assertion. The expensive 31-cell witness
generator stays opaque while subcircuits and parent selector constraints remain visible. -/
theorem constraints_decompose
    (env : Environment (ZMod p)) (input : Var Inputs (ZMod p))
    (offset : ℕ) :
    List.Forall (· = 0)
        (List.map (Expression.eval env)
          ((main input).operations offset).constraints) ↔
      (List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Readers.CPUState.main
              ⟨input.state,
                #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]],
                8, input.is_real⟩).operations offset).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((U16MSBOperation.main
              ⟨(varFromOffset (Vector · 4) offset)[1],
                ⟨var { index := offset + 29 }⟩,
                input.isSllw⟩).operations
                  (offset + 31)).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Readers.ALUTypeReader.main
              (aluReaderInput input offset)).operations
                (offset + 31)).constraints) ∧
       (ProvableStruct.eval env input).is_real *
          ((ProvableStruct.eval env input).is_real - 1) = 0 ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Gadgets.Equality.main (M := field)
              (input.isSll *
                  (input.isSll - 1),
                0)).operations (offset + 31)).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Gadgets.Equality.main (M := field)
              (input.isSllw *
                  (input.isSllw - 1),
                0)).operations (offset + 31)).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((ShiftLeftCore.main
              (coreInput input offset)).operations
                (offset + 31)).constraints)) := by
  rw [constraints_main_bind_decompose]
  simp only [List.map_append, List.forall_append,
    Circuit.operations, subcircuitWithAssertion,
    Operations.constraints_subcircuit, Operations.constraints_nil,
    List.append_nil, constraints_generalFormalCircuit]
  rw [postWitness_constraints_decompose]
  rw [postWitnessReaderInput_witnessPrefixOutput]
  simp only [witnessPrefix, Circuit.output, aluReaderInput,
    coreInput, Readers.CPUState.circuit,
    ProvableType.varFromOffset_fields, Vector.getElem_mapRange,
    Inputs.is_real,
    Nat.add_assoc, Nat.reduceAdd]

/-- The `is_sll` boolean assertion is retained at the post-witness offset. -/
theorem sllBool_mem_constraints (input : Var Inputs (ZMod p)) (offset : ℕ) :
    input.isSll * (input.isSll - 1) - 0 ∈
      ((main input).operations offset).constraints := by
  unfold main
  apply constraintMem_bind_right
  apply constraintMem_bind_right
  simpa only [cpuCircuitLocalLength_eq, witnessPrefixLocalLength_eq,
    Nat.add_zero] using
    sllBool_mem_postWitness input ((witnessPrefix input).output offset) (offset + 31)

/-- The `is_sllw` boolean assertion is retained at the post-witness offset. -/
theorem sllwBool_mem_constraints (input : Var Inputs (ZMod p)) (offset : ℕ) :
    input.isSllw * (input.isSllw - 1) - 0 ∈
      ((main input).operations offset).constraints := by
  unfold main
  apply constraintMem_bind_right
  apply constraintMem_bind_right
  simpa only [cpuCircuitLocalLength_eq, witnessPrefixLocalLength_eq,
    Nat.add_zero] using
    sllwBool_mem_postWitness input ((witnessPrefix input).output offset) (offset + 31)

/-- The folded arithmetic core is retained at the post-witness offset. -/
theorem core_mem_subcircuits (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ⟨offset + 31,
      ShiftLeftCore.circuit.toSubcircuit (offset + 31)
        (coreInput input offset)⟩ ∈
      ((main input).operations offset).subcircuits := by
  unfold main
  apply subcircuitMem_bind_right
  apply subcircuitMem_bind_right
  simpa only [cpuCircuitLocalLength_eq, witnessPrefixLocalLength_eq,
    coreInput, Nat.add_zero] using
    core_mem_postWitness input ((witnessPrefix input).output offset) (offset + 31)

instance elaborated : ElaboratedCircuit (ZMod p) Inputs Columns main := by
  elaborate_circuit_with {
    channelsWithGuarantees :=
      [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw]
  }

@[circuit_norm] lemma channelsWithGuarantees_eq :
    ((elaborated (p := p)).channelsWithGuarantees : List (RawChannel (ZMod p)))
      = [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw] := rfl
-- `↓` (pre-order): fires on the public projection before `simp` reduces the derived instance.
@[circuit_norm ↓] lemma localLength_eq (x : Var Inputs (ZMod p)) :
    (elaborated (p := p)).localLength x = 31 := rfl

/-- The completed ShiftLeft row, exposed without unfolding the folded witness circuit. -/
@[circuit_norm ↓] lemma directOutput_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    (elaborated (p := p)).output input offset =
      (⟨input.state, input.adapter,
        varFromOffset (Vector · 4) offset,
        varFromOffset (Vector · 6) (offset + 4),
        var { index := offset + 10 }, var { index := offset + 11 },
        var { index := offset + 12 },
        varFromOffset (Vector · 4) (offset + 13),
        varFromOffset (Vector · 4) (offset + 17),
        varFromOffset (Vector · 4) (offset + 21),
        varFromOffset (Vector · 4) (offset + 25),
        ⟨var { index := offset + 29 }⟩,
        input.isSll, input.isSllw,
        var { index := offset + 30 }⟩ : Var Columns (ZMod p)) := rfl

/-! ### Operand projections, in `circuit_norm`'s own orientation (the `AddChip/Defs.lean`
pattern) — the `ComputableWitnesses` proof projects the struct-level input agreement onto these. -/

@[circuit_norm ←] theorem eval_opBPrev {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    (ProvableStruct.eval env input).adapter.op_b_memory.prev_value
      = Vector.map (Expression.eval env) input.adapter.op_b_memory.prev_value := by
  rw [← ProvableStruct.eval_eq_eval]
  simp only [eval_inputs, Readers.ALUTypeReader.eval_cols, Readers.ALUTypeReader.eval_accessCols]
  exact ProvableType.eval_fields env _

@[circuit_norm ←] theorem eval_opCPrev {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    (ProvableStruct.eval env input).adapter.op_c_memory.prev_value
      = Vector.map (Expression.eval env) input.adapter.op_c_memory.prev_value := by
  rw [← ProvableStruct.eval_eq_eval]
  simp only [eval_inputs, Readers.ALUTypeReader.eval_cols, Readers.ALUTypeReader.eval_accessCols]
  exact ProvableType.eval_fields env _

theorem eval_immC {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    (ProvableStruct.eval env input).adapter.imm_c
      = Expression.eval env input.adapter.imm_c := by
  rw [← ProvableStruct.eval_eq_eval]
  simp only [eval_inputs, Readers.ALUTypeReader.eval_cols, CircuitType.eval_expr]

theorem eval_inputAdapter {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    (Eval.eval env input).adapter = Eval.eval env input.adapter := by
  rw [eval_inputs]

private theorem postWitness_requirementsChannelsLawful (input : Var Inputs (ZMod p))
    (witnesses : WitnessVars (ZMod p)) (offset : ℕ) :
    ((postWitness input witnesses).operations offset).RequirementsChannelsLawful
      [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw]
      [memoryChannel.toRaw] := by
  dsimp only [Operations.RequirementsChannelsLawful]
  refine ⟨?_, ?_, ?_⟩
  · unfold postWitness
    simp only [Circuit.bind_operations_eq, Circuit.pure_operations_eq, Circuit.operations,
      subcircuitWithAssertion, assertion, assertZero, HasAssertEq.assert_eq,
      Expression.assertEquals, Channel.pullIf, Circuit.localLength, Operations.localLength,
      FormalAssertion.toSubcircuit_localLength, GeneralFormalCircuit.toSubcircuit_localLength,
      U16MSBOperation.circuit_localLength, Readers.ALUTypeReader.circuit_localLength,
      Readers.RegisterWrite.circuit_localLength, ShiftLeftCore.circuit_localLength,
      Gadgets.Equality.localLength_eq, Nat.add_zero]
    simp only [Operations.subcircuitChannelsWithRequirements_append,
      Operations.subcircuitChannelsWithRequirements_subcircuit,
      Operations.subcircuitChannelsWithRequirements_assert,
      Operations.subcircuitChannelsWithRequirements_interact,
      Operations.subcircuitChannelsWithRequirements_nil,
      GeneralFormalCircuit.toSubcircuit_channelsWithRequirements,
      FormalAssertion.toSubcircuit_channelsWithRequirements,
      U16MSBOperation.circuit, Readers.ALUTypeReader.circuit, Readers.RegisterWrite.circuit,
      Gadgets.Equality.channelsWithRequirements_eq, List.nil_append, List.append_nil]
    simp only [List.subset_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  · intro channel h_channel
    unfold postWitness at h_channel
    simp only [Circuit.bind_operations_eq, Circuit.pure_operations_eq, Circuit.operations,
      subcircuitWithAssertion, assertion, assertZero, HasAssertEq.assert_eq,
      Expression.assertEquals, Channel.pullIf, Circuit.localLength, Operations.localLength,
      FormalAssertion.toSubcircuit_localLength, GeneralFormalCircuit.toSubcircuit_localLength,
      U16MSBOperation.circuit_localLength, Readers.ALUTypeReader.circuit_localLength,
      Readers.RegisterWrite.circuit_localLength, ShiftLeftCore.circuit_localLength,
      Gadgets.Equality.localLength_eq, Nat.add_zero,
      Operations.shallowChannels_append, Operations.shallowChannels_subcircuit,
      Operations.shallowChannels_assert, Operations.shallowChannels_interact,
      Operations.shallowChannels_nil, List.nil_append,
      ChannelInteraction.toRaw_channel, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false, or_self] at h_channel
    subst channel
    exact Or.inl List.mem_cons_self
  · intro env h_constraints
    unfold postWitness at h_constraints
    simp only [Circuit.bind_operations_eq, Circuit.pure_operations_eq, Circuit.operations,
      subcircuitWithAssertion, assertion, assertZero, HasAssertEq.assert_eq,
      Expression.assertEquals, Channel.pullIf, Circuit.localLength, Operations.localLength,
      FormalAssertion.toSubcircuit_localLength, GeneralFormalCircuit.toSubcircuit_localLength,
      U16MSBOperation.circuit_localLength, Readers.ALUTypeReader.circuit_localLength,
      Readers.RegisterWrite.circuit_localLength, ShiftLeftCore.circuit_localLength,
      Gadgets.Equality.localLength_eq, Nat.add_zero,
      ConstraintsHold.Shallow, Operations.forAllNoOffset_append,
      Operations.forAllNoOffset, true_and, and_true, eval_sub, Expression.eval] at h_constraints
    have h_bool := bool_of_mul_pred h_constraints
    rw [Operations.inChannelsOrRequirements_iff_forall_mem]
    intro interaction h_interaction
    unfold postWitness at h_interaction
    simp only [Circuit.bind_operations_eq, Circuit.pure_operations_eq, Circuit.operations,
      subcircuitWithAssertion, assertion, assertZero, HasAssertEq.assert_eq,
      Expression.assertEquals, Channel.pullIf, Circuit.localLength, Operations.localLength,
      FormalAssertion.toSubcircuit_localLength, GeneralFormalCircuit.toSubcircuit_localLength,
      U16MSBOperation.circuit_localLength, Readers.ALUTypeReader.circuit_localLength,
      Readers.RegisterWrite.circuit_localLength, ShiftLeftCore.circuit_localLength,
      Gadgets.Equality.localLength_eq, Nat.add_zero,
      Operations.shallowInteractions_append, Operations.shallowInteractions_subcircuit,
      Operations.shallowInteractions_assert, Operations.shallowInteractions_interact,
      Operations.shallowInteractions_nil, List.nil_append,
      List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at h_interaction
    rcases h_interaction with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      right <;>
      exact h_bool

/-- The folded witness prefix is structurally invisible to Clean's channel-requirement law; the
law is exactly the post-witness byte/memory argument above. -/
theorem requirementsChannelsLawful_main (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).RequirementsChannelsLawful
      [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw]
      [memoryChannel.toRaw] := by
  have postLaw := postWitness_requirementsChannelsLawful input
    ((witnessPrefix input).output offset) (offset + 31)
  dsimp only [Operations.RequirementsChannelsLawful] at postLaw ⊢
  obtain ⟨postSubcircuits, postChannels, postRequirements⟩ := postLaw
  refine ⟨?_, ?_, ?_⟩
  · simpa only [main, Circuit.bind_operations_eq, Circuit.operations,
      Circuit.localLength, Operations.localLength, GeneralFormalCircuit.toSubcircuit_localLength,
      Readers.CPUState.circuit_localLength, Nat.add_zero, witnessPrefixLocalLength_eq,
      subcircuitWithAssertion, witnessPrefix,
      Operations.subcircuitChannelsWithRequirements_append,
      Operations.subcircuitChannelsWithRequirements_subcircuit,
      Operations.subcircuitChannelsWithRequirements_witness,
      Operations.subcircuitChannelsWithRequirements_nil,
      GeneralFormalCircuit.toSubcircuit_channelsWithRequirements,
      Readers.CPUState.channelsWithRequirements_eq, List.nil_append] using postSubcircuits
  · intro channel h_channel
    apply postChannels channel
    simpa only [main, Circuit.bind_operations_eq, Circuit.operations,
      Circuit.localLength, Operations.localLength, GeneralFormalCircuit.toSubcircuit_localLength,
      Readers.CPUState.circuit_localLength, Nat.add_zero, witnessPrefixLocalLength_eq,
      subcircuitWithAssertion, witnessPrefix,
      Operations.shallowChannels_append, Operations.shallowChannels_subcircuit,
      Operations.shallowChannels_witness, Operations.shallowChannels_nil,
      List.nil_append] using h_channel
  · intro env h_constraints
    have postConstraints :
        ConstraintsHold.Shallow env
          ((postWitness input ((witnessPrefix input).output offset)).operations (offset + 31)) := by
      simpa only [main, Circuit.bind_operations_eq, Circuit.operations,
        Circuit.localLength, Operations.localLength, GeneralFormalCircuit.toSubcircuit_localLength,
        Readers.CPUState.circuit_localLength, Nat.add_zero, witnessPrefixLocalLength_eq,
        subcircuitWithAssertion, witnessPrefix, ConstraintsHold.Shallow,
        Operations.forAllNoOffset_append, Operations.forAllNoOffset,
        true_and] using h_constraints
    have postResult := postRequirements env postConstraints
    simpa only [main, Circuit.bind_operations_eq, Circuit.operations,
      Circuit.localLength, Operations.localLength, GeneralFormalCircuit.toSubcircuit_localLength,
      Readers.CPUState.circuit_localLength, Nat.add_zero, witnessPrefixLocalLength_eq,
      subcircuitWithAssertion, witnessPrefix, Operations.InChannelsOrRequirements,
      Operations.forAllNoOffset_append, Operations.forAllNoOffset,
      true_and] using postResult

end SP1Clean.ShiftLeftChip
