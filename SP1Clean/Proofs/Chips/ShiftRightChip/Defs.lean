import ToClean.Gadgets.Equality
import SP1Clean.Semantics.Specs.Chips.ShiftRight
import SP1Clean.Circuits.Gadgets.U16MSB
import SP1Clean.Proofs.Operations.ShiftRightOperation.Core
import SP1Clean.Proofs.Chips.ShiftRightChip.Core
import SP1Clean.Proofs.Chips.ShiftRightChip.Populate
import SP1Clean.Proofs.Chips.ShiftRightChip.Dispatch
import SP1Clean.Proofs.Chips.ShiftRightChip.Math
import SP1Clean.Proofs.Chips.ShiftRightChip.Flags
import SP1Clean.Native.Readers.CPUState.ChannelProjection
import SP1Clean.Native.Readers.ALUTypeReader
import SP1Clean.Native.Readers.RegisterWrite
import SP1Clean.Circuits.Channels.Channels
import Clean.Circuit.Basic
import Clean.Circuit.Subcircuit
import Clean.Circuit.Channel
import Clean.Utils.Tactics.ProvableStructDeriving

/-! # The ShiftRight chip row as a GeneralFormalCircuit

SRL/SRA/SRLW/SRAW share power encodings, sign-extension gadgets, limb decomposition and output
placement. The public RV64 contract lives in `Semantics/Specs/Chips/ShiftRight.lean`.

The circuit composes native readers and MSB gadgets with Clean-generated witnesses. Its bundled
proofs retain selector, padding and bounded-input obligations. Released Rust comparisons exercise
the actual SP1 row layout, assertions and interaction ledger.
-/

namespace SP1Clean.ShiftRightChip

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- The register-read operands the chip decomposes are 64-bit values (received facts from the offline
memory: the writer range-checked them). These are the `rs1`/`rs2` the `Spec` shifts. Lives here (not in
`Formal`) so the per-op `Soundness/<Op>.lean` split files can import it without a cycle through `Formal`. -/
def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.adapter.op_b_memory.prev_value ∧ Word.isU64 input.adapter.op_c_memory.prev_value

/-! ### Folded witness prefix

The eleven consecutive witness allocations are a dangerous value for definitional equality: a
consumer that only wants the later reader or selector-binding constraints can otherwise make Lean
normalize the complete 33-cell bind chain.  This plain `Circuit` helper is a pure repackaging (not a
new AIR subcircuit), so flattening it gives exactly the former witness operations and offsets.  The
three explicit normalization lemmas keep the helper folded until a caller deliberately asks for its
output, length, or operation list. -/

private structure WitnessVars (F : Type) where
  a : Word (Expression F)
  b_msb : Vector (Expression F) 1
  srw_msb : Vector (Expression F) 1
  c_bits : Vector (Expression F) 6
  sra_msb_v0123 : Vector (Expression F) 1
  v : Vector (Expression F) 3
  lower_limb : Word (Expression F)
  higher_limb : Word (Expression F)
  limb_result : Word (Expression F)
  shift_u16 : Word (Expression F)
  word_imm : Vector (Expression F) 1

@[circuit_norm] private def witnessPrefix (input : Var Inputs (ZMod p)) :
    Circuit (ZMod p) (WitnessVars (ZMod p)) := fun offset =>
  let a := varFromOffset (Vector · 4) offset
  let b_msb := varFromOffset (Vector · 1) (offset + 4)
  let srw_msb := varFromOffset (Vector · 1) (offset + 4 + 1)
  let c_bits := varFromOffset (Vector · 6) (offset + 4 + 1 + 1)
  let sra_msb_v0123 := varFromOffset (Vector · 1) (offset + 4 + 1 + 1 + 6)
  let v := varFromOffset (Vector · 3) (offset + 4 + 1 + 1 + 6 + 1)
  let lower_limb := varFromOffset (Vector · 4) (offset + 4 + 1 + 1 + 6 + 1 + 3)
  let higher_limb := varFromOffset (Vector · 4) (offset + 4 + 1 + 1 + 6 + 1 + 3 + 4)
  let limb_result := varFromOffset (Vector · 4) (offset + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4)
  let shift_u16 :=
    varFromOffset (Vector · 4) (offset + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 4)
  let word_imm :=
    varFromOffset (Vector · 1) (offset + 4 + 1 + 1 + 6 + 1 + 3 + 4 + 4 + 4 + 4)
  (⟨a, b_msb, srw_msb, c_bits, sra_msb_v0123, v, lower_limb, higher_limb,
      limb_result, shift_u16, word_imm⟩,
    [ .witness 4 (populateAIR #v[input.isSrl, input.isSra, input.isSrlw, input.isSraw] input.adapter.op_b_memory.prev_value
        input.adapter.op_c_memory.prev_value[0]),
      .witness 1 (bMsbIR #v[input.isSrl, input.isSra, input.isSrlw, input.isSraw] input.adapter.op_b_memory.prev_value),
      .witness 1 (srwMsbIR #v[input.isSrl, input.isSra, input.isSrlw, input.isSraw] input.adapter.op_b_memory.prev_value
        input.adapter.op_c_memory.prev_value[0]),
      .witness 6 (ShiftLeftChip.cBitsIR input.adapter.op_c_memory.prev_value[0]),
      .witness 1 (sraMsbV0123IR #v[input.isSrl, input.isSra, input.isSrlw, input.isSraw] input.adapter.op_b_memory.prev_value
        input.adapter.op_c_memory.prev_value[0]),
      .witness 3 (vPowersInvIR input.adapter.op_c_memory.prev_value[0]),
      .witness 4 (lowerLimbIR #v[input.isSrl, input.isSra, input.isSrlw, input.isSraw] input.adapter.op_b_memory.prev_value
        input.adapter.op_c_memory.prev_value[0]),
      .witness 4 (higherLimbIR #v[input.isSrl, input.isSra, input.isSrlw, input.isSraw] input.adapter.op_b_memory.prev_value
        input.adapter.op_c_memory.prev_value[0]),
      .witness 4 (limbResultIR #v[input.isSrl, input.isSra, input.isSrlw, input.isSraw] input.adapter.op_b_memory.prev_value
        input.adapter.op_c_memory.prev_value[0]),
      .witness 4 (shiftU16IR #v[input.isSrl, input.isSra, input.isSrlw, input.isSraw] input.adapter.op_c_memory.prev_value[0]),
      .witness 1 (wordImmIR #v[input.isSrl, input.isSra, input.isSrlw, input.isSraw] input.adapter.imm_c) ])

omit [Fact (2 ^ 17 < p)] in
private theorem witnessListSubcircuitsConsistent
    (offset : ℕ) (c0 : WitgenIR (ZMod p) 4) (c1 c2 : WitgenIR (ZMod p) 1)
    (c3 : WitgenIR (ZMod p) 6) (c4 : WitgenIR (ZMod p) 1)
    (c5 : WitgenIR (ZMod p) 3) (c6 c7 c8 c9 : WitgenIR (ZMod p) 4)
    (c10 : WitgenIR (ZMod p) 1) :
    Operations.SubcircuitsConsistent offset
      [.witness 4 c0, .witness 1 c1, .witness 1 c2, .witness 6 c3,
       .witness 1 c4, .witness 3 c5, .witness 4 c6, .witness 4 c7,
       .witness 4 c8, .witness 4 c9, .witness 1 c10] := by
  simp only [Operations.SubcircuitsConsistent, Operations.forAll, true_and]

omit [Fact (2 ^ 17 < p)] in
private theorem witnessListChannelsLawful
    (c0 : WitgenIR (ZMod p) 4) (c1 c2 : WitgenIR (ZMod p) 1)
    (c3 : WitgenIR (ZMod p) 6) (c4 : WitgenIR (ZMod p) 1)
    (c5 : WitgenIR (ZMod p) 3) (c6 c7 c8 c9 : WitgenIR (ZMod p) 4)
    (c10 : WitgenIR (ZMod p) 1) :
    Operations.ChannelsLawful
      [.witness 4 c0, .witness 1 c1, .witness 1 c2, .witness 6 c3,
       .witness 1 c4, .witness 3 c5, .witness 4 c6, .witness 4 c7,
       .witness 4 c8, .witness 4 c9, .witness 1 c10] [] := by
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
  exact witnessListSubcircuitsConsistent offset _ _ _ _ _ _ _ _ _ _ _

omit [Fact (2 ^ 17 < p)] in
private theorem witnessPrefixChannelsLawful (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((witnessPrefix input).operations offset).ChannelsLawful [] := by
  unfold witnessPrefix Circuit.operations
  exact witnessListChannelsLawful _ _ _ _ _ _ _ _ _ _ _

private instance witnessPrefixExplicit (input : Var Inputs (ZMod p)) :
    ExplicitCircuit (witnessPrefix input) where
  output offset := (witnessPrefix input offset).1
  localLength _ := 33
  operations offset := (witnessPrefix input offset).2
  output_eq _ := rfl
  localLength_eq _ := by rfl
  operations_eq _ := rfl
  subcircuitsConsistent := witnessPrefixSubcircuitsConsistent input
  channelsWithGuarantees _ := []
  channelsLawful := witnessPrefixChannelsLawful input

/-- The ALU-reader input expressed over the opaque witness-prefix result. -/
@[circuit_norm] private def postWitnessReaderInput (input : Var Inputs (ZMod p))
    (witnesses : WitnessVars (ZMod p)) : Var Readers.ALUTypeReader.Inputs (ZMod p) :=
  ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high,
    input.state.clk_0_16 + input.state.clk_16_24 * 65536, input.state.pc,
    input.isSrl * (7 : Expression (ZMod p)) +
      input.isSra * (8 : Expression (ZMod p)) +
      input.isSrlw * (22 : Expression (ZMod p)) +
      input.isSraw * (23 : Expression (ZMod p)),
    witnesses.a[0], witnesses.a[1], witnesses.a[2], witnesses.a[3]⟩

/-- The post-witness circuit body.  Naming this pure composition keeps the large assertion tail
folded while structural consumers select the early reader boundary. -/
@[circuit_norm] private def postWitness (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p)) :
    Circuit (ZMod p) (Var Columns (ZMod p)) := do
  let a := witnesses.a
  let b_msb := witnesses.b_msb
  let srw_msb := witnesses.srw_msb
  let c_bits := witnesses.c_bits
  let sra_msb_v0123 := witnesses.sra_msb_v0123
  let v := witnesses.v
  let lower_limb := witnesses.lower_limb
  let higher_limb := witnesses.higher_limb
  let limb_result := witnesses.limb_result
  let shift_u16 := witnesses.shift_u16
  let is_srl := input.isSrl; let is_sra := input.isSra; let is_srlw := input.isSrlw
  let is_sraw := input.isSraw; let is_w_imm := witnesses.word_imm[0]
  assertion U16MSBOperation.circuit ⟨input.adapter.op_b_memory.prev_value[3], ⟨b_msb[0]⟩, is_sra⟩
  assertion U16MSBOperation.circuit ⟨input.adapter.op_b_memory.prev_value[1], ⟨b_msb[0]⟩, is_sraw⟩
  assertion U16MSBOperation.circuit ⟨a[1], ⟨srw_msb[0]⟩, is_srlw + is_sraw⟩
  -- `ALUTypeReader` is now a `GeneralFormalCircuit` (SC Phase 2pre) — composed via the GFC `CoeFun`
  -- (`subcircuitWithAssertion`), discarding its `unit` output. Its `Spec` (Contracts) is unchanged.
  let _ ← Readers.ALUTypeReader.circuit (postWitnessReaderInput input witnesses)
  -- Option B: the op_a (`rd`) write Memory **push** is composed here (factored OUT of the reader), *after*
  -- the shift placement, so `isU64 a` (the result range-check, `isU64_sound`) discharges its requirement.
  -- The write access clock is the recombined low clock `+ 4` (matching the reader's op_a `RegisterAccessCols`).
  -- **Gate = the variant flag-sum** `is_srl + is_sra + is_srlw + is_sraw` (= SP1's `is_real`, `sr/mod.rs:335`:
  -- "All interactions are done with multiplicity `is_real`", their sum): the result `a` is range-checked only
  -- when a variant fires (`sum = 1`), so the write's `isU64 a` requirement is sound exactly on those rows.
  assertion Readers.RegisterWrite.circuit
    ⟨input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 4,
     input.adapter.op_a, a, is_srl + is_sra + is_srlw + is_sraw⟩
  -- `is_real` boolean gate emitted **inline** (`assertZero`, not `=== 0`) so the `enabled = is_real`
  -- selector is visible to `ConstraintsHold.Shallow` as a chip-owned constraint (the `VmTables`
  -- re-base that motivated this was investigated and deferred — roadmap W11).
  assertZero (input.is_real * (input.is_real - 1))
  -- The chip-local assertions retain the exact Rust order.  The four flag booleans and combined
  -- boolean gate stay at parent level: the latter must be visible to `ConstraintsHold.Shallow` to
  -- discharge the off-gate byte requirements.  The remaining 53 assertions form a genuine folded
  -- proof boundary, whose virtual-subcircuit elaboration preserves the flat operation sequence.
  let cols : Var Columns (ZMod p) :=
    ⟨input.state, input.adapter, a, ⟨b_msb[0]⟩, ⟨srw_msb[0]⟩, c_bits, sra_msb_v0123[0],
      v[0], v[1], v[2], lower_limb, higher_limb, limb_result, shift_u16,
      is_srl, is_sra, is_srlw, is_sraw, is_w_imm⟩
  is_srl * (is_srl - 1) === 0
  is_sra * (is_sra - 1) === 0
  is_srlw * (is_srlw - 1) === 0
  is_sraw * (is_sraw - 1) === 0
  let gate := is_srl + is_sra + is_srlw + is_sraw
  assertion ShiftRightCore.circuit cols
  -- The byte-range pulls are gated by `gate = is_srl+is_sra+is_srlw+is_sraw`.
  let b0 := c_bits[0]; let b1 := c_bits[1]; let b2 := c_bits[2]
  let b3 := c_bits[3]; let b4 := c_bits[4]; let b5 := c_bits[5]
  let bitShift : Expression (ZMod p) := b0 * 1 + b1 * 2 + b2 * 4 + b3 * 8
  let shamt : Expression (ZMod p) := bitShift + b4 * 16 + b5 * 32
  let e84 : Expression (ZMod p) := (input.adapter.op_c_memory.prev_value[0] - shamt) * (64 : ZMod p)⁻¹
  byteChannel.pullIf gate
    (⟨6, e84, Expression.const ((10 : ℕ) : ZMod p), 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, lower_limb[0], bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, higher_limb[0], 16 - bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, lower_limb[1], bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, higher_limb[1], 16 - bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, lower_limb[2], bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, higher_limb[2], 16 - bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, lower_limb[3], bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  byteChannel.pullIf gate
    (⟨6, higher_limb[3], 16 - bitShift, 0⟩ : ByteRow (Expression (ZMod p)))
  return cols

/-- Compose the threaded `CPUState`/`ALUTypeReader` reader blocks and the **three** `U16MSBOperation`
gadgets (`b_msb` on `op_b` limb 3 gated `is_sra` and limb 1 gated `is_sraw`; `srw_msb` on `a[1]` gated
`is_srlw + is_sraw`), witness the shift column block, gate `is_real`, emit the inline shift
assertions and nine byte-range pulls, and assemble the native
`Columns` struct. -/
def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) (Var Columns (ZMod p)) := do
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
  iterate 3 apply subcircuitMem_bind_right
  apply subcircuitMem_bind_left
  simp only [subcircuitWithAssertion, Circuit.operations,
    Operations.subcircuits_subcircuit, Operations.subcircuits_nil, List.mem_singleton,
    circuit_norm, Nat.add_zero]

/-- The exact ALU-reader input assembled after the folded 33-cell witness prefix.  This is a
structural chip interface used by grounding proofs; it does not duplicate the reader's semantics. -/
def aluReaderInput (input : Var Inputs (ZMod p)) (offset : ℕ) :
    Var Readers.ALUTypeReader.Inputs (ZMod p) :=
  ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high,
    input.state.clk_0_16 + input.state.clk_16_24 * 65536, input.state.pc,
    input.isSrl * 7 + input.isSra * 8 +
      input.isSrlw * 22 + input.isSraw * 23,
    var ⟨offset⟩, var ⟨offset + 1⟩, var ⟨offset + 2⟩, var ⟨offset + 3⟩⟩

omit [Fact (2 ^ 17 < p)] in
private theorem witnessPrefixLocalLength_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    (witnessPrefix input).localLength offset = 33 := by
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
              ⟨input.adapter.op_b_memory.prev_value[3],
                ⟨witnesses.b_msb[0]⟩, input.isSra⟩).operations
                  offset).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((U16MSBOperation.main
              ⟨input.adapter.op_b_memory.prev_value[1],
                ⟨witnesses.b_msb[0]⟩, input.isSraw⟩).operations
                  offset).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((U16MSBOperation.main
              ⟨witnesses.a[1], ⟨witnesses.srw_msb[0]⟩,
                input.isSrlw + input.isSraw⟩).operations
                  offset).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Readers.ALUTypeReader.main
              (postWitnessReaderInput input witnesses)).operations offset).constraints) ∧
       (ProvableStruct.eval env input).is_real *
          ((ProvableStruct.eval env input).is_real - 1) = 0 ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Gadgets.Equality.main (M := field)
              (input.isSrl * (input.isSrl - 1),
                0)).operations offset).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Gadgets.Equality.main (M := field)
              (input.isSra * (input.isSra - 1),
                0)).operations offset).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Gadgets.Equality.main (M := field)
              (input.isSrlw * (input.isSrlw - 1),
                0)).operations offset).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Gadgets.Equality.main (M := field)
              (input.isSraw * (input.isSraw - 1),
                0)).operations offset).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((ShiftRightCore.main
              ((postWitness input witnesses).output offset)).operations
                offset).constraints)) := by
  simp only [postWitness, circuit_norm, List.map_append,
    List.forall_append, List.forall_cons,
    constraints_formalAssertion, constraints_generalFormalCircuit,
    U16MSBOperation.circuit, Readers.ALUTypeReader.circuit, FormalCircuitBase.localLength,
    Readers.RegisterWrite.circuit, Readers.RegisterWrite.main,
    ShiftRightCore.circuit]

private theorem cpuCircuitLocalLength_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    (Readers.CPUState.circuit
      ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]],
        8, input.is_real⟩).localLength offset = 0 := by
  simp only [circuit_norm]

/-- Channel projections of the whole chip can discard the witness-only prefix before inspecting
the post-witness body.  This is the structural normalization boundary for consumers that must not
force the 33-cell witness generator chain while merely classifying interactions. -/
theorem interactionsWith_main_decompose (input : Var Inputs (ZMod p)) (offset : ℕ)
    (channel : RawChannel (ZMod p)) :
    ((main input).operations offset).interactionsWith channel =
      ((Readers.CPUState.circuit
        ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]],
          8, input.is_real⟩).operations offset).interactionsWith channel ++
      ((postWitness input ((witnessPrefix input).output offset)).operations
        (offset + 33)).interactionsWith channel := by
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
    Readers.RegisterWrite.circuit_localLength, ShiftRightCore.circuit_localLength,
    Gadgets.Equality.localLength_eq, Nat.add_zero]
  simp only [heq, Operations.interactionsWith_append,
    ShiftRightCore.interactionsWith_subcircuit_eq_nil,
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

/-- `CPUState` contributes the whole chip's exact State-channel interaction list; the folded
post-witness body has no State interaction. -/
theorem interactionsWith_main_state_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).interactionsWith stateChannel.toRaw =
      (Readers.CPUState.stateInteractions
        ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]],
          8, input.is_real⟩).map ChannelInteraction.toRaw := by
  rw [interactionsWith_main_decompose, postWitness_stateInteractions_eq]
  simp only [Circuit.operations, subcircuitWithAssertion,
    Readers.CPUState.interactionsWith_state_subcircuit,
    Operations.interactionsWith_nil, List.append_nil]

/-- ShiftRight's State pair written directly over the chip inputs. -/
def exposedStateInteractions (input : Var Inputs (ZMod p)) :
    List (ChannelInteraction (stateChannel (p := p))) :=
  [ stateChannel.pulledIf input.is_real
      ⟨input.state.clk_high,
        input.state.clk_0_16 + input.state.clk_16_24 * 65536,
        input.state.pc[0], input.state.pc[1], input.state.pc[2]⟩,
    stateChannel.pushedIf input.is_real
      ⟨input.state.clk_high,
        input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 8,
        input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]⟩ ]

/-- Direct-input form of ShiftRight's exact State projection. -/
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

/-- The Program-fetch opcode selected by the committed inputs. -/
def exposedOpcode (input : Var Inputs (ZMod p)) : Expression (ZMod p) :=
  input.isSrl * 7 + input.isSra * 8 +
    input.isSrlw * 22 + input.isSraw * 23

/-- Exact Byte-channel list emitted by ShiftRight's native composition. -/
def exposedByteInteractions (input : Var Inputs (ZMod p)) (offset : ℕ) :
    List (ChannelInteraction (byteChannel (p := p))) :=
  let a : Word (Expression (ZMod p)) :=
    Vector.mapRange 4 fun i => var { index := offset + i }
  let cBits : Vector (Expression (ZMod p)) 6 :=
    Vector.mapRange 6 fun i => var { index := offset + 6 + i }
  let lowerLimb : Word (Expression (ZMod p)) :=
    Vector.mapRange 4 fun i => var { index := offset + 16 + i }
  let higherLimb : Word (Expression (ZMod p)) :=
    Vector.mapRange 4 fun i => var { index := offset + 20 + i }
  let bMsb : Expression (ZMod p) := var { index := offset + 4 }
  let srwMsb : Expression (ZMod p) := var { index := offset + 5 }
  let isSra : Expression (ZMod p) := input.isSra
  let isSrlw : Expression (ZMod p) := input.isSrlw
  let isSraw : Expression (ZMod p) := input.isSraw
  let gate : Expression (ZMod p) := input.is_real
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
    byteChannel.pulledIf isSra
      ⟨6, (2 : Expression (ZMod p)) *
          input.adapter.op_b_memory.prev_value[3] - bMsb * 65536,
        Expression.const ((16 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf isSraw
      ⟨6, (2 : Expression (ZMod p)) *
          input.adapter.op_b_memory.prev_value[1] - bMsb * 65536,
        Expression.const ((16 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf (isSrlw + isSraw)
      ⟨6, (2 : Expression (ZMod p)) * a[1] - srwMsb * 65536,
        Expression.const ((16 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf input.is_real
      ⟨6, input.adapter.op_a_memory.access_timestamp.diff_low_limb,
        Expression.const ((16 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf input.is_real
      ⟨3, 0,
        (clkLow + 4 -
          input.adapter.op_a_memory.access_timestamp.prev_low - 1 -
          input.adapter.op_a_memory.access_timestamp.diff_low_limb) *
            (65536 : ZMod p)⁻¹, 0⟩,
    byteChannel.pulledIf input.is_real
      ⟨6, input.adapter.op_b_memory.access_timestamp.diff_low_limb,
        Expression.const ((16 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf input.is_real
      ⟨3, 0,
        (clkLow + 3 -
          input.adapter.op_b_memory.access_timestamp.prev_low - 1 -
          input.adapter.op_b_memory.access_timestamp.diff_low_limb) *
            (65536 : ZMod p)⁻¹, 0⟩,
    byteChannel.pulledIf (input.is_real - input.adapter.imm_c)
      ⟨6, input.adapter.op_c_memory.access_timestamp.diff_low_limb,
        Expression.const ((16 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf (input.is_real - input.adapter.imm_c)
      ⟨3, 0,
        (clkLow + 2 -
          input.adapter.op_c_memory.access_timestamp.prev_low - 1 -
          input.adapter.op_c_memory.access_timestamp.diff_low_limb) *
            (65536 : ZMod p)⁻¹, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, shiftHigh, Expression.const ((10 : ℕ) : ZMod p), 0⟩,
    byteChannel.pulledIf gate
      ⟨6, lowerLimb[0], bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, higherLimb[0], 16 - bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, lowerLimb[1], bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, higherLimb[1], 16 - bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, lowerLimb[2], bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, higherLimb[2], 16 - bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, lowerLimb[3], bitShift, 0⟩,
    byteChannel.pulledIf gate
      ⟨6, higherLimb[3], 16 - bitShift, 0⟩ ]

private def shiftRangeByteInteractionsRaw
    (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p)) :
    List (AbstractInteraction (ZMod p)) :=
  let gate : Expression (ZMod p) :=
    input.isSrl + input.isSra +
      input.isSrlw + input.isSraw
  let bitShift : Expression (ZMod p) :=
    witnesses.c_bits[0] * (1 : Expression (ZMod p)) +
      witnesses.c_bits[1] * (2 : Expression (ZMod p)) +
      witnesses.c_bits[2] * (4 : Expression (ZMod p)) +
      witnesses.c_bits[3] * (8 : Expression (ZMod p))
  let shiftHigh : Expression (ZMod p) :=
    (input.adapter.op_c_memory.prev_value[0] -
      (bitShift +
        witnesses.c_bits[4] * (16 : Expression (ZMod p)) +
        witnesses.c_bits[5] * (32 : Expression (ZMod p)))) *
          Expression.const ((64 : ZMod p)⁻¹)
  [ (byteChannel.pulledIf gate
      ⟨6, shiftHigh, Expression.const ((10 : ℕ) : ZMod p), 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.lower_limb[0], bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.higher_limb[0], 16 - bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.lower_limb[1], bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.higher_limb[1], 16 - bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.lower_limb[2], bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.higher_limb[2], 16 - bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.lower_limb[3], bitShift, 0⟩).toRaw,
    (byteChannel.pulledIf gate
      ⟨6, witnesses.higher_limb[3], 16 - bitShift, 0⟩).toRaw ]

private theorem postWitness_byteInteractions_eq
    (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p))
    (offset : ℕ) :
    ((postWitness input witnesses).operations offset).interactionsWith
        byteChannel.toRaw =
      (U16MSBOperation.byteInteractions
        ⟨input.adapter.op_b_memory.prev_value[3], ⟨witnesses.b_msb[0]⟩, input.isSra⟩).map
          ChannelInteraction.toRaw ++
      (U16MSBOperation.byteInteractions
        ⟨input.adapter.op_b_memory.prev_value[1], ⟨witnesses.b_msb[0]⟩, input.isSraw⟩).map
          ChannelInteraction.toRaw ++
      (U16MSBOperation.byteInteractions
        ⟨witnesses.a[1], ⟨witnesses.srw_msb[0]⟩, input.isSrlw + input.isSraw⟩).map
          ChannelInteraction.toRaw ++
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
    ShiftRightCore.interactionsWith_subcircuit_eq_nil,
    heq,
    Operations.interactionsWith_assert,
    Operations.interactionsWith_nil,
    List.nil_append]
  simp only [shiftRangeByteInteractionsRaw, circuit_norm,
    List.cons_append, List.nil_append]

/-- The exact Byte interaction list of the whole folded ShiftRight chip. -/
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
    Circuit.output, Inputs.is_real,
    ProvableType.varFromOffset_fields, Vector.getElem_mapRange,
    List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, Nat.reduceAdd, Nat.add_assoc]

/-- ShiftRight's exact Memory-channel interaction list.  This structural definition lives beside
`main`; the semantic `circuit` bundle merely exposes it. -/
def exposedMemoryInteractions (input : Var Inputs (ZMod p)) (offset : ℕ) :
    List (ChannelInteraction (memoryChannel (p := p))) :=
  [ memoryChannel.pulledIf input.is_real
      ⟨input.state.clk_high, input.adapter.op_a_memory.access_timestamp.prev_low,
       input.adapter.op_a, 0, 0, input.adapter.op_a_memory.prev_value⟩,
    memoryChannel.pulledIf input.is_real
      ⟨input.state.clk_high, input.adapter.op_b_memory.access_timestamp.prev_low,
       input.adapter.op_b, 0, 0, input.adapter.op_b_memory.prev_value⟩,
    memoryChannel.pushedIf input.is_real
      ⟨input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 3,
       input.adapter.op_b, 0, 0, input.adapter.op_b_memory.prev_value⟩,
    memoryChannel.pulledIf (input.is_real - input.adapter.imm_c)
      ⟨input.state.clk_high, input.adapter.op_c_memory.access_timestamp.prev_low,
       input.adapter.op_c[0], 0, 0, input.adapter.op_c_memory.prev_value⟩,
    memoryChannel.pushedIf (input.is_real - input.adapter.imm_c)
      ⟨input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 2,
       input.adapter.op_c[0], 0, 0, input.adapter.op_c_memory.prev_value⟩,
    memoryChannel.pushedIf (input.is_real)
      ⟨input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 4,
       input.adapter.op_a, 0, 0, Vector.mapRange 4 fun i => var { index := offset + i }⟩ ]

private theorem postWitness_memoryInteractions_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((postWitness input ((witnessPrefix input).output offset)).operations
        (offset + 33)).interactionsWith memoryChannel.toRaw =
      (exposedMemoryInteractions input offset).map ChannelInteraction.toRaw := by
  unfold postWitness
  simp only [Circuit.bind_operations_eq, Circuit.pure_operations_eq, Circuit.operations,
    subcircuitWithAssertion, assertion, assertZero, HasAssertEq.assert_eq,
    Expression.assertEquals, Channel.pullIf, Circuit.localLength, Operations.localLength,
    FormalAssertion.toSubcircuit_localLength, GeneralFormalCircuit.toSubcircuit_localLength,
    U16MSBOperation.circuit_localLength, Readers.ALUTypeReader.circuit_localLength,
    Readers.RegisterWrite.circuit_localLength, ShiftRightCore.circuit_localLength,
    Gadgets.Equality.localLength_eq, Nat.add_zero]
  simp only [Soundness.aluTypeReader_memoryInteractions_subcircuit,
    Soundness.registerWrite_memoryInteractions_subcircuit,
    ShiftRightCore.interactionsWith_subcircuit_eq_nil,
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
  simp only [exposedMemoryInteractions, Inputs.is_real, witnessPrefix, Circuit.output,
    Vector.mapRange, List.map_cons, List.map_nil]
  rfl

/-- The exact Memory interaction list of the whole folded ShiftRight chip. -/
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

/-- The exact Program fetch emitted by ShiftRight's ALU adapter. -/
def exposedProgramInteractions (input : Var Inputs (ZMod p)) :
    List (ChannelInteraction (programChannel (p := p))) :=
  [ programChannel.pulledIf input.is_real
      ⟨input.state.pc[0], input.state.pc[1], input.state.pc[2], exposedOpcode input,
       input.adapter.op_a, #v[input.adapter.op_b, 0, 0, 0], input.adapter.op_c,
       input.adapter.op_a_0, 0, input.adapter.imm_c⟩ ]

private theorem postWitness_programInteractions_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((postWitness input ((witnessPrefix input).output offset)).operations
        (offset + 33)).interactionsWith programChannel.toRaw =
      (exposedProgramInteractions input).map ChannelInteraction.toRaw := by
  unfold postWitness
  simp only [Circuit.bind_operations_eq, Circuit.pure_operations_eq, Circuit.operations,
    subcircuitWithAssertion, assertion, assertZero, HasAssertEq.assert_eq,
    Expression.assertEquals, Channel.pullIf, Circuit.localLength, Operations.localLength,
    FormalAssertion.toSubcircuit_localLength, GeneralFormalCircuit.toSubcircuit_localLength,
    U16MSBOperation.circuit_localLength, Readers.ALUTypeReader.circuit_localLength,
    Readers.RegisterWrite.circuit_localLength, ShiftRightCore.circuit_localLength,
    Gadgets.Equality.localLength_eq, Nat.add_zero]
  simp only [Operations.interactionsWith_append,
    Soundness.aluTypeReader_programInteractions_subcircuit,
    ShiftRightCore.interactionsWith_subcircuit_eq_nil,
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
  simp only [postWitnessReaderInput, exposedProgramInteractions, exposedOpcode,
    witnessPrefix, Circuit.output, List.map_cons, List.map_nil]

/-- The exact Program interaction of the whole folded ShiftRight chip. -/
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
    ⟨offset + 33, Readers.ALUTypeReader.circuit.toSubcircuit (offset + 33)
      (aluReaderInput input offset)⟩ ∈ ((main input).operations offset).subcircuits := by
  unfold main
  apply subcircuitMem_bind_right
  apply subcircuitMem_bind_right
  simpa only [cpuCircuitLocalLength_eq, witnessPrefixLocalLength_eq,
    postWitnessReaderInput_witnessPrefixOutput, Nat.add_zero] using
    aluReader_mem_postWitness input ((witnessPrefix input).output offset) (offset + 33)

private theorem srlBool_mem_postWitness
    (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p)) (offset : ℕ) :
    input.isSrl * (input.isSrl - 1) - 0 ∈
      ((postWitness input witnesses).operations offset).constraints := by
  unfold postWitness
  iterate 6 apply constraintMem_bind_right
  apply constraintMem_bind_left
  exact equalityAssertionConstraint_mem
    (input.isSrl * (input.isSrl - 1))
    (0 : Expression (ZMod p)) _

private theorem sraBool_mem_postWitness
    (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p)) (offset : ℕ) :
    input.isSra * (input.isSra - 1) - 0 ∈
      ((postWitness input witnesses).operations offset).constraints := by
  unfold postWitness
  iterate 7 apply constraintMem_bind_right
  apply constraintMem_bind_left
  exact equalityAssertionConstraint_mem
    (input.isSra * (input.isSra - 1))
    (0 : Expression (ZMod p)) _

private theorem srlwBool_mem_postWitness
    (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p)) (offset : ℕ) :
    input.isSrlw * (input.isSrlw - 1) - 0 ∈
      ((postWitness input witnesses).operations offset).constraints := by
  unfold postWitness
  iterate 8 apply constraintMem_bind_right
  apply constraintMem_bind_left
  exact equalityAssertionConstraint_mem
    (input.isSrlw * (input.isSrlw - 1))
    (0 : Expression (ZMod p)) _

private theorem srawBool_mem_postWitness
    (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p)) (offset : ℕ) :
    input.isSraw * (input.isSraw - 1) - 0 ∈
      ((postWitness input witnesses).operations offset).constraints := by
  unfold postWitness
  iterate 9 apply constraintMem_bind_right
  apply constraintMem_bind_left
  exact equalityAssertionConstraint_mem
    (input.isSraw * (input.isSraw - 1))
    (0 : Expression (ZMod p)) _

private theorem core_mem_postWitness
    (input : Var Inputs (ZMod p)) (witnesses : WitnessVars (ZMod p)) (offset : ℕ) :
    ⟨offset, ShiftRightCore.circuit.toSubcircuit offset
      ((postWitness input witnesses).output offset)⟩ ∈
      ((postWitness input witnesses).operations offset).subcircuits := by
  unfold postWitness
  iterate 6 apply subcircuitMem_bind_right
  iterate 4 apply subcircuitMem_bind_right_zero (hlen := equalityAssertionLocalLength_eq _ _ _)
  apply subcircuitMem_bind_left
  simp only [assertion, Circuit.operations, Operations.subcircuits_subcircuit,
    Operations.subcircuits_nil, List.mem_singleton, circuit_norm, Nat.add_zero]

/-- The exact row passed to the folded arithmetic core after the witness prefix. -/
def coreInput (input : Var Inputs (ZMod p)) (offset : ℕ) :
    Var Columns (ZMod p) :=
  (postWitness input ((witnessPrefix input).output offset)).output (offset + 33)

@[circuit_norm] theorem coreInput_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    coreInput input offset =
      (⟨input.state, input.adapter,
        varFromOffset (Vector · 4) offset,
        ⟨var { index := offset + 4 }⟩, ⟨var { index := offset + 5 }⟩,
        varFromOffset (Vector · 6) (offset + 6),
        var { index := offset + 12 },
        var { index := offset + 13 }, var { index := offset + 14 },
        var { index := offset + 15 },
        varFromOffset (Vector · 4) (offset + 16),
        varFromOffset (Vector · 4) (offset + 20),
        varFromOffset (Vector · 4) (offset + 24),
        varFromOffset (Vector · 4) (offset + 28),
        input.isSrl, input.isSra,
        input.isSrlw, input.isSraw,
        var { index := offset + 32 }⟩ : Var Columns (ZMod p)) := rfl

private theorem constraints_main_bind_decompose
    (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).constraints =
      ((Readers.CPUState.circuit
        ⟨input.state,
          #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]],
          8, input.is_real⟩).operations offset).constraints ++
      ((postWitness input ((witnessPrefix input).output offset)).operations
        (offset + 33)).constraints := by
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

/-- Exact folded decomposition of every native ShiftRight assertion. The 33-cell witness generator
stays opaque while the canonical readers, three MSB checks, selector gates, and folded 53-assert
arithmetic tail remain visible as complete blocks. -/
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
              ⟨input.adapter.op_b_memory.prev_value[3],
                ⟨var { index := offset + 4 }⟩,
                input.isSra⟩).operations
                  (offset + 33)).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((U16MSBOperation.main
              ⟨input.adapter.op_b_memory.prev_value[1],
                ⟨var { index := offset + 4 }⟩,
                input.isSraw⟩).operations
                  (offset + 33)).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((U16MSBOperation.main
              ⟨(varFromOffset (Vector · 4) offset)[1],
                ⟨var { index := offset + 5 }⟩,
                input.isSrlw +
                  input.isSraw⟩).operations
                  (offset + 33)).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Readers.ALUTypeReader.main
              (aluReaderInput input offset)).operations
                (offset + 33)).constraints) ∧
       (ProvableStruct.eval env input).is_real *
          ((ProvableStruct.eval env input).is_real - 1) = 0 ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Gadgets.Equality.main (M := field)
              (input.isSrl *
                  (input.isSrl - 1),
                0)).operations (offset + 33)).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Gadgets.Equality.main (M := field)
              (input.isSra *
                  (input.isSra - 1),
                0)).operations (offset + 33)).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Gadgets.Equality.main (M := field)
              (input.isSrlw *
                  (input.isSrlw - 1),
                0)).operations (offset + 33)).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((Gadgets.Equality.main (M := field)
              (input.isSraw *
                  (input.isSraw - 1),
                0)).operations (offset + 33)).constraints) ∧
       List.Forall (· = 0)
          (List.map (Expression.eval env)
            ((ShiftRightCore.main
              (coreInput input offset)).operations
                (offset + 33)).constraints)) := by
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
    Nat.add_assoc, Nat.reduceAdd]

/-- The `is_srl` boolean assertion is retained at the post-witness offset. -/
theorem srlBool_mem_constraints (input : Var Inputs (ZMod p)) (offset : ℕ) :
    input.isSrl * (input.isSrl - 1) - 0 ∈
      ((main input).operations offset).constraints := by
  unfold main
  apply constraintMem_bind_right
  apply constraintMem_bind_right
  simpa only [cpuCircuitLocalLength_eq, witnessPrefixLocalLength_eq,
    Nat.add_zero] using
    srlBool_mem_postWitness input ((witnessPrefix input).output offset) (offset + 33)

/-- The `is_sra` boolean assertion is retained at the post-witness offset. -/
theorem sraBool_mem_constraints (input : Var Inputs (ZMod p)) (offset : ℕ) :
    input.isSra * (input.isSra - 1) - 0 ∈
      ((main input).operations offset).constraints := by
  unfold main
  apply constraintMem_bind_right
  apply constraintMem_bind_right
  simpa only [cpuCircuitLocalLength_eq, witnessPrefixLocalLength_eq,
    Nat.add_zero] using
    sraBool_mem_postWitness input ((witnessPrefix input).output offset) (offset + 33)

/-- The `is_srlw` boolean assertion is retained at the post-witness offset. -/
theorem srlwBool_mem_constraints (input : Var Inputs (ZMod p)) (offset : ℕ) :
    input.isSrlw * (input.isSrlw - 1) - 0 ∈
      ((main input).operations offset).constraints := by
  unfold main
  apply constraintMem_bind_right
  apply constraintMem_bind_right
  simpa only [cpuCircuitLocalLength_eq, witnessPrefixLocalLength_eq,
    Nat.add_zero] using
    srlwBool_mem_postWitness input ((witnessPrefix input).output offset) (offset + 33)

/-- The `is_sraw` boolean assertion is retained at the post-witness offset. -/
theorem srawBool_mem_constraints (input : Var Inputs (ZMod p)) (offset : ℕ) :
    input.isSraw * (input.isSraw - 1) - 0 ∈
      ((main input).operations offset).constraints := by
  unfold main
  apply constraintMem_bind_right
  apply constraintMem_bind_right
  simpa only [cpuCircuitLocalLength_eq, witnessPrefixLocalLength_eq,
    Nat.add_zero] using
    srawBool_mem_postWitness input ((witnessPrefix input).output offset) (offset + 33)

/-- The folded arithmetic core is retained at the post-witness offset. -/
theorem core_mem_subcircuits (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ⟨offset + 33,
      ShiftRightCore.circuit.toSubcircuit (offset + 33)
        (coreInput input offset)⟩ ∈
      ((main input).operations offset).subcircuits := by
  unfold main
  apply subcircuitMem_bind_right
  apply subcircuitMem_bind_right
  simpa only [cpuCircuitLocalLength_eq, witnessPrefixLocalLength_eq,
    coreInput, Nat.add_zero] using
    core_mem_postWitness input ((witnessPrefix input).output offset) (offset + 33)

instance elaborated : ElaboratedCircuit (ZMod p) Inputs Columns main := by
  elaborate_circuit_with {
    channelsWithGuarantees :=
      [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw]
  }

set_option linter.unusedSectionVars false in
@[circuit_norm] lemma channelsWithGuarantees_eq :
    ((elaborated (p := p)).channelsWithGuarantees : List (RawChannel (ZMod p)))
      = [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw] := rfl
set_option linter.unusedSectionVars false in
-- `↓` (pre-order): fires on the public projection before `simp` reduces the derived instance.
@[circuit_norm ↓] lemma localLength_eq (x : Var Inputs (ZMod p)) :
    (elaborated (p := p)).localLength x = 33 := rfl

/-- The completed ShiftRight row, exposed without unfolding the folded witness circuit. -/
@[circuit_norm ↓] lemma directOutput_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    (elaborated (p := p)).output input offset =
      (⟨input.state, input.adapter,
        varFromOffset (Vector · 4) offset,
        ⟨var { index := offset + 4 }⟩, ⟨var { index := offset + 5 }⟩,
        varFromOffset (Vector · 6) (offset + 6),
        var { index := offset + 12 },
        var { index := offset + 13 }, var { index := offset + 14 },
        var { index := offset + 15 },
        varFromOffset (Vector · 4) (offset + 16),
        varFromOffset (Vector · 4) (offset + 20),
        varFromOffset (Vector · 4) (offset + 24),
        varFromOffset (Vector · 4) (offset + 28),
        input.isSrl, input.isSra,
        input.isSrlw, input.isSraw,
        var { index := offset + 32 }⟩ : Var Columns (ZMod p)) := rfl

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
      Readers.RegisterWrite.circuit_localLength, ShiftRightCore.circuit_localLength,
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
      Readers.RegisterWrite.circuit_localLength, ShiftRightCore.circuit_localLength,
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
      Readers.RegisterWrite.circuit_localLength, ShiftRightCore.circuit_localLength,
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
      Readers.RegisterWrite.circuit_localLength, ShiftRightCore.circuit_localLength,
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
    ((witnessPrefix input).output offset) (offset + 33)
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
          ((postWitness input ((witnessPrefix input).output offset)).operations (offset + 33)) := by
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

/-! ## Result-word range for RegisterWrite

Every variant selects its placed limbs from bounded reassembled pieces or sign
fills. The shared result bound also supplies the operand for the word MSB gadget. -/

set_option linter.unusedSectionVars false in
/-- **SRL/SRA result range** (`e14 = is_srl + is_sra = 1`). From the one-hot byte-shift selectors
(`su_k` boolean, `Σ su_k = 1`), the 16 `e14`-gated placement asserts, and the per-limb atomic bounds
(`lr0`/`lr1`/`lr2`, the sign-fill `lr3f = limb_result[3] + sraFill`, and `bmsbFill`), every result limb
is a `u16`. -/
lemma srl_sra_a_isU64 {e14 a0 a1 a2 a3 su0 su1 su2 su3 lr0 lr1 lr2 lr3f bmsbFill : ZMod p}
    (he14 : e14 = 1)
    (hsu0b : su0 = 0 ∨ su0 = 1) (hsu1b : su1 = 0 ∨ su1 = 1) (hsu2b : su2 = 0 ∨ su2 = 1)
    (hsum : su0 + su1 + su2 + su3 = 1)
    (hb0 : lr0.val < 2 ^ 16) (hb1 : lr1.val < 2 ^ 16) (hb2 : lr2.val < 2 ^ 16)
    (hbf : lr3f.val < 2 ^ 16) (hbm : bmsbFill.val < 2 ^ 16)
    (h0 : e14 * (su0 * (a0 - lr0)) = 0) (h1 : e14 * (su0 * (a1 - lr1)) = 0)
    (h2 : e14 * (su0 * (a2 - lr2)) = 0) (h3 : e14 * (su0 * (a3 - lr3f)) = 0)
    (h4 : e14 * (su1 * (a0 - lr1)) = 0) (h5 : e14 * (su1 * (a1 - lr2)) = 0)
    (h6 : e14 * (su1 * (a2 - lr3f)) = 0) (h7 : e14 * (su1 * (a3 - bmsbFill)) = 0)
    (h8 : e14 * (su2 * (a0 - lr2)) = 0) (h9 : e14 * (su2 * (a1 - lr3f)) = 0)
    (h10 : e14 * (su2 * (a2 - bmsbFill)) = 0) (h11 : e14 * (su2 * (a3 - bmsbFill)) = 0)
    (h12 : e14 * (su3 * (a0 - lr3f)) = 0) (h13 : e14 * (su3 * (a1 - bmsbFill)) = 0)
    (h14 : e14 * (su3 * (a2 - bmsbFill)) = 0) (h15 : e14 * (su3 * (a3 - bmsbFill)) = 0) :
    a0.val < 2 ^ 16 ∧ a1.val < 2 ^ 16 ∧ a2.val < 2 ^ 16 ∧ a3.val < 2 ^ 16 := by
  subst he14
  simp only [one_mul] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rcases hsu0b with e0 | e0
  · rcases hsu1b with e1 | e1
    · rcases hsu2b with e2 | e2
      · have e3 : su3 = 1 := by rw [e0, e1, e2] at hsum; linear_combination hsum
        rw [e3, one_mul] at h12 h13 h14 h15
        exact ⟨by rw [sub_eq_zero.mp h12]; exact hbf, by rw [sub_eq_zero.mp h13]; exact hbm,
          by rw [sub_eq_zero.mp h14]; exact hbm, by rw [sub_eq_zero.mp h15]; exact hbm⟩
      · rw [e2, one_mul] at h8 h9 h10 h11
        exact ⟨by rw [sub_eq_zero.mp h8]; exact hb2, by rw [sub_eq_zero.mp h9]; exact hbf,
          by rw [sub_eq_zero.mp h10]; exact hbm, by rw [sub_eq_zero.mp h11]; exact hbm⟩
    · rw [e1, one_mul] at h4 h5 h6 h7
      exact ⟨by rw [sub_eq_zero.mp h4]; exact hb1, by rw [sub_eq_zero.mp h5]; exact hb2,
        by rw [sub_eq_zero.mp h6]; exact hbf, by rw [sub_eq_zero.mp h7]; exact hbm⟩
  · rw [e0, one_mul] at h0 h1 h2 h3
    exact ⟨by rw [sub_eq_zero.mp h0]; exact hb0, by rw [sub_eq_zero.mp h1]; exact hb1,
      by rw [sub_eq_zero.mp h2]; exact hb2, by rw [sub_eq_zero.mp h3]; exact hbf⟩

/-- **SRLW/SRAW result range** (`e13 = is_srlw + is_sraw = 1`). The byte shift is `cb4 ∈ {0,1}` (so only
`su0`/`su1` are hot); `a0`/`a1` come from the low-two placement asserts (`lr0`, the sign-fill `lr1f`,
`bmsbFill`); `a2 = a3 = srwmsb·65535` (the de-gated word sign fill). The `srw_msb` bit is supplied by
`hsrw_of` (the `U16MSB` gadget, which needs the just-derived `a1 < 2^16`). Every result limb is a `u16`. -/
lemma srlw_sraw_a_isU64 {e13 cb4 a0 a1 a2 a3 su0 su1 su2 su3 lr0 lr1f bmsbFill srwmsb : ZMod p}
    (he13 : e13 = 1) (hcb4 : cb4 = 0 ∨ cb4 = 1)
    (hs0sel : su0 * (cb4 - 0) = 0) (hs1sel : su1 * (cb4 - 1) = 0)
    (hs2sel : su2 * (cb4 - 2) = 0) (hs3sel : su3 * (cb4 - 3) = 0)
    (hsum : su0 + su1 + su2 + su3 = 1)
    (hb0 : lr0.val < 2 ^ 16) (hb1f : lr1f.val < 2 ^ 16) (hbm : bmsbFill.val < 2 ^ 16)
    (hsrw_of : a1.val < 2 ^ 16 → srwmsb = 0 ∨ srwmsb = 1)
    (hw0 : e13 * (su0 * (a0 - lr0)) = 0) (hw1 : e13 * (su0 * (a1 - lr1f)) = 0)
    (hw2 : e13 * (su1 * (a0 - lr1f)) = 0) (hw3 : e13 * (su1 * (a1 - bmsbFill)) = 0)
    (hw4 : e13 * (a2 - srwmsb * 65535) = 0) (hw5 : e13 * (a3 - srwmsb * 65535) = 0) :
    a0.val < 2 ^ 16 ∧ a1.val < 2 ^ 16 ∧ a2.val < 2 ^ 16 ∧ a3.val < 2 ^ 16 := by
  subst he13
  simp only [one_mul] at hw0 hw1 hw2 hw3 hw4 hw5
  have ha2 : a2 = srwmsb * 65535 := sub_eq_zero.mp hw4
  have ha3 : a3 = srwmsb * 65535 := sub_eq_zero.mp hw5
  have low : a0.val < 2 ^ 16 ∧ a1.val < 2 ^ 16 := by
    rcases ShiftBounds.wordSelector hcb4 hs0sel hs1sel hs2sel hs3sel hsum with
      ⟨-, hs0⟩ | ⟨-, hs1⟩
    · rw [hs0, one_mul] at hw0 hw1
      exact ⟨by rw [sub_eq_zero.mp hw0]; exact hb0, by rw [sub_eq_zero.mp hw1]; exact hb1f⟩
    · rw [hs1, one_mul] at hw2 hw3
      exact ⟨by rw [sub_eq_zero.mp hw2]; exact hb1f, by rw [sub_eq_zero.mp hw3]; exact hbm⟩
  obtain ⟨ha0, ha1⟩ := low
  have hsrwfill := ShiftBounds.signFill_lt (hsrw_of ha1)
  exact ⟨ha0, ha1, by rw [ha2]; exact hsrwfill, by rw [ha3]; exact hsrwfill⟩

open ShiftBounds (withinLimb)

/-- On any active right shift the value committed to RegisterWrite is a word. The low
part of limb zero is discarded. The other seven Byte lookups bound the surviving parts
before the selectors place them and the MSB gadgets supply the sign bits. -/
lemma CoreSpec.result_isU64 {cols : Columns (ZMod p)} (hcore : CoreSpec cols)
    (hsrc : cols.adapter.op_b_memory.prev_value.isU64)
    (hmsb : U16MSBOperation.circuit.Assumptions
        ⟨cols.adapter.op_b_memory.prev_value[3], cols.b_msb, cols.is_sra⟩ →
      U16MSBOperation.circuit.Spec ⟨cols.adapter.op_b_memory.prev_value[3], cols.b_msb, cols.is_sra⟩)
    (hword : U16MSBOperation.circuit.Assumptions ⟨cols.a[1], cols.srw_msb, cols.is_srlw + cols.is_sraw⟩ →
      U16MSBOperation.circuit.Spec ⟨cols.a[1], cols.srw_msb, cols.is_srlw + cols.is_sraw⟩)
    (hsrl : cols.is_srl * (cols.is_srl - 1) = 0)
    (hsra : cols.is_sra * (cols.is_sra - 1) = 0)
    (hsrlw : cols.is_srlw * (cols.is_srlw - 1) = 0)
    (hsraw : cols.is_sraw * (cols.is_sraw - 1) = 0)
    (active : cols.is_srl + cols.is_sra + cols.is_srlw + cols.is_sraw = 1)
    (hhi0 : ByteRowSpec ⟨6, cols.higher_limb[0], 16 - withinLimb cols.c_bits, 0⟩)
    (hlo1 : ByteRowSpec ⟨6, cols.lower_limb[1], withinLimb cols.c_bits, 0⟩)
    (hhi1 : ByteRowSpec ⟨6, cols.higher_limb[1], 16 - withinLimb cols.c_bits, 0⟩)
    (hlo2 : ByteRowSpec ⟨6, cols.lower_limb[2], withinLimb cols.c_bits, 0⟩)
    (hhi2 : ByteRowSpec ⟨6, cols.higher_limb[2], 16 - withinLimb cols.c_bits, 0⟩)
    (hlo3 : ByteRowSpec ⟨6, cols.lower_limb[3], withinLimb cols.c_bits, 0⟩)
    (hhi3 : ByteRowSpec ⟨6, cols.higher_limb[3], 16 - withinLimb cols.c_bits, 0⟩) :
    Word.isU64 cols.a := by
  obtain ⟨-, b0, b1, b2, b3, b4, -,
    s0w, s0b, s1w, s1b, s2w, s2b, s3w, -, onehot, v01, v012, v0123,
    -, -, split2, -, lr0, lr1, lr2, lr3, -, fill, -,
    o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15,
    w0, w1, w2, w3, w4, w5, -⟩ := hcore
  have bit0 := bool_of_mul_pred b0
  have bit1 := bool_of_mul_pred b1
  have bit2 := bool_of_mul_pred b2
  have bit3 := bool_of_mul_pred b3
  have ev01 := sub_eq_zero.mp v01
  have ev012 := sub_eq_zero.mp v012
  have ev0123 := sub_eq_zero.mp v0123
  simp only [sub_eq_add_neg] at ev01 ev012 ev0123
  have hi0 := byteRowSpec_range_val hhi0
  have lo1 := byteRowSpec_range_val hlo1
  have hi1 := byteRowSpec_range_val hhi1
  have lo2 := byteRowSpec_range_val hlo2
  have hi2 := byteRowSpec_range_val hhi2
  have lo3 := byteRowSpec_range_val hlo3
  simp only [withinLimb, ShiftBounds.cb4sum_natCast] at hi0 lo1 hi1 lo2 hi2 lo3
  rw [active, one_mul] at onehot
  have sum := sub_eq_zero.mp onehot
  have msb : cols.b_msb.msb = 0 ∨ cols.b_msb.msb = 1 :=
    (hmsb ⟨fun _ => hsrc 3, bool_of_mul_pred hsra⟩).1
  have hsign : (cols.b_msb.msb * 65535).val < 2 ^ 16 := ShiftBounds.signFill_lt msb
  have bound0 : cols.limb_result[0].val < 2 ^ 16 := by
    rw [sub_eq_zero.mp lr0]
    exact ShiftRightMath.limb_result_lt bit0 bit1 bit2 bit3 ev01 ev012 ev0123 hi0 lo1
  -- Both widths sign-fill the highest surviving limb in exactly the same way.
  have filled {x : ZMod p} (hx : x.val < 2 ^ (16 - withinLimb cols.c_bits).val) :
      (x + (cols.b_msb.msb * 65536 - cols.sra_msb_v0123)).val < 2 ^ 16 := by
    rw [sub_eq_zero.mp fill]
    simp only [withinLimb, ShiftBounds.cb4sum_natCast] at hx
    rcases msb with h | h
    · simp only [h, zero_mul, sub_zero, add_zero]
      have bound := ShiftRightMath.limb_result_lt (ll := 0) bit0 bit1 bit2 bit3 ev01 ev012 ev0123 hx
        (by rw [ZMod.val_zero]; positivity)
      rw [zero_mul, add_zero] at bound
      exact bound
    · rw [h, one_mul, one_mul, show (65536 : ZMod p) = ((65536 : ℕ) : ZMod p) by push_cast; rfl]
      exact ShiftRightMath.sign_fill_lt bit0 bit1 bit2 bit3 ev01 ev012 ev0123 hx
  suffices cols.a[0].val < 2 ^ 16 ∧ cols.a[1].val < 2 ^ 16 ∧
      cols.a[2].val < 2 ^ 16 ∧ cols.a[3].val < 2 ^ 16 by
    exact Word.isU64_of_cases this.1 this.2.1 this.2.2.1 this.2.2.2
  rcases pair_flag (bool_of_mul_pred hsrl) (bool_of_mul_pred hsra)
      (bool_of_mul_pred hsrlw) (bool_of_mul_pred hsraw) (Or.inr active) with word | word
  · have full : cols.is_srl + cols.is_sra = 1 := by linear_combination active - word
    have bound1 : cols.limb_result[1].val < 2 ^ 16 := by
      rw [sub_eq_zero.mp lr1]
      exact ShiftRightMath.limb_result_lt bit0 bit1 bit2 bit3 ev01 ev012 ev0123 hi1 lo2
    have bound2 : cols.limb_result[2].val < 2 ^ 16 := by
      rw [sub_eq_zero.mp lr2]
      exact ShiftRightMath.limb_result_lt bit0 bit1 bit2 bit3 ev01 ev012 ev0123 hi2 lo3
    have bound3 : (cols.limb_result[3] + (cols.b_msb.msb * 65536 - cols.sra_msb_v0123)).val < 2 ^ 16 := by
      rw [sub_eq_zero.mp lr3]
      exact filled (byteRowSpec_range_val hhi3)
    exact srl_sra_a_isU64 full (bool_of_mul_pred s0b) (bool_of_mul_pred s1b)
      (bool_of_mul_pred s2b) sum bound0 bound1 bound2 bound3 hsign
      o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15
  · have full : cols.is_srl + cols.is_sra = 0 := by linear_combination active - word
    -- The inactive upper half forces the carry from limb two into limb one to vanish.
    rw [full, mul_zero, zero_sub, neg_eq_zero] at split2
    obtain ⟨-, lo2zero⟩ := ShiftRightMath.higher_lower_zero bit0 bit1 bit2 bit3 ev01 ev012 ev0123
      hi2 lo2 split2
    have bound1 : (cols.limb_result[1] + (cols.b_msb.msb * 65536 - cols.sra_msb_v0123)).val < 2 ^ 16 := by
      rw [sub_eq_zero.mp lr1, lo2zero, zero_mul, add_zero]
      exact filled (byteRowSpec_range_val hhi1)
    have wordBit : cols.a[1].val < 2 ^ 16 → cols.srw_msb.msb = 0 ∨ cols.srw_msb.msb = 1 :=
      fun ha1 => (hword ⟨fun _ => ha1, Or.inr word⟩).1
    simp only [full, mul_zero, add_zero] at s0w s1w s2w s3w
    exact srlw_sraw_a_isU64 word (bool_of_mul_pred b4) s0w s1w s2w s3w sum
      bound0 bound1 hsign wordBit w0 w1 w2 w3 w4 w5

/-- A word right shift is determined by the low five shift bits and the source sign
bit. SRLW and nonnegative SRAW use the same quotient. Negative SRAW uses the quotient
of the complemented low word. All three paths sign-extend the second result limb. -/
lemma CoreSpec.wordSemantics {cols : Columns (ZMod p)} (hcore : CoreSpec cols)
    (hsrc : cols.adapter.op_b_memory.prev_value.isU64)
    (hcount : cols.adapter.op_c_memory.prev_value.isU64)
    (hreg : cols.a.isU64)
    (hmsb : U16MSBOperation.circuit.Assumptions
        ⟨cols.adapter.op_b_memory.prev_value[1], cols.b_msb, cols.is_sraw⟩ →
      U16MSBOperation.circuit.Spec ⟨cols.adapter.op_b_memory.prev_value[1], cols.b_msb, cols.is_sraw⟩)
    (hword : U16MSBOperation.circuit.Assumptions ⟨cols.a[1], cols.srw_msb, cols.is_srlw + cols.is_sraw⟩ →
      U16MSBOperation.circuit.Spec ⟨cols.a[1], cols.srw_msb, cols.is_srlw + cols.is_sraw⟩)
    (hsrl : cols.is_srl = 0) (hsra : cols.is_sra = 0)
    (active : cols.is_srl + cols.is_sra + cols.is_srlw + cols.is_sraw = 1)
    (count : ByteRowSpec ⟨6, (cols.adapter.op_c_memory.prev_value[0] -
      (withinLimb cols.c_bits + cols.c_bits[4] * 16 + cols.c_bits[5] * 32)) * 64⁻¹, 10, 0⟩)
    (hlo0 : ByteRowSpec ⟨6, cols.lower_limb[0], withinLimb cols.c_bits, 0⟩)
    (hhi0 : ByteRowSpec ⟨6, cols.higher_limb[0], 16 - withinLimb cols.c_bits, 0⟩)
    (hlo1 : ByteRowSpec ⟨6, cols.lower_limb[1], withinLimb cols.c_bits, 0⟩)
    (hhi1 : ByteRowSpec ⟨6, cols.higher_limb[1], 16 - withinLimb cols.c_bits, 0⟩)
    (hlo2 : ByteRowSpec ⟨6, cols.lower_limb[2], withinLimb cols.c_bits, 0⟩)
    (hhi2 : ByteRowSpec ⟨6, cols.higher_limb[2], 16 - withinLimb cols.c_bits, 0⟩) :
    (cols.is_srlw = 1 → Word.toBitVec64 cols.a =
      RV64.srlw (Word.toBitVec64 cols.adapter.op_c_memory.prev_value)
        (Word.toBitVec64 cols.adapter.op_b_memory.prev_value)) ∧
    (cols.is_sraw = 1 → Word.toBitVec64 cols.a =
      RV64.sraw (Word.toBitVec64 cols.adapter.op_c_memory.prev_value)
        (Word.toBitVec64 cols.adapter.op_b_memory.prev_value)) := by
  obtain ⟨-, b0, b1, b2, b3, b4, b5, s0, -, s1, -, s2, -, s3, -, onehot,
    v01, v012, v0123, split0, split1, split2, -, lr0, lr1, -, -, logicalSign, fill, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    w0, w1, w2, w3, w4, w5, -⟩ := hcore
  have bit0 := bool_of_mul_pred b0
  have bit1 := bool_of_mul_pred b1
  have bit2 := bool_of_mul_pred b2
  have bit3 := bool_of_mul_pred b3
  have bit4 := bool_of_mul_pred b4
  have ev01 := sub_eq_zero.mp v01
  have ev012 := sub_eq_zero.mp v012
  have ev0123 := sub_eq_zero.mp v0123
  simp only [sub_eq_add_neg] at ev01 ev012 ev0123
  have lo0 := byteRowSpec_range_val hlo0
  have hi0 := byteRowSpec_range_val hhi0
  have lo1 := byteRowSpec_range_val hlo1
  have hi1 := byteRowSpec_range_val hhi1
  have lo2 := byteRowSpec_range_val hlo2
  have hi2 := byteRowSpec_range_val hhi2
  simp only [withinLimb, ShiftBounds.cb4sum_natCast] at lo0 hi0 lo1 hi1 lo2 hi2
  have shift : cols.adapter.op_c_memory.prev_value[0].val % 32 =
      (cols.c_bits[0] + cols.c_bits[1] * 2 + cols.c_bits[2] * 4 +
        cols.c_bits[3] * 8 + cols.c_bits[4] * 16).val := by
    refine ShiftRightMath.is_mod_32 bit0 bit1 bit2 bit3 bit4 (bool_of_mul_pred b5) (hcount 0) ?_
    have bound := (byteRowSpec_range (n := 10) _ (by decide)).mp count
    rw [withinLimb, mul_one, show (2 : ℕ) ^ 10 = 1024 by norm_num] at bound
    exact bound
  -- Only two source limbs survive. The disabled third split contributes no carry.
  have dec0 := sub_eq_zero.mp split0
  have dec1 := sub_eq_zero.mp split1
  have cast16 : (65536 : ZMod p) = ((65536 : ℕ) : ZMod p) := by push_cast; rfl
  rw [cast16] at dec0 dec1
  rw [hsrl, hsra, zero_add, mul_zero, zero_sub, neg_eq_zero] at split2
  obtain ⟨-, lo2zero⟩ := ShiftRightMath.higher_lower_zero bit0 bit1 bit2 bit3 ev01 ev012 ev0123
    hi2 lo2 split2
  have result0 := sub_eq_zero.mp lr0
  have result1 := sub_eq_zero.mp lr1
  rw [lo2zero, zero_mul, add_zero] at result1
  have word : cols.is_srlw + cols.is_sraw = 1 := by simpa only [hsrl, hsra, zero_add] using active
  rw [active, one_mul] at onehot
  simp only [hsrl, hsra, zero_add, mul_zero, add_zero] at s0 s1 s2 s3
  have position := ShiftBounds.wordSelector bit4 s0 s1 s2 s3 (sub_eq_zero.mp onehot)
  rw [word, one_mul] at w0 w1 w2 w3 w4 w5
  have msb := (hword ⟨fun _ => hreg 1, Or.inr word⟩).2 word
  have logical (sign : cols.b_msb.msb = 0) :
      (HWord.toBitVec32 #v[cols.a[0], cols.a[1]]).toNat =
        (HWord.toBitVec32 #v[cols.adapter.op_b_memory.prev_value[0],
          cols.adapter.op_b_memory.prev_value[1]]).toNat / 2 ^ (cols.adapter.op_c_memory.prev_value[0].val % 32) := by
    rw [shift]
    simp only [sub_eq_zero.mp fill, sign, zero_mul, sub_zero, add_zero] at w1 w2 w3
    rcases position with ⟨bit, sel⟩ | ⟨bit, sel⟩
    · rw [sel, one_mul] at w0 w1
      rw [sub_eq_zero.mp w0, sub_eq_zero.mp w1, result0, result1]
      exact ShiftRightMath.srlw_dispatch_0 bit0 bit1 bit2 bit3 bit ev01 ev012 ev0123
        lo0 hi0 lo1 hi1 dec0 dec1
    · rw [sel, one_mul] at w2 w3
      rw [sub_eq_zero.mp w2, w3, result1]
      exact ShiftRightMath.srlw_dispatch_1 bit0 bit1 bit2 bit3 bit ev01 ev012 ev0123
        lo0 hi0 lo1 hi1 dec0 dec1
  constructor
  · intro srlw
    rw [hsrl, srlw, zero_add, one_mul] at logicalSign
    exact srlw_div_to_bitvec cols.a _ _ hsrc hcount _ (hreg 0) (hreg 1) msb
      (sub_eq_zero.mp w4) (sub_eq_zero.mp w5) (logical logicalSign)
  · intro sraw
    have sourceSign := (hmsb ⟨fun _ => hsrc 1, Or.inr sraw⟩).2 sraw
    have lowSign := low32_msb_eq_b1 hsrc
    by_cases negative : cols.adapter.op_b_memory.prev_value[1].val ≥ 32768
    · refine sraw_div_to_bitvec_true cols.a _ _ hsrc hcount _ (hreg 0) (hreg 1) msb
        (sub_eq_zero.mp w4) (sub_eq_zero.mp w5) (by rw [lowSign]; simp [negative]) ?_
      have sign : cols.b_msb.msb = 1 := sourceSign.trans (ite_eq_left negative)
      rw [shift]
      simp only [sub_eq_zero.mp fill, sign, one_mul] at w1 w2 w3
      rcases position with ⟨bit, sel⟩ | ⟨bit, sel⟩
      · rw [sel, one_mul] at w0 w1
        rw [sub_eq_zero.mp w0, sub_eq_zero.mp w1, result0, result1, cast16]
        exact ShiftRightMath.sraw_dispatch_0_msb1 bit0 bit1 bit2 bit3 bit ev01 ev012 ev0123
          lo0 hi0 lo1 hi1 dec0 dec1
      · rw [sel, one_mul] at w2 w3
        rw [sub_eq_zero.mp w2, sub_eq_zero.mp w3, result1, cast16,
          show (65535 : ZMod p) = ((65535 : ℕ) : ZMod p) by push_cast; rfl]
        exact ShiftRightMath.sraw_dispatch_1_msb1 bit0 bit1 bit2 bit3 bit ev01 ev012 ev0123
          lo0 hi0 lo1 hi1 dec0 dec1
    · have sign : cols.b_msb.msb = 0 := sourceSign.trans (ite_eq_right negative)
      exact sraw_div_to_bitvec_false cols.a _ _ hsrc hcount _ (hreg 0) (hreg 1) msb
        (sub_eq_zero.mp w4) (sub_eq_zero.mp w5) (by rw [lowSign]; simp [negative]) (logical sign)

end SP1Clean.ShiftRightChip
