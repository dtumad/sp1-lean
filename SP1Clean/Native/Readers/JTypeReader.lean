module

public import SP1Clean.FormalModel.Contracts.Readers
public import SP1Clean.Math.Word
public import SP1Clean.Circuits.Channels.Channels
import ToClean.Circuit.InteractionRecovery
public import SP1Clean.Native.Readers.RegisterAccessCols
public import SP1Clean.Circuits.Types.JTypeReader
public import Clean.Circuit.Basic
public import Clean.Circuit.Subcircuit
public import Clean.Circuit.Channel
public import Clean.Gadgets.Equality
import Clean.Utils.Tactics.ProvableStructDeriving
public import Clean.Gadgets.Boolean

/-! # Destination access for JAL and AUIPC

The adapter (`crates/core/machine/src/adapter/register/j_type.rs`) pulls
the instruction on a trusted row. Both source operands are immediates, so
only the destination needs a register timestamp and a previous Memory record.
The zero selector constrains all four result limbs. The enclosing chip uses
`RegisterWrite` to publish the new word at offset 4.
-/

public section

open Clean

namespace SP1Clean.Readers.JTypeReader

open Circuit
open SP1Clean.Channels (byteChannel memoryChannel MemoryMsg programChannel ProgramMsg)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Component-wise evaluation of the folded J-type reader row — the counterpart of
`RTypeReader.eval_cols` / `ITypeReader.eval_cols` / `ALUTypeReader.eval_cols`, which J-type lacked.
Consumers rewrite this instead of asking unification to unfold the derived `ProvableStruct`
evaluator through the nested register-access block. -/
theorem eval_cols {F : Type} [FiniteField F]
    (env : Environment F) (cols : Circuits.Types.JTypeReader (Expression F)) :
    Eval.eval env cols =
      ({ op_a := Eval.eval env cols.op_a,
         op_a_memory := Eval.eval env cols.op_a_memory,
         op_a_0 := Eval.eval env cols.op_a_0,
         op_b_imm := Eval.eval env cols.op_b_imm,
         op_c_imm := Eval.eval env cols.op_c_imm } : Circuits.Types.JTypeReader F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]
  rfl

/-- Compose a single `RegisterAccessCols` for op_a (write at `clk_low + 4`) for the timestamp byte checks;
impose the four zeroing gates; emit the Program bus (`imm_b = imm_c = 1`, op_b/op_c the immediate words)
and the op_a read-prior Memory interaction. The Program guarantee supplies `op_a_0` booleanity on
trusted rows, exactly as in the upstream AIR. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  let cols := input.cols
  assertion RegisterAccessCols.circuit ⟨cols.op_a_memory, input.is_real, input.clk_low + 4⟩
  -- A binary fetch selector discharges the off-gate requirement. On trusted rows
  -- the Program guarantee supplies the decode bounds in `Spec`.
  assertZero (input.is_trusted * (input.is_trusted - 1))
  programChannel.pullIf input.is_trusted
    (⟨input.pc[0], input.pc[1], input.pc[2], input.opcode,
      cols.op_a, cols.op_b_imm, cols.op_c_imm, cols.op_a_0, 1, 1⟩ :
      ProgramMsg (Expression (ZMod p)))
  cols.op_a_0 * input.wv0 === 0
  cols.op_a_0 * input.wv1 === 0
  cols.op_a_0 * input.wv2 === 0
  cols.op_a_0 * input.wv3 === 0
  -- The destination pull supplies the previous word. `RegisterWrite` handles the new word.
  memoryChannel.pullIf input.is_real
    (⟨input.clk_high, cols.op_a_memory.access_timestamp.prev_low, cols.op_a, 0, 0,
      cols.op_a_memory.prev_value⟩ : MemoryMsg (Expression (ZMod p)))

instance elaborated : ElaboratedCircuit (ZMod p) Inputs unit main := by
  elaborate_circuit_with {
    -- Byte checks come from the composed `RegisterAccessCols`; the Program fetch and the op_a
    -- read-prior pull carry guarantees. The op_a write lives in `RegisterWrite`, so this reader has
    -- no Memory push; `memoryChannel` is still declared in the bundle's `channelsWithRequirements`
    -- below.
    channelsWithGuarantees := [byteChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw]
  }

@[circuit_norm] lemma channelsWithGuarantees_eq :
    ((elaborated (p := p)).channelsWithGuarantees : List (RawChannel (ZMod p)))
      = [byteChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw] := rfl
@[circuit_norm] lemma localLength_eq (x : Var Inputs (ZMod p)) :
    (elaborated (p := p)).localLength x = 0 := rfl

/-- Binary selectors enable the row and the fetch independently. Only the enclosing chip
publishes a register write, so this adapter has no read-back clock to bound. -/
@[expose] def Assumptions (input : Inputs (ZMod p)) : Prop :=
  (input.is_real = 0 ∨ input.is_real = 1) ∧ (input.is_trusted = 0 ∨ input.is_trusted = 1)

/-! ### `ProverData`-lifted forms

The reader keeps a uniform `GeneralFormalCircuit` interface, but its contract is row-local.  Committed-ROM
membership is a global preprocessing/balance fact rather than a prover assumption of this circuit. -/

/-- The soundness assumption, lifted to ignore `ProverData`. -/
@[expose] def AssumptionsD (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop := Assumptions input

/-- The soundness spec, lifted to ignore the `unit` output and `ProverData`. -/
@[expose] def SpecD (input : Inputs (ZMod p)) (_ : unit (ZMod p)) (_ : ProverData (ZMod p)) : Prop := Spec input

/-- The row-local completeness assumption. -/
@[expose] def ProverAssumptionsD (input : Inputs (ZMod p)) (_data : ProverData (ZMod p))
    (_ : ProverHint (ZMod p)) : Prop :=
  Assumptions input ∧ Spec input

theorem soundness : GeneralFormalCircuit.Soundness (ZMod p) main AssumptionsD SpecD := by
  circuit_proof_start
  -- `h_holds`: the `RegisterAccessCols` sub, the inline `is_trusted` gate `h_trust`, the **program pull's
  -- guarantee** `h_prog` (`ProgramMsg.RowSpec`, including `op_a_0` booleanity), the zeroing gates, then
  -- the **memory pull's guarantee** `h_mem_a` (`MemoryMsg.isU64` of op_a's `prev_value`, and
  -- `MemoryMsg.ClkBound` of its `prev_low` access clock).
  simp only [circuit_norm, AssumptionsD, SpecD, memoryChannel, MemoryMsg.isU64, MemoryMsg.ClkBound,
    programChannel] at h_holds h_assumptions ⊢
  obtain ⟨h_rac_a, h_trust, h_prog, z0, z1, z2, z3, h_mem_a⟩ := h_holds
  have htbin := bool_of_mul_pred h_trust
  -- Spec: decode bounds (from program pull) + op_a `isU64` **and** its prior record's 24-bit clock bound
  -- (from the memory pull — the whole-`Word` message and the message's `clk_low` *being* the block's
  -- `prev_low` make the pull guarantee pair the Spec conjunct pair verbatim). Requirements: rac (Or.inr),
  -- program off-gate (vacuous), mem pull off-gate (vacuous). This reader has **no** memory push (op_a's
  -- write is factored into `Readers/RegisterWrite.circuit`), so it owes no `ClkBound` `Assumptions`.
  refine ⟨⟨⟨z0, z1, z2, z3⟩, (fun ht => ?_),
      h_rac_a h_assumptions.1, fun ht => ?_,
      fun ht2 => h_mem_a (by rw [show input_is_real = 1 from ht2])⟩,
    Or.inr h_assumptions.1,
    htbin,
    h_assumptions.1⟩
  · exact (h_prog (by rw [show input_is_trusted = 1 from ht])).2.2.2.2
  -- Decode bounds are exactly the structural Program-channel guarantee.
  · obtain ⟨ha, hp0, hp1, hp2, _⟩ := h_prog (by rw [show input_is_trusted = 1 from ht])
    exact ⟨ha, hp0, hp1, hp2⟩

theorem completeness :
    GeneralFormalCircuit.Completeness (Output := unit) (ZMod p) main ProverAssumptionsD
      (fun _ _ _ => True) := by
  circuit_proof_start
  simp only [ProverAssumptionsD] at h_assumptions
  obtain ⟨h_assumptions, h_spec⟩ := h_assumptions
  obtain ⟨hreal, htrust⟩ := h_assumptions
  -- `h_spec` supplies the zeroing gates `z*`, Program-derived conditional `op_a_0` binary `hbin`,
  -- the `RegisterAccessCols`
  -- sub-`Spec`, the gated decode bounds (now dropped — the program **pull** is supplied by `h_prog`'s
  -- `ProgTruth`, not derived from the Spec), and the op_a `isU64` `hisu` — discharging the
  -- memory **pull** (the push does NOT appear in completeness goals).
  obtain ⟨⟨z0, z1, z2, z3⟩, hbin, hrac_a, hdec, hisu⟩ := h_spec
  -- `hbin`/`htrust` carry `{record}.field` projections; `dsimp` iota-reduces them to the destructured
  -- atoms so the `rw`-gates below match.
  dsimp only at hbin htrust
  refine ⟨⟨hreal, hrac_a⟩, ?_, ?_, z0, z1, z2, z3, ?_⟩
  · rcases htrust with h | h <;> rw [h] <;> simp   -- `is_trusted` gate
  · -- Prove the structural Program row from the semantic reader Spec.
    intro ht
    obtain ⟨ha, hp0, hp1, hp2⟩ := hdec ht
    exact ⟨ha, hp0, hp1, hp2, hbin ht⟩
  · -- mem pull: the guarantee pair (`isU64` of the whole `Word`, `ClkBound` of the message's `clk_low`,
    -- which *is* the block's `prev_low`) is the Spec's op_a conjunct pair verbatim.
    simp only [memoryChannel, MemoryMsg.isU64, MemoryMsg.ClkBound]
    exact fun hneg => hisu hneg

/-- The native J-type reader as a Clean `GeneralFormalCircuit`: composes a single `RegisterAccessCols`
for op_a, imposes the zeroing gates, and emits the Program/Memory buses. `op_a_0` booleanity is obtained
from the Program guarantee on trusted rows rather than strengthened locally. -/
@[expose] def circuit : GeneralFormalCircuit (ZMod p) Inputs unit :=
  -- The timestamp checks and the binary fetch gate discharge the Byte and
  -- Program requirements. The enclosing chip handles Memory.
  { main, elaborated,
    Assumptions := AssumptionsD, Spec := SpecD,
    ProverAssumptions := ProverAssumptionsD, ProverSpec := fun _ _ _ => True,
    soundness := soundness, completeness := completeness,
    channelsWithRequirements := [memoryChannel.toRaw],
    requirementsChannelsLawful := by
      simp only [circuit_norm, seval, main, RegisterAccessCols.circuit,
        ← IsBool.iff_mul_sub_one, IsBool]
      tauto }

@[circuit_norm] lemma circuit_localLength (x : Var Inputs (ZMod p)) :
    circuit.localLength x = 0 := rfl

/-- The destination register contributes the only timestamp checks. -/
@[expose] def byteInteractions (input : Var Inputs (ZMod p)) :
    List (ChannelInteraction (byteChannel (p := p))) :=
  RegisterAccessCols.byteInteractions ⟨input.cols.op_a_memory, input.is_real, input.clk_low + 4⟩

/-- The reader contributes exactly the Byte checks of its register accesses. -/
theorem interactionsWith_byte_subcircuit (input : Var Inputs (ZMod p))
    (offset : ℕ) (ops : Operations (ZMod p)) :
    Operations.interactionsWith byteChannel.toRaw
        (.subcircuit ((circuit (p := p)).toSubcircuit offset input) :: ops) =
      (byteInteractions input).map ChannelInteraction.toRaw ++
        Operations.interactionsWith byteChannel.toRaw ops := by
  refine InteractionRecovery.interactionsWith_generalSubcircuit_of_main_exact_list
    circuit byteChannel.toRaw input offset ops _ ?_
  change ((main input).operations offset).interactionsWith byteChannel.toRaw = _
  simp only [main, Circuit.operations, Circuit.bind_def, assertion]
  simp only [Operations.interactionsWith_append, RegisterAccessCols.interactionsWith_byte_subcircuit]
  simp [byteInteractions, RegisterAccessCols.byteInteractions, Gadgets.Equality.main,
    FormalAssertion.toSubcircuit_interactions, circuit_norm]

end SP1Clean.Readers.JTypeReader

/-! ## Reader-local Program-fetch interface

The named Program payload plus the exact `main`-level and compositional subcircuit projections of
this reader's one Program pull.  Chip `exposedChannels_eq` proofs and `Soundness/TypedProgram.lean`
consume these instead of re-normalizing the reader; the `SP1Clean.Soundness` namespace preserves the
established names. -/

namespace SP1Clean.Soundness

open Circuit
open SP1Clean.Channels

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- J-type reader payload: both operand words are immediates. -/
@[expose] def jTypeProgramMessage (input : Var Readers.JTypeReader.Inputs (ZMod p)) :
    ProgramMsg (Expression (ZMod p)) :=
  ⟨input.pc[0], input.pc[1], input.pc[2], input.opcode, input.cols.op_a,
    input.cols.op_b_imm, input.cols.op_c_imm, input.cols.op_a_0, 1, 1⟩

theorem jTypeReader_programInteractions (input : Var Readers.JTypeReader.Inputs (ZMod p))
    (offset : ℕ) :
    ((Readers.JTypeReader.circuit (p := p).main input).operations offset).interactionsWith
        programChannel.toRaw =
      [(programChannel.pulledIf input.is_trusted (jTypeProgramMessage input)).toRaw] := by
  simp only [Readers.JTypeReader.circuit, Readers.JTypeReader.main,
    Readers.RegisterAccessCols.circuit, Readers.RegisterAccessCols.main,
    Readers.RegisterAccessTimestamp.circuit, Readers.RegisterAccessTimestamp.main,
    circuit_norm, FormalAssertion.toSubcircuit_interactions]
  simp only [circuit_norm, Gadgets.Equality.main, List.filter_cons, List.filter_nil,
    Channels.byteChannel_eq_programChannel_false,
    Channels.memoryChannel_eq_programChannel_false,
    decide_false, Bool.false_eq_true, List.nil_append, jTypeProgramMessage]

theorem jTypeReader_programInteractions_subcircuit
    (input : Var Readers.JTypeReader.Inputs (ZMod p)) (offset : ℕ)
    (ops : Operations (ZMod p)) :
    Operations.interactionsWith programChannel.toRaw
        (.subcircuit ((Readers.JTypeReader.circuit (p := p)).toSubcircuit offset input) :: ops) =
      (programChannel.pulledIf input.is_trusted (jTypeProgramMessage input)).toRaw ::
        Operations.interactionsWith programChannel.toRaw ops :=
  InteractionRecovery.interactionsWith_generalSubcircuit_of_main_exact
    Readers.JTypeReader.circuit programChannel.toRaw input offset ops _
    (jTypeReader_programInteractions input offset)

/-- J-type reader raw Memory list: the lone op_a (rd) read-prior pull (both operand slots carry
immediates; the op_a write push is factored into `Readers/RegisterWrite`). -/
@[expose] def jTypeMemoryInteractions (input : Var Readers.JTypeReader.Inputs (ZMod p)) :
    List (AbstractInteraction (ZMod p)) :=
  [(memoryChannel.pulledIf input.is_real
      ⟨input.clk_high, input.cols.op_a_memory.access_timestamp.prev_low, input.cols.op_a, 0, 0,
       input.cols.op_a_memory.prev_value⟩).toRaw]

theorem jTypeReader_memoryInteractions (input : Var Readers.JTypeReader.Inputs (ZMod p))
    (offset : ℕ) :
    ((Readers.JTypeReader.circuit (p := p).main input).operations offset).interactionsWith
        memoryChannel.toRaw =
      jTypeMemoryInteractions input := by
  simp only [Readers.JTypeReader.circuit, Readers.JTypeReader.main,
    Readers.RegisterAccessCols.circuit, Readers.RegisterAccessCols.main,
    Readers.RegisterAccessTimestamp.circuit, Readers.RegisterAccessTimestamp.main,
    circuit_norm, FormalAssertion.toSubcircuit_interactions]
  simp only [circuit_norm, Gadgets.Equality.main, List.filter_cons, List.filter_nil,
    Channels.byteChannel_eq_memoryChannel_false,
    Channels.programChannel_eq_memoryChannel_false,
    decide_false, Bool.false_eq_true, List.nil_append, jTypeMemoryInteractions]

theorem jTypeReader_memoryInteractions_subcircuit
    (input : Var Readers.JTypeReader.Inputs (ZMod p)) (offset : ℕ)
    (ops : Operations (ZMod p)) :
    Operations.interactionsWith memoryChannel.toRaw
        (.subcircuit ((Readers.JTypeReader.circuit (p := p)).toSubcircuit offset input) :: ops) =
      jTypeMemoryInteractions input ++ Operations.interactionsWith memoryChannel.toRaw ops :=
  InteractionRecovery.interactionsWith_generalSubcircuit_of_main_exact_list
    Readers.JTypeReader.circuit memoryChannel.toRaw input offset ops _
    (jTypeReader_memoryInteractions input offset)

end SP1Clean.Soundness
