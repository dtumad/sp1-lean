module

import ToClean.Gadgets.Equality
public import SP1Clean.Native.Witgen.StateDemand
public import Clean.Air.FlatComponent
import ToClean.Circuit.SubcircuitProjection
public import SP1Clean.Native.Chips.LoadDoubleChip.Defs
public import Clean.Air.Circuit

/-! # `SP1Clean.LoadDoubleChip` — contract: `Assumptions` / soundness / completeness / `circuit`

Split from the monolithic chip file: `main` + the `ElaboratedCircuit` instance live in the
sibling `Defs` module, the Sail bridge (where present) in `Bridge`. This module holds the
prover/verifier `Assumptions`, any local `Spec`/helper lemmas, the soundness/completeness
proofs, and the bundled `circuit`. -/

public section

open Clean

namespace SP1Clean.LoadDoubleChip

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The register/immediate operands and RAM word are genuine 64-bit values. Address validity,
non-reservation, and eight-byte alignment follow from `AddressOperation` with three literal zero
offset bits. -/
@[expose] def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_imm ∧
    Word.isU64 input.memory_access.prev_value

-- Both proofs read `h_assumptions` / `h_holds` through `.1`/`.2` projections instead of a wide
-- `obtain`: an `And.casesOn` motive re-abstracts the (very large) goal once per component, which is
-- Clean's `doc/performance-problems.md` pattern 7. Neither proof carries an elaboration budget any
-- more (they were stamped at 1500000).
theorem soundness : GeneralFormalCircuit.Soundness (ZMod p) main Assumptions Spec := by
  circuit_proof_start
  simp only [Inputs.op_b_val, Inputs.op_c_imm] at h_assumptions ⊢
  have ha := h_assumptions.1
  have hb := h_assumptions.2.1
  have h_pv_isu64 := h_assumptions.2.2
  have h_cpu := h_holds.1
  have hh1 := h_holds.2
  have h_addr := hh1.1
  have hh2 := hh1.2
  have h_mem := hh2.1
  have hh3 := hh2.2
  have h_itype := hh3.1
  have hh4 := hh3.2.2
  have h_op_a_0 := hh4.1
  have h_gate := hh4.2
  -- the proven `is_real`-binary gate discharges the readers'/`MemoryAccess`'s `Assumptions`; the
  -- `AddressOperation` gadget takes the operand `isU64`s + the address-fits bound.
  have h_bin := bool_of_mul_pred h_gate
  -- G1: the CPUState sub-`Spec`'s two clock byte bounds discharge the *push* side of the memory
  -- channel's new `MemoryMsg.ClkBound` guarantee. Three distinct offsets here: `MemoryAccess`'s RAM
  -- effect slot `clk_low + 1`, `ITypeReader`'s op_b read-back `clk_low + 3`, and `RegisterWrite`'s
  -- op_a write `clk_low + 4`. The offset is left to unification, so this line never names the
  -- destructured state columns.
  have h_clk := Readers.ClkDiscipline.of_cpuState_spec (h_cpu h_bin)
  -- bridge the loaded-word `wv*` (the `ITypeReader` write value) from `eval` to value form: it is the
  -- nested `memory_access.prev_value` (which `ITypeReader.Spec`'s zeroing gates reference).
  have h_it := h_itype ⟨h_bin, h_bin, h_clk⟩
  have h_addr_as : AddressOperation.SoundnessAssumptions
      (⟨input_adapter_op_b_memory_prev_value, input_adapter_op_c_imm, 0, 0, 0,
        input_is_real⟩ : AddressOperation.Inputs (ZMod p)) :=
    ⟨ha, hb, h_bin⟩
  simp only [AddressOperation.circuit] at h_addr
  have h_addr_spec := h_addr h_addr_as
  simp only [circuit_norm] at h_addr_spec
  -- the per-subcircuit channel-requirement tail (`channels = [] ∨ <sub>.Assumptions`): `MemoryAccess`'s
  -- read push + `RegisterWrite`'s op_a write push both owe `isU64 prev_value` (the loaded word = the full
  -- read value; a chip assumption).
  -- G1: each push-owning sub-circuit's `Assumptions` gained a `MemoryMsg.ClkBound` conjunct at its own
  -- offset — `MemoryAccess` at the RAM `+1` slot, `ITypeReader` at op_b's `+3`, `RegisterWrite` at
  -- op_a's `+4`.
  exact ⟨⟨h_addr_spec,
      h_mem ⟨h_bin, fun _ => h_pv_isu64, h_clk⟩,
      h_it, h_op_a_0, h_bin⟩,
    Or.inr h_addr_as,
    Or.inr ⟨h_bin, fun _ => h_pv_isu64, h_clk⟩,
    Or.inr ⟨h_bin, h_bin, h_clk⟩,
    Or.inr ⟨h_bin, fun _ => h_pv_isu64, h_clk.at_four⟩⟩

/-- Prover-side row well-formedness: operand `isU64`s + address-fits bound plus the `is_real` binary selector. -/
@[expose] def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p)) (_ : ProverHint (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_imm ∧
    (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 64 < 2 ^ 48 ∧
    (input.is_real = 1 →
      2 ^ 16 ≤ (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48) ∧
    (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48 % 8 = 0 ∧
    Word.isU64 input.memory_access.prev_value ∧
    (input.is_real = 0 ∨ input.is_real = 1) ∧
    input.adapter.op_a_0 = 0 ∧
    Readers.CPUState.Spec
      ⟨input.state, #v[input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]], 8, input.is_real⟩ ∧
    Readers.MemoryAccess.Spec
      ⟨input.memory_access, input.state.clk_high, clkLow input.state, 0, 0, 0,
        input.memory_access.prev_value, input.is_real⟩ ∧
    Readers.ITypeReader.Spec
      ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high, clkLow input.state,
        input.state.pc, 35,
        input.memory_access.prev_value[0], input.memory_access.prev_value[1],
        input.memory_access.prev_value[2], input.memory_access.prev_value[3]⟩

theorem completeness :
    GeneralFormalCircuit.Completeness (ZMod p) main ProverAssumptions (fun _ _ _ => True) := by
  circuit_proof_start
  simp only [Inputs.op_b_val, Inputs.op_c_imm] at h_assumptions ⊢
  have ha := h_assumptions.1
  have hp1 := h_assumptions.2
  have hb := hp1.1
  have hp2 := hp1.2
  have hfit := hp2.1
  have hp3 := hp2.2
  have h_ge := hp3.1
  have hp4 := hp3.2
  have h_align := hp4.1
  have hp5 := hp4.2
  have h_pv_isu64 := hp5.1
  have hp6 := hp5.2
  have hbin := hp6.1
  have hp7 := hp6.2
  have h_op_a_0 := hp7.1
  have hp8 := hp7.2
  have h_cpu := hp8.1
  have hp9 := hp8.2
  have h_mem := hp9.1
  have h_it := hp9.2
  -- G1: the *push* side clock bounds, from the prover-supplied CPUState clock byte bounds.
  have h_clk := Readers.ClkDiscipline.of_cpuState_spec h_cpu
  have h_addr_as : AddressOperation.Assumptions
      (⟨input_adapter_op_b_memory_prev_value, input_adapter_op_c_imm, 0, 0, 0,
        input_is_real⟩ : AddressOperation.Inputs (ZMod p)) :=
    ⟨ha, hb, hbin, hfit, Or.inl rfl, Or.inl rfl, Or.inl rfl, h_ge,
      by simp only [ZMod.val_zero]; omega⟩
  refine ⟨⟨hbin, ?_⟩, h_addr_as,
    ⟨⟨hbin, fun _ => h_pv_isu64, h_clk⟩, h_mem⟩,
    ⟨⟨hbin, hbin, h_clk⟩, ?_⟩,
    ⟨⟨hbin, fun _ => h_pv_isu64, h_clk.at_four⟩, trivial⟩,
    h_op_a_0, ?_⟩
  · exact h_cpu
  · exact h_it
  · rcases hbin with h | h <;> rw [h] <;> simp

/-- LoadDouble's exact Memory-channel interaction list — the first RAM-access family shape: the
composed `MemoryAccess` RAM pull/push pair at the computed 48-bit address (`var ⟨offset..offset+2⟩`
are the `AddressOperation` sub-circuit's witnessed address limbs), then the I-type register entries
(op_a read-prior pull, op_b pull + read-back push) and `RegisterWrite`'s op_a write push.  LD writes
the full read value `memory_access.prev_value` (no extension).  Keeping this list beside `circuit`
makes Clean's exposure interface the single structural source consumed by semantic grounding. -/
@[expose] def exposedMemoryInteractions (input : Var Inputs (ZMod p)) (offset : ℕ) :
    List (ChannelInteraction (memoryChannel (p := p))) :=
  [ memoryChannel.pulledIf input.is_real
      ⟨input.memory_access.access_timestamp.prev_high,
       input.memory_access.access_timestamp.prev_low,
       var { index := offset } - (4 : Expression (ZMod p)) * 0 -
         (2 : Expression (ZMod p)) * 0 - 0,
       var { index := offset + 1 }, var { index := offset + 2 },
       input.memory_access.prev_value⟩,
    memoryChannel.pushedIf input.is_real
      ⟨input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 1,
       var { index := offset } - (4 : Expression (ZMod p)) * 0 -
         (2 : Expression (ZMod p)) * 0 - 0,
       var { index := offset + 1 }, var { index := offset + 2 },
       input.memory_access.prev_value⟩,
    memoryChannel.pulledIf input.is_real
      ⟨input.state.clk_high, input.adapter.op_a_memory.access_timestamp.prev_low,
       input.adapter.op_a, 0, 0, input.adapter.op_a_memory.prev_value⟩,
    memoryChannel.pulledIf input.is_real
      ⟨input.state.clk_high, input.adapter.op_b_memory.access_timestamp.prev_low,
       input.adapter.op_b, 0, 0, input.adapter.op_b_memory.prev_value⟩,
    memoryChannel.pushedIf input.is_real
      ⟨input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 3,
       input.adapter.op_b, 0, 0, input.adapter.op_b_memory.prev_value⟩,
    memoryChannel.pushedIf input.is_real
      ⟨input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 4,
       input.adapter.op_a, 0, 0, input.memory_access.prev_value⟩ ]

omit [Fact (2 ^ 17 < p)] in
/-- The exact RAM-access pull occupies its declared slot in LoadDouble's exposed Memory list. -/
theorem ramPull_mem_exposedMemoryInteractions (input : Var Inputs (ZMod p)) (offset : ℕ) :
    memoryChannel.pulledIf input.is_real
      ⟨input.memory_access.access_timestamp.prev_high,
       input.memory_access.access_timestamp.prev_low,
       var { index := offset } - (4 : Expression (ZMod p)) * 0 -
         (2 : Expression (ZMod p)) * 0 - 0,
       var { index := offset + 1 }, var { index := offset + 2 },
       input.memory_access.prev_value⟩ ∈
      exposedMemoryInteractions input offset := by
  simp [exposedMemoryInteractions]

omit [Fact (2 ^ 17 < p)] in
/-- The exact source-B pull occupies its declared slot in LoadDouble's exposed Memory list. -/
theorem opBPull_mem_exposedMemoryInteractions (input : Var Inputs (ZMod p)) (offset : ℕ) :
    memoryChannel.pulledIf input.is_real
      ⟨input.state.clk_high, input.adapter.op_b_memory.access_timestamp.prev_low,
       input.adapter.op_b, 0, 0, input.adapter.op_b_memory.prev_value⟩ ∈
      exposedMemoryInteractions input offset := by
  simp [exposedMemoryInteractions]

/-- The `LoadDouble` chip row as a `GeneralFormalCircuit`; output is the extracted `Columns`. -/
@[expose] def circuit : GeneralFormalCircuit (ZMod p) Inputs Columns :=
  { name := "sp1.native.load_double", main, elaborated,
    computableWitnesses := by
      intro n input env env'
      constructor
      · simp only [main, circuit_norm, Nat.add_zero,
          Gadgets.Equality.toSubcircuit_computableWitnesses]
        repeat' apply And.intro
        all_goals intro h
        all_goals first
          | exact Subcircuit.computableWitnesses_of_localLength_zero _ _ _ _ rfl
          | apply GeneralFormalCircuit.toSubcircuit_computableWitnesses _ rfl
            intro _
            simp only [circuit_norm, Inputs.op_b_val, Inputs.op_c_imm, h]
      · intro h h_agrees
        simp only [CircuitType.eval_var_prover_to_verifier, ProvableStruct.Clean.eval_eq_eval] at h
        simp only [main, circuit_norm, h]
        rw [← ProvableStruct.Clean.eval_eq_eval, ← ProvableStruct.Clean.eval_eq_eval]
        apply FormalCircuitBase.eval_output_congr
        · simpa only [main, circuit_norm, Nat.add_zero] using h_agrees
        · simp only [circuit_norm, Inputs.op_b_val, Inputs.op_c_imm, h],
    Assumptions := Assumptions, Spec := Spec,
    ProverAssumptions := ProverAssumptions, ProverSpec := fun _ _ _ => True,
    channelsWithRequirements :=
      [stateChannel.toRaw, memoryChannel.toRaw],
    soundness := soundness, completeness := completeness,
    exposedChannels := fun input offset =>
      expose stateChannel
        [ stateChannel.pulledIf input.is_real
            ⟨input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536,
             input.state.pc[0], input.state.pc[1], input.state.pc[2]⟩,
          stateChannel.pushedIf input.is_real
            ⟨input.state.clk_high, input.state.clk_0_16 + input.state.clk_16_24 * 65536 + 8,
             input.state.pc[0] + 4, input.state.pc[1], input.state.pc[2]⟩ ] ++
      expose memoryChannel (exposedMemoryInteractions input offset) ++
      -- The Program-bus instruction fetch (descended from the composed `ITypeReader`, gate
      -- `is_trusted = is_real`, opcode `LD = 35`), consumed by `Soundness/TypedProgram.lean`.
      expose programChannel
        [ programChannel.pulledIf input.is_real
            ⟨input.state.pc[0], input.state.pc[1], input.state.pc[2], 35,
             input.adapter.op_a, #v[input.adapter.op_b, 0, 0, 0], input.adapter.op_c_imm,
             input.adapter.op_a_0, 0, 1⟩ ],
    exposedChannels_eq := by
      preserve_tactic_target
      intro input offset
      have h_byte := Channels.byteChannel_toRaw_ne_stateChannel (p := p)
      have h_program := Channels.programChannel_toRaw_ne_stateChannel (p := p)
      have h_memory := Channels.memoryChannel_toRaw_ne_stateChannel (p := p)
      simp only [Operations.exposedChannelsLawful_append, Operations.exposedChannelsLawful_expose, and_assoc]
      refine ⟨?_, ?_, ?_⟩
      all_goals
        simp only [main, Readers.CPUState.circuit, Readers.CPUState.main,
          AddressOperation.circuit, AddressOperation.main,
          AddrAddOperation.circuit, AddrAddOperation.main,
          Readers.MemoryAccess.circuit, Readers.MemoryAccess.main,
          Readers.ITypeReader.circuit, Readers.ITypeReader.main,
          Readers.RegisterWrite.circuit, Readers.RegisterWrite.main,
          Readers.RegisterAccessCols.circuit, Readers.RegisterAccessCols.main,
          Readers.RegisterAccessTimestamp.circuit, Readers.RegisterAccessTimestamp.main,
          circuit_norm, FormalAssertion.toSubcircuit_interactions,
          GeneralFormalCircuit.toSubcircuit_interactions]
      · simp only [circuit_norm, Gadgets.Equality.main, List.filter_cons, List.filter_nil,
          h_byte, h_program, h_memory, decide_false, decide_true, Bool.false_eq_true,
          List.nil_append]
      · simp [circuit_norm, Gadgets.Equality.main, exposedMemoryInteractions]
      · simp only [circuit_norm, Gadgets.Equality.main, List.filter_cons, List.filter_nil,
          Channels.byteChannel_eq_programChannel_false,
          Channels.stateChannel_eq_programChannel_false,
          Channels.memoryChannel_eq_programChannel_false,
          decide_false, decide_true, Bool.false_eq_true, List.nil_append] }

/-- Folded circuit projections used by the whole-chip row codec. -/
@[circuit_norm] theorem circuit_main_eq : (circuit (p := p)).main = main := rfl

@[circuit_norm] theorem circuit_localLength_eq (input : Var Inputs (ZMod p)) :
    (circuit (p := p)).localLength input = 4 := rfl

@[circuit_norm] theorem circuit_size_eq :
    (circuit (p := p)).size = size Inputs + 4 := by
  rw [GeneralFormalCircuit.size_eq, circuit_localLength_eq]

/-- The completed LoadDouble circuit exposes exactly the Memory interaction list above. -/
theorem interactionsWith_memory_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).interactionsWith memoryChannel.toRaw =
      (exposedMemoryInteractions input offset).map ChannelInteraction.toRaw := by
  exact circuit.interactionsWith_eq_of_mem_exposedChannels input offset
    ⟨memoryChannel.toRaw, (exposedMemoryInteractions input offset).map ChannelInteraction.toRaw⟩
    (by simp [circuit, expose])

/-- The row contains no Clean lookup operations; cross-table checks use channels. -/
theorem lookups_empty :
    ((LoadDoubleChip.circuit (p := p)).instantiate.operations 0).lookups = [] := by
  simp only [circuit_norm, witnessAny, GeneralFormalCircuit.toSubcircuit,
    GeneralFormalCircuit.toWithHint, GeneralFormalCircuit.WithHint.toSubcircuit,
    Operations.toNested_toFlat]
  simp [LoadDoubleChip.main, Readers.CPUState.circuit,
    Readers.CPUState.main, AddressOperation.circuit, AddressOperation.main,
    AddrAddOperation.circuit, AddrAddOperation.main,
    Readers.MemoryAccess.circuit, Readers.MemoryAccess.main,
    Readers.ITypeReader.circuit, Readers.ITypeReader.main,
    Readers.RegisterWrite.circuit, Readers.RegisterWrite.main,
    Readers.RegisterAccessCols.circuit, Readers.RegisterAccessCols.main,
    Readers.RegisterAccessTimestamp.circuit,
    Readers.RegisterAccessTimestamp.main, Gadgets.Equality.main, circuit_norm]

/-- Upstream Clean creates one row per active State request using the shared hint layout. -/
@[expose] def generation : Air.Flat.WitnessGeneration.Generation (ZMod p) Inputs :=
  Native.Witgen.stateDemand (circuit (p := p)).name (fun input : Inputs (Clean.FExpr (ZMod p)) => input.state)
    (fun input => input.is_real)

/-- The LoadDouble chip as a flat-AIR component: one circuit, checked independently on each row.

A plain `def`, deliberately not an `abbrev` (see `AddChip.component` for the measurement). -/
@[expose] def component : Air.Flat.Component (ZMod p) where
  circuit := circuit
  Assumptions := circuit.Assumptions
  generation := generation

end SP1Clean.LoadDoubleChip
