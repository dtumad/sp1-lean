/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Soundness.BumpDecode
import SP1Clean.Proofs.Chips.SyscallInstrsChip.Ledger
public import SP1Clean.Soundness.SyscallRowSemantics

/-! # Typed decoders for Halt and SyscallInstrs

These tables can both hand an exit code to the verifier. Keep the Halt row's
gated pair and the syscall row's conditional push separate. The decoding
lemmas give the exact per-row interactions before balance is used.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness

open SP1Clean
open SP1Clean.Channels (stateChannel memoryChannel byteChannel programChannel exitChannel
  syscallChannel publicValuesChannel StateMsg MemoryMsg ProgramMsg ExitMsg)
open Air.Flat
open Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-- A Halt table row decoded into the chip's semantic `Inputs`. -/
@[expose] noncomputable def haltRow (data : ProverData (ZMod p)) (row : Array (ZMod p)) :
    HaltChip.Inputs (ZMod p) :=
  valueFromOffset HaltChip.Inputs 0 (Environment.fromArray row data)

omit [Fact p.Prime] [Fact (2 ^ 24 < p)] in
/-- The decoded Halt row, in the evaluated-`varFromOffset` form the per-row interaction
evaluations produce. -/
theorem haltRow_eq [Fact p.Prime] (data : ProverData (ZMod p)) (row : Array (ZMod p)) :
    haltRow data row =
      Eval.eval (Environment.fromArray row data)
        (varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs (ZMod p)) :=
  (eval_varFromOffset_valueFromOffset _ _ _).symm

/-- A `SyscallInstrs` table row decoded into the chip's semantic `Inputs`. -/
@[expose] noncomputable def syscallInstrsRow (data : ProverData (ZMod p)) (row : Array (ZMod p)) :
    SyscallInstrsChip.Inputs (ZMod p) :=
  valueFromOffset SyscallInstrsChip.Inputs 0 (Environment.fromArray row data)

omit [Fact p.Prime] [Fact (2 ^ 24 < p)] in
/-- The decoded syscall row, in the evaluated-`varFromOffset` form the per-row interaction
evaluations produce. -/
theorem syscallInstrsRow_eq [Fact p.Prime] (data : ProverData (ZMod p)) (row : Array (ZMod p)) :
    syscallInstrsRow data row =
      Eval.eval (Environment.fromArray row data)
        (varFromOffset SyscallInstrsChip.Inputs 0 : Var SyscallInstrsChip.Inputs (ZMod p)) :=
  (eval_varFromOffset_valueFromOffset _ _ _).symm

/-- One syscall register read's pulled prior record. -/
@[expose] def SyscallInstrsChip.memPulledMessage (r : SyscallInstrsChip.Inputs (ZMod p))
    (block : Circuits.Types.RegisterAccessCols (ZMod p)) (idx : ZMod p) : MemoryMsg (ZMod p) :=
  ⟨r.state.clk_high, block.access_timestamp.prev_low, idx, 0, 0, block.prev_value⟩

/-- One syscall register access's read-back record at this row's access clock, carrying `value` —
the prior word for a pure read, the *written* word for `t0`. That `value` parameter is the whole
difference from the halt table's version, which only ever reads. -/
@[expose] def SyscallInstrsChip.memPushedMessage (r : SyscallInstrsChip.Inputs (ZMod p))
    (idx off : ZMod p) (value : Word (ZMod p)) : MemoryMsg (ZMod p) :=
  ⟨r.state.clk_high, r.state.clk_0_16 + r.state.clk_16_24 * 65536 + off, idx, 0, 0, value⟩

/-- The Exit message a real halt-arm syscall row pushes — the reduced `op_b` word. -/
@[expose] def SyscallInstrsChip.exitMessage (r : SyscallInstrsChip.Inputs (ZMod p)) : ExitMsg (ZMod p) :=
  ⟨r.op_b_memory.prev_value[0] +
    (r.op_b_memory.prev_value[1] +
      (r.op_b_memory.prev_value[2] + r.op_b_memory.prev_value[3] * 65536) * 65536) * 65536⟩

/-- The State message a halt row pulls — the pre-syscall `(clk, pc)`. -/
@[expose] def HaltChip.statePulledMessage (r : HaltChip.Inputs (ZMod p)) : StateMsg (ZMod p) :=
  ⟨r.state.clk_high, r.state.clk_0_16 + r.state.clk_16_24 * 65536,
    r.state.pc[0], r.state.pc[1], r.state.pc[2]⟩

/-- The State message a halt row pushes — the halted `(clk + 264, haltPc = (1, 0, 0))`. -/
@[expose] def HaltChip.statePushedMessage (r : HaltChip.Inputs (ZMod p)) : StateMsg (ZMod p) :=
  ⟨r.state.clk_high, r.state.clk_0_16 + r.state.clk_16_24 * 65536 + 264, 1, 0, 0⟩

/-- The Program message a halt row pulls — the committed `ECALL x5, x10, x11` at its pc. -/
@[expose] def HaltChip.programMessage (r : HaltChip.Inputs (ZMod p)) : ProgramMsg (ZMod p) :=
  ⟨r.state.pc[0], r.state.pc[1], r.state.pc[2], 50, 5, #v[10, 0, 0, 0], #v[11, 0, 0, 0], 0, 0, 0⟩

/-- One halt register read's pulled prior record. -/
@[expose] def HaltChip.memPulledMessage (r : HaltChip.Inputs (ZMod p))
    (block : Circuits.Types.RegisterAccessCols (ZMod p)) (idx : ZMod p) : MemoryMsg (ZMod p) :=
  ⟨r.state.clk_high, block.access_timestamp.prev_low, idx, 0, 0, block.prev_value⟩

/-- One halt register read's read-back record at this row's access clock. -/
@[expose] def HaltChip.memPushedMessage (r : HaltChip.Inputs (ZMod p))
    (block : Circuits.Types.RegisterAccessCols (ZMod p)) (idx off : ZMod p) : MemoryMsg (ZMod p) :=
  ⟨r.state.clk_high, r.state.clk_0_16 + r.state.clk_16_24 * 65536 + off, idx, 0, 0,
    block.prev_value⟩

/-- The Exit message a real halt row pushes — the reduced `x10` word. -/
@[expose] def HaltChip.exitMessage (r : HaltChip.Inputs (ZMod p)) : ExitMsg (ZMod p) :=
  ⟨r.x10_memory.prev_value[0] +
    (r.x10_memory.prev_value[1] +
      (r.x10_memory.prev_value[2] + r.x10_memory.prev_value[3] * 65536) * 65536) * 65536⟩

omit [Fact (2 ^ 24 < p)] in
/-- Component-wise evaluation of the halt input row (the `AddChip.eval_inputs` pattern: consumers
rewrite this instead of unfolding the derived evaluator through the nested reader blocks). -/
theorem HaltChip.eval_inputs (env : Environment (ZMod p))
    (input : HaltChip.Inputs (Expression (ZMod p))) :
    Eval.eval env input =
      ({ state := Eval.eval env input.state, x5_memory := Eval.eval env input.x5_memory,
         x10_memory := Eval.eval env input.x10_memory,
         x11_memory := Eval.eval env input.x11_memory,
         is_real := Eval.eval env input.is_real } : HaltChip.Inputs (ZMod p)) := by
  rw [ProvableStruct.Clean.eval_eq_eval]
  rfl

/-- The Halt table's typed State view: per physical row, the decoded pre-syscall pull and halted
push. -/
theorem haltTable_typedState_of_component (table : Table (ZMod p)) (data : ProverData (ZMod p))
    (component : table.component = HaltChip.component) :
    typedTableInteractionsWith table stateChannel =
      table.table.flatMap fun row =>
        [TypedInteraction.pulledIfValue stateChannel
           (haltRow data row).is_real
           (HaltChip.statePulledMessage (haltRow data row)),
         TypedInteraction.pushedIfValue stateChannel
           (haltRow data row).is_real
           (HaltChip.statePushedMessage (haltRow data row))] := by
  rw [typedTableInteractionsWith_eq_flatMap _ data]
  apply List.flatMap_congr
  intro row rowMem
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [typedInteractionValuesWith_raw, Operations.interactionValuesWith_eq_map,
    component, Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval (Environment.fromArray row data))
      (((HaltChip.main
        (varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs (ZMod p))).operations
          (size HaltChip.Inputs)).interactionsWith stateChannel.toRaw) = _
  rw [HaltChip.interactionsWith_state_eq]
  simp only [List.map_cons, List.map_nil, TypedInteraction.pulledIfValue_raw,
    TypedInteraction.pushedIfValue_raw]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
  · rw [Channel.eval_pulledIf]
    simp only [HaltChip.statePulledMessage, circuit_norm, haltRow_eq]
  · rw [Channel.eval_pushedIf]
    simp only [HaltChip.statePushedMessage, circuit_norm, haltRow_eq]

/-- The legacy assembly specializes the component-local State projection. -/
theorem haltTable_typedState (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    typedTableInteractionsWith (haltTable witness) stateChannel =
      (haltTable witness).table.flatMap fun row =>
        [TypedInteraction.pulledIfValue stateChannel
           (haltRow witness.data row).is_real
           (HaltChip.statePulledMessage (haltRow witness.data row)),
         TypedInteraction.pushedIfValue stateChannel
           (haltRow witness.data row).is_real
           (HaltChip.statePushedMessage (haltRow witness.data row))] :=
  haltTable_typedState_of_component (haltTable witness) witness.data (haltTable_component witness)

/-- The `SyscallInstrs` table's typed State view: per physical row, the pre-syscall pull and the
`(clk + 264, next_pc)` push. This is the table's entry into the State trail — the reason registering
it is not merely "two more buses go silent". -/
theorem syscallInstrsTable_typedState_of_component (table : Table (ZMod p)) (data : ProverData (ZMod p))
    (component : table.component = SyscallInstrsChip.component) :
    typedTableInteractionsWith table stateChannel =
      table.table.flatMap fun row =>
        [TypedInteraction.pulledIfValue stateChannel
           (syscallInstrsRow data row).is_real
           (SyscallInstrsChip.statePulledMessage
             (syscallInstrsRow data row)),
         TypedInteraction.pushedIfValue stateChannel
           (syscallInstrsRow data row).is_real
           (SyscallInstrsChip.statePushedMessage
             (syscallInstrsRow data row))] := by
  rw [typedTableInteractionsWith_eq_flatMap _ data]
  apply List.flatMap_congr
  intro row rowMem
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [typedInteractionValuesWith_raw, Operations.interactionValuesWith_eq_map,
    component, Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval (Environment.fromArray row data))
      (((SyscallInstrsChip.main
        (varFromOffset SyscallInstrsChip.Inputs 0 : Var SyscallInstrsChip.Inputs (ZMod p))
          ).operations (size SyscallInstrsChip.Inputs)).interactionsWith stateChannel.toRaw) = _
  rw [SyscallInstrsChip.Ledger.syscallInstrsInteractionsWith_state]
  simp only [List.map_cons, List.map_nil, TypedInteraction.pulledIfValue_raw,
    TypedInteraction.pushedIfValue_raw]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
  · rw [Channel.eval_pulledIf]
    simp only [SyscallInstrsChip.statePulledMessage, Readers.CPUState.currentMsg, circuit_norm,
      syscallInstrsRow_eq]
  · rw [Channel.eval_pushedIf]
    simp only [SyscallInstrsChip.statePushedMessage, Readers.CPUState.nextMsg, circuit_norm,
      syscallInstrsRow_eq]

/-- The legacy assembly specializes the component-local State projection. -/
theorem syscallInstrsTable_typedState (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    typedTableInteractionsWith (syscallInstrsTable witness) stateChannel =
      (syscallInstrsTable witness).table.flatMap fun row =>
        [TypedInteraction.pulledIfValue stateChannel
           (syscallInstrsRow witness.data row).is_real
           (SyscallInstrsChip.statePulledMessage
             (syscallInstrsRow witness.data row)),
         TypedInteraction.pushedIfValue stateChannel
           (syscallInstrsRow witness.data row).is_real
           (SyscallInstrsChip.statePushedMessage
             (syscallInstrsRow witness.data row))] :=
  syscallInstrsTable_typedState_of_component (syscallInstrsTable witness) witness.data (syscallInstrsTable_component witness)

/-- One physical HALT row's Program view is its single gated ECALL pull, in any assembly. -/
theorem haltRow_typedProgram_of_component (table : Table (ZMod p)) (data : ProverData (ZMod p))
    (component : table.component = HaltChip.component) (row : Array (ZMod p)) :
    typedInteractionValuesWith table.component.operations programChannel (Environment.fromArray row data) =
      [TypedInteraction.pulledIfValue programChannel (haltRow data row).is_real
        (HaltChip.programMessage (haltRow data row))] := by
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [typedInteractionValuesWith_raw, Operations.interactionValuesWith_eq_map,
    component, Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval (Environment.fromArray row data))
      (((HaltChip.main
        (varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs (ZMod p))).operations
          (size HaltChip.Inputs)).interactionsWith programChannel.toRaw) = _
  rw [HaltChip.interactionsWith_program_eq]
  simp only [List.map_cons, List.map_nil, TypedInteraction.pulledIfValue_raw]
  refine List.cons_eq_cons.mpr ⟨?_, rfl⟩
  rw [Channel.eval_pulledIf]
  simp only [HaltChip.programMessage, HaltChip.programMsg, circuit_norm, haltRow_eq]

/-- The Halt table's typed Program view: per physical row, the gated committed-ECALL fetch pull. -/
theorem haltTable_typedProgram (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    typedTableInteractionsWith (haltTable witness) programChannel =
      (haltTable witness).table.flatMap fun row =>
        [TypedInteraction.pulledIfValue programChannel
           (haltRow witness.data row).is_real
           (HaltChip.programMessage (haltRow witness.data row))] := by
  rw [typedTableInteractionsWith_eq_flatMap _ witness.data]
  exact List.flatMap_congr (fun row _ => haltRow_typedProgram_of_component _ witness.data (haltTable_component witness) row)

/-- One syscall row's typed Program view: the single `is_real`-gated `ECALL` fetch. Split out of
`syscallInstrsTable_typedProgram` so the row's `ProgramMsg.RowSpec` can be read off at one
environment. -/
theorem syscallInstrsRow_typedProgram_of_component (table : Table (ZMod p)) (data : ProverData (ZMod p))
    (component : table.component = SyscallInstrsChip.component)
    (row : Array (ZMod p)) :
    typedInteractionValuesWith table.component.operations programChannel
        (Environment.fromArray row data) =
      [TypedInteraction.pulledIfValue programChannel
         (syscallInstrsRow data row).is_real
         (SyscallInstrsChip.programMessage
           (syscallInstrsRow data row))] := by
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [typedInteractionValuesWith_raw, Operations.interactionValuesWith_eq_map,
    component, Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval (Environment.fromArray row data))
      (((SyscallInstrsChip.main
        (varFromOffset SyscallInstrsChip.Inputs 0 : Var SyscallInstrsChip.Inputs (ZMod p))
          ).operations (size SyscallInstrsChip.Inputs)).interactionsWith programChannel.toRaw) = _
  rw [SyscallInstrsChip.Ledger.syscallInstrsInteractionsWith_program]
  simp only [List.map_cons, List.map_nil, TypedInteraction.pulledIfValue_raw]
  refine List.cons_eq_cons.mpr ⟨?_, rfl⟩
  -- the anchor states this entry in raw-record form; it is defeq to the `pulledIf` spelling the
  -- evaluation lemma matches on.
  show AbstractInteraction.eval (Environment.fromArray row data)
      ((programChannel.pulledIf (varFromOffset SyscallInstrsChip.Inputs 0).is_real
        (SyscallInstrsChip.programMsg
          (varFromOffset SyscallInstrsChip.Inputs 0))).toRaw) = _
  rw [Channel.eval_pulledIf]
  simp only [SyscallInstrsChip.programMessage, SyscallInstrsChip.programMsg, circuit_norm,
    syscallInstrsRow_eq]

/-- Specialize the physical Program projection to the legacy assembly. -/
theorem syscallInstrsRow_typedProgram (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (row : Array (ZMod p)) :
    typedInteractionValuesWith (syscallInstrsTable witness).component.operations programChannel
        (Environment.fromArray row witness.data) =
      [TypedInteraction.pulledIfValue programChannel
         (syscallInstrsRow witness.data row).is_real
         (SyscallInstrsChip.programMessage
           (syscallInstrsRow witness.data row))] :=
  syscallInstrsRow_typedProgram_of_component _ witness.data (syscallInstrsTable_component witness) row

/-- The `SyscallInstrs` table's typed Program view: per physical row, the gated ECALL fetch pull. -/
theorem syscallInstrsTable_typedProgram (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    typedTableInteractionsWith (syscallInstrsTable witness) programChannel =
      (syscallInstrsTable witness).table.flatMap fun row =>
        [TypedInteraction.pulledIfValue programChannel
           (syscallInstrsRow witness.data row).is_real
           (SyscallInstrsChip.programMessage
             (syscallInstrsRow witness.data row))] := by
  rw [typedTableInteractionsWith_eq_flatMap _ witness.data]
  exact List.flatMap_congr fun row _ => syscallInstrsRow_typedProgram witness row

/-- The Halt table's typed Memory view: per physical row, the three decoded register
read-prior/read-back pairs (`x5` at `+4`, `x10` at `+3`, `x11` at `+2`). -/
theorem haltTable_typedMemory_of_component (table : Table (ZMod p)) (data : ProverData (ZMod p))
    (component : table.component = HaltChip.component) :
    typedTableInteractionsWith table memoryChannel =
      table.table.flatMap fun row =>
        [TypedInteraction.pulledIfValue memoryChannel
           (haltRow data row).is_real
           (HaltChip.memPulledMessage (haltRow data row)
             (haltRow data row).x5_memory 5),
         TypedInteraction.pushedIfValue memoryChannel
           (haltRow data row).is_real
           (HaltChip.memPushedMessage (haltRow data row)
             (haltRow data row).x5_memory 5 4),
         TypedInteraction.pulledIfValue memoryChannel
           (haltRow data row).is_real
           (HaltChip.memPulledMessage (haltRow data row)
             (haltRow data row).x10_memory 10),
         TypedInteraction.pushedIfValue memoryChannel
           (haltRow data row).is_real
           (HaltChip.memPushedMessage (haltRow data row)
             (haltRow data row).x10_memory 10 3),
         TypedInteraction.pulledIfValue memoryChannel
           (haltRow data row).is_real
           (HaltChip.memPulledMessage (haltRow data row)
             (haltRow data row).x11_memory 11),
         TypedInteraction.pushedIfValue memoryChannel
           (haltRow data row).is_real
           (HaltChip.memPushedMessage (haltRow data row)
             (haltRow data row).x11_memory 11 2)] := by
  rw [typedTableInteractionsWith_eq_flatMap _ data]
  apply List.flatMap_congr
  intro row rowMem
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [typedInteractionValuesWith_raw, Operations.interactionValuesWith_eq_map,
    component, Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval (Environment.fromArray row data))
      (((HaltChip.main
        (varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs (ZMod p))).operations
          (size HaltChip.Inputs)).interactionsWith memoryChannel.toRaw) = _
  rw [HaltChip.interactionsWith_memory_eq]
  simp only [HaltChip.exposedMemoryInteractions, List.map_cons, List.map_nil,
    TypedInteraction.pulledIfValue_raw, TypedInteraction.pushedIfValue_raw]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
    List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩⟩⟩⟩ <;>
    first
      | (rw [Channel.eval_pulledIf]
         simp only [HaltChip.memPulledMessage, HaltChip.memPullMsg, circuit_norm, haltRow_eq])
      | (rw [Channel.eval_pushedIf]
         simp only [HaltChip.memPushedMessage, HaltChip.memPushMsg, HaltChip.clkLow,
           circuit_norm, haltRow_eq])

/-- The legacy assembly specializes the component-local Memory projection. -/
theorem haltTable_typedMemory (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    typedTableInteractionsWith (haltTable witness) memoryChannel =
      (haltTable witness).table.flatMap fun row =>
        [TypedInteraction.pulledIfValue memoryChannel
           (haltRow witness.data row).is_real
           (HaltChip.memPulledMessage (haltRow witness.data row)
             (haltRow witness.data row).x5_memory 5),
         TypedInteraction.pushedIfValue memoryChannel
           (haltRow witness.data row).is_real
           (HaltChip.memPushedMessage (haltRow witness.data row)
             (haltRow witness.data row).x5_memory 5 4),
         TypedInteraction.pulledIfValue memoryChannel
           (haltRow witness.data row).is_real
           (HaltChip.memPulledMessage (haltRow witness.data row)
             (haltRow witness.data row).x10_memory 10),
         TypedInteraction.pushedIfValue memoryChannel
           (haltRow witness.data row).is_real
           (HaltChip.memPushedMessage (haltRow witness.data row)
             (haltRow witness.data row).x10_memory 10 3),
         TypedInteraction.pulledIfValue memoryChannel
           (haltRow witness.data row).is_real
           (HaltChip.memPulledMessage (haltRow witness.data row)
             (haltRow witness.data row).x11_memory 11),
         TypedInteraction.pushedIfValue memoryChannel
           (haltRow witness.data row).is_real
           (HaltChip.memPushedMessage (haltRow witness.data row)
             (haltRow witness.data row).x11_memory 11 2)] :=
  haltTable_typedMemory_of_component (haltTable witness) witness.data (haltTable_component witness)

/-- The anchor's Exit entry at the `pushedIf` spelling — same defeq restatement as the Memory
list's below, for the same reason. -/
private theorem syscallInstrsExitInteractions_gated
    (r : Var SyscallInstrsChip.Inputs (ZMod p)) (offset : ℕ) :
    ((SyscallInstrsChip.main r).operations offset).interactionsWith (exitChannel (p := p)).toRaw =
      [(exitChannel.pushedIf r.is_halt (SyscallInstrsChip.exitMsg r)).toRaw] :=
  SyscallInstrsChip.Ledger.syscallInstrsInteractionsWith_exit r offset

/-- The anchor's Memory list, restated at the `pulledIf`/`pushedIf` spelling. The two forms are
definitionally equal — `pulledIf g m` *is* `{ mult := -g, msg := m, assumeGuarantees := true }` — so
this is the same proof term; but the evaluation lemmas match syntactically, and asking `show` to
bridge the gap with metavariables exhausts the recursion budget. -/
private theorem syscallInstrsMemoryInteractions_gated
    (r : Var SyscallInstrsChip.Inputs (ZMod p)) (offset : ℕ) :
    ((SyscallInstrsChip.main r).operations offset).interactionsWith (memoryChannel (p := p)).toRaw =
      [(memoryChannel.pulledIf r.is_real
          (SyscallInstrsChip.memPullMsg r r.op_a_memory r.op_a)).toRaw,
       (memoryChannel.pushedIf r.is_real
          (SyscallInstrsChip.memPushMsg r r.op_a 4 r.op_a_value)).toRaw,
       (memoryChannel.pulledIf r.is_real
          (SyscallInstrsChip.memPullMsg r r.op_b_memory r.op_b)).toRaw,
       (memoryChannel.pushedIf r.is_real
          (SyscallInstrsChip.memPushMsg r r.op_b 3 r.op_b_memory.prev_value)).toRaw,
       (memoryChannel.pulledIf r.is_real
          (SyscallInstrsChip.memPullMsg r r.op_c_memory r.op_c)).toRaw,
       (memoryChannel.pushedIf r.is_real
          (SyscallInstrsChip.memPushMsg r r.op_c 2 r.op_c_memory.prev_value)).toRaw] :=
  SyscallInstrsChip.Ledger.syscallInstrsInteractionsWith_memory r offset

/-- One syscall row's typed Memory view. Split out of `syscallInstrsTable_typedMemory` because the
walk needs it *per row*: the currency antecedent supplies `isU64 ∧ ClkBound` for one row's three
pulls, and `channelGuarantees_of_consumedMessages` turns exactly that into the memory
`ChannelGuarantees` the row's own `weakSoundness` consumes. -/
theorem syscallInstrsRow_typedMemory_of_component (table : Table (ZMod p)) (data : ProverData (ZMod p))
    (component : table.component = SyscallInstrsChip.component)
    (row : Array (ZMod p)) :
    typedInteractionValuesWith table.component.operations memoryChannel
        (Environment.fromArray row data) =
      [TypedInteraction.pulledIfValue memoryChannel
       (syscallInstrsRow data row).is_real
       (SyscallInstrsChip.memPulledMessage (syscallInstrsRow data row)
         (syscallInstrsRow data row).op_a_memory
         (syscallInstrsRow data row).op_a),
     TypedInteraction.pushedIfValue memoryChannel
       (syscallInstrsRow data row).is_real
       (SyscallInstrsChip.memPushedMessage (syscallInstrsRow data row)
         (syscallInstrsRow data row).op_a 4
         (syscallInstrsRow data row).op_a_value),
     TypedInteraction.pulledIfValue memoryChannel
       (syscallInstrsRow data row).is_real
       (SyscallInstrsChip.memPulledMessage (syscallInstrsRow data row)
         (syscallInstrsRow data row).op_b_memory
         (syscallInstrsRow data row).op_b),
     TypedInteraction.pushedIfValue memoryChannel
       (syscallInstrsRow data row).is_real
       (SyscallInstrsChip.memPushedMessage (syscallInstrsRow data row)
         (syscallInstrsRow data row).op_b 3
         (syscallInstrsRow data row).op_b_memory.prev_value),
     TypedInteraction.pulledIfValue memoryChannel
       (syscallInstrsRow data row).is_real
       (SyscallInstrsChip.memPulledMessage (syscallInstrsRow data row)
         (syscallInstrsRow data row).op_c_memory
         (syscallInstrsRow data row).op_c),
     TypedInteraction.pushedIfValue memoryChannel
       (syscallInstrsRow data row).is_real
       (SyscallInstrsChip.memPushedMessage (syscallInstrsRow data row)
         (syscallInstrsRow data row).op_c 2
         (syscallInstrsRow data row).op_c_memory.prev_value)] := by
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [typedInteractionValuesWith_raw, Operations.interactionValuesWith_eq_map,
    component, Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval (Environment.fromArray row data))
      (((SyscallInstrsChip.main
        (varFromOffset SyscallInstrsChip.Inputs 0 : Var SyscallInstrsChip.Inputs (ZMod p))
          ).operations (size SyscallInstrsChip.Inputs)).interactionsWith memoryChannel.toRaw) = _
  rw [syscallInstrsMemoryInteractions_gated]
  simp only [List.map_cons, List.map_nil, TypedInteraction.pulledIfValue_raw,
    TypedInteraction.pushedIfValue_raw]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
    List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩⟩⟩⟩ <;>
    first
      | (rw [Channel.eval_pulledIf]
         simp only [SyscallInstrsChip.memPulledMessage, SyscallInstrsChip.memPullMsg,
           circuit_norm, syscallInstrsRow_eq])
      | (rw [Channel.eval_pushedIf]
         simp only [SyscallInstrsChip.memPushedMessage, SyscallInstrsChip.memPushMsg,
           SyscallInstrsChip.clkLowVar, circuit_norm, syscallInstrsRow_eq])

/-- The legacy assembly specializes the component-local Memory projection. -/
theorem syscallInstrsRow_typedMemory (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (row : Array (ZMod p)) :
    typedInteractionValuesWith (syscallInstrsTable witness).component.operations memoryChannel
        (Environment.fromArray row witness.data) =
      [TypedInteraction.pulledIfValue memoryChannel
       (syscallInstrsRow witness.data row).is_real
       (SyscallInstrsChip.memPulledMessage (syscallInstrsRow witness.data row)
         (syscallInstrsRow witness.data row).op_a_memory
         (syscallInstrsRow witness.data row).op_a),
     TypedInteraction.pushedIfValue memoryChannel
       (syscallInstrsRow witness.data row).is_real
       (SyscallInstrsChip.memPushedMessage (syscallInstrsRow witness.data row)
         (syscallInstrsRow witness.data row).op_a 4
         (syscallInstrsRow witness.data row).op_a_value),
     TypedInteraction.pulledIfValue memoryChannel
       (syscallInstrsRow witness.data row).is_real
       (SyscallInstrsChip.memPulledMessage (syscallInstrsRow witness.data row)
         (syscallInstrsRow witness.data row).op_b_memory
         (syscallInstrsRow witness.data row).op_b),
     TypedInteraction.pushedIfValue memoryChannel
       (syscallInstrsRow witness.data row).is_real
       (SyscallInstrsChip.memPushedMessage (syscallInstrsRow witness.data row)
         (syscallInstrsRow witness.data row).op_b 3
         (syscallInstrsRow witness.data row).op_b_memory.prev_value),
     TypedInteraction.pulledIfValue memoryChannel
       (syscallInstrsRow witness.data row).is_real
       (SyscallInstrsChip.memPulledMessage (syscallInstrsRow witness.data row)
         (syscallInstrsRow witness.data row).op_c_memory
         (syscallInstrsRow witness.data row).op_c),
     TypedInteraction.pushedIfValue memoryChannel
       (syscallInstrsRow witness.data row).is_real
       (SyscallInstrsChip.memPushedMessage (syscallInstrsRow witness.data row)
         (syscallInstrsRow witness.data row).op_c 2
         (syscallInstrsRow witness.data row).op_c_memory.prev_value)] :=
  syscallInstrsRow_typedMemory_of_component (syscallInstrsTable witness) witness.data (syscallInstrsTable_component witness) row

/-- The `SyscallInstrs` table's typed Memory view: three decoded register read-prior/read-back
pairs (`op_a` at `+4`, `op_b` at `+3`, `op_c` at `+2`). The `op_a` push carries `op_a_value` rather
than the prior word — that is the `t0` write SP1 performs and the halt table models as a read. -/
theorem syscallInstrsTable_typedMemory (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    typedTableInteractionsWith (syscallInstrsTable witness) memoryChannel =
      (syscallInstrsTable witness).table.flatMap fun row =>
        [TypedInteraction.pulledIfValue memoryChannel
           (syscallInstrsRow witness.data row).is_real
           (SyscallInstrsChip.memPulledMessage (syscallInstrsRow witness.data row)
             (syscallInstrsRow witness.data row).op_a_memory
             (syscallInstrsRow witness.data row).op_a),
         TypedInteraction.pushedIfValue memoryChannel
           (syscallInstrsRow witness.data row).is_real
           (SyscallInstrsChip.memPushedMessage (syscallInstrsRow witness.data row)
             (syscallInstrsRow witness.data row).op_a 4
             (syscallInstrsRow witness.data row).op_a_value),
         TypedInteraction.pulledIfValue memoryChannel
           (syscallInstrsRow witness.data row).is_real
           (SyscallInstrsChip.memPulledMessage (syscallInstrsRow witness.data row)
             (syscallInstrsRow witness.data row).op_b_memory
             (syscallInstrsRow witness.data row).op_b),
         TypedInteraction.pushedIfValue memoryChannel
           (syscallInstrsRow witness.data row).is_real
           (SyscallInstrsChip.memPushedMessage (syscallInstrsRow witness.data row)
             (syscallInstrsRow witness.data row).op_b 3
             (syscallInstrsRow witness.data row).op_b_memory.prev_value),
         TypedInteraction.pulledIfValue memoryChannel
           (syscallInstrsRow witness.data row).is_real
           (SyscallInstrsChip.memPulledMessage (syscallInstrsRow witness.data row)
             (syscallInstrsRow witness.data row).op_c_memory
             (syscallInstrsRow witness.data row).op_c),
         TypedInteraction.pushedIfValue memoryChannel
           (syscallInstrsRow witness.data row).is_real
           (SyscallInstrsChip.memPushedMessage (syscallInstrsRow witness.data row)
             (syscallInstrsRow witness.data row).op_c 2
             (syscallInstrsRow witness.data row).op_c_memory.prev_value)] := by
  rw [typedTableInteractionsWith_eq_flatMap _ witness.data]
  exact List.flatMap_congr fun row _ => syscallInstrsRow_typedMemory witness row

/-- The `SyscallInstrs` table's typed Exit view: per physical row, a single `is_halt`-gated push.
There is no anti-gated companion — a many-row table cannot balance the verifier that way, which is
exactly why the exit accounting is redesigned when the halt table retires. -/
theorem syscallInstrsTable_typedExit_of_component (table : Table (ZMod p)) (data : ProverData (ZMod p))
    (component : table.component = SyscallInstrsChip.component) :
    typedTableInteractionsWith table exitChannel =
      table.table.flatMap fun row =>
        [TypedInteraction.pushedIfValue exitChannel
           (syscallInstrsRow data row).is_halt
           (SyscallInstrsChip.exitMessage
             (syscallInstrsRow data row))] := by
  rw [typedTableInteractionsWith_eq_flatMap _ data]
  apply List.flatMap_congr
  intro row rowMem
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [typedInteractionValuesWith_raw, Operations.interactionValuesWith_eq_map,
    component, Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval (Environment.fromArray row data))
      (((SyscallInstrsChip.main
        (varFromOffset SyscallInstrsChip.Inputs 0 : Var SyscallInstrsChip.Inputs (ZMod p))
          ).operations (size SyscallInstrsChip.Inputs)).interactionsWith exitChannel.toRaw) = _
  rw [syscallInstrsExitInteractions_gated]
  simp only [List.map_cons, List.map_nil, TypedInteraction.pushedIfValue_raw]
  refine List.cons_eq_cons.mpr ⟨?_, rfl⟩
  rw [Channel.eval_pushedIf]
  simp only [SyscallInstrsChip.exitMessage, SyscallInstrsChip.exitMsg,
    SyscallInstrsChip.reduceWord, circuit_norm, syscallInstrsRow_eq]

/-- The original ensemble specializes the component-level Exit ledger. -/
theorem syscallInstrsTable_typedExit (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    typedTableInteractionsWith (syscallInstrsTable witness) exitChannel =
      (syscallInstrsTable witness).table.flatMap fun row =>
        [TypedInteraction.pushedIfValue exitChannel
           (syscallInstrsRow witness.data row).is_halt
           (SyscallInstrsChip.exitMessage
             (syscallInstrsRow witness.data row))] :=
  syscallInstrsTable_typedExit_of_component (syscallInstrsTable witness) witness.data (syscallInstrsTable_component witness)

/-- The Halt table's typed Exit view: per physical row, the gated reduced-word push and the
anti-gated zero push — the hand-off pair the verifier's ungated `⟨exit_code⟩` pull balances. -/
theorem haltTable_typedExit_of_component (table : Table (ZMod p)) (data : ProverData (ZMod p))
    (component : table.component = HaltChip.component) :
    typedTableInteractionsWith table exitChannel =
      table.table.flatMap fun row =>
        [TypedInteraction.pushedIfValue exitChannel
           (haltRow data row).is_real
           (HaltChip.exitMessage (haltRow data row)),
         TypedInteraction.pushedIfValue exitChannel
           (1 - (haltRow data row).is_real)
           (⟨0⟩ : ExitMsg (ZMod p))] := by
  rw [typedTableInteractionsWith_eq_flatMap _ data]
  apply List.flatMap_congr
  intro row rowMem
  apply (List.map_injective_iff.mpr TypedInteraction.raw_injective)
  rw [typedInteractionValuesWith_raw, Operations.interactionValuesWith_eq_map,
    component, Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval (Environment.fromArray row data))
      (((HaltChip.main
        (varFromOffset HaltChip.Inputs 0 : Var HaltChip.Inputs (ZMod p))).operations
          (size HaltChip.Inputs)).interactionsWith exitChannel.toRaw) = _
  rw [HaltChip.interactionsWith_exit_eq]
  simp only [List.map_cons, List.map_nil, TypedInteraction.pushedIfValue_raw]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
  · rw [Channel.eval_pushedIf]
    simp only [HaltChip.exitMessage, HaltChip.exitMsg, circuit_norm, haltRow_eq]
  · rw [Channel.eval_pushedIf]
    simp only [HaltChip.exitPaddingMsg, circuit_norm, haltRow_eq]

/-- The original ensemble specializes the component-level Exit ledger. -/
theorem haltTable_typedExit (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    typedTableInteractionsWith (haltTable witness) exitChannel =
      (haltTable witness).table.flatMap fun row =>
        [TypedInteraction.pushedIfValue exitChannel
           (haltRow witness.data row).is_real
           (HaltChip.exitMessage (haltRow witness.data row)),
         TypedInteraction.pushedIfValue exitChannel
           (1 - (haltRow witness.data row).is_real)
           (⟨0⟩ : ExitMsg (ZMod p))] :=
  haltTable_typedExit_of_component (haltTable witness) witness.data (haltTable_component witness)

/-- The Halt table's per-row full guarantee bundle: byte and program grounded by the
finished-channel engine, State and Exit structurally `True`, and the memory read-prior pulls
supplied as the explicit premise (a memory-side balance fact). -/
private theorem haltTable_fullGuarantees
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (byteGuarantees : (haltTable witness).ChannelGuarantees byteChannel.toRaw)
    (programGuarantees : (haltTable witness).ChannelGuarantees programChannel.toRaw)
    (memoryGuarantees : (haltTable witness).ChannelGuarantees memoryChannel.toRaw)
    {row : Array (ZMod p)} (rowMem : row ∈ (haltTable witness).table) :
    (haltTable witness).component.operations.FullGuarantees
      (Environment.fromArray row witness.data) := by
  have hlist : (haltTable witness).component.circuit.channelsWithGuarantees =
      [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw,
       exitChannel.toRaw] := by
    rw [haltTable_component]
    rfl
  simp only [Component.guarantees_iff, Component.rowOperations]
  rw [GeneralFormalCircuit.guarantees_iff]
  intro channel channelMem
  show (haltTable witness).component.rowOperations.ChannelGuarantees channel
    (Environment.fromArray row witness.data)
  rw [← Component.channelGuarantees_iff]
  rw [hlist] at channelMem
  rcases List.mem_cons.mp channelMem with rfl | channelMem
  · simpa only [Table.environment, haltTable_data] using byteGuarantees row rowMem
  rcases List.mem_cons.mp channelMem with rfl | channelMem
  · intro i hi hmult
    exact stateChannel_interaction_guarantees _ hmult
  rcases List.mem_cons.mp channelMem with rfl | channelMem
  · simpa only [Table.environment, haltTable_data] using programGuarantees row rowMem
  rcases List.mem_cons.mp channelMem with rfl | channelMem
  · simpa only [Table.environment, haltTable_data] using memoryGuarantees row rowMem
  · rw [List.mem_singleton.mp channelMem]
    intro i hi hmult
    exact exitChannel_interaction_guarantees _ hmult

/-- The per-row `Spec` extraction through `Component.weakSoundness`, from the table-level facts
(the `memoryBumpRow_spec_of_facts` split, for the same elaboration-budget reason). -/
private theorem haltRow_spec_of_facts
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (tableConstraints : (haltTable witness).Constraints)
    (byteGuarantees : (haltTable witness).ChannelGuarantees byteChannel.toRaw)
    (programGuarantees : (haltTable witness).ChannelGuarantees programChannel.toRaw)
    (memoryGuarantees : (haltTable witness).ChannelGuarantees memoryChannel.toRaw)
    {row : Array (ZMod p)} (rowMem : row ∈ (haltTable witness).table) :
    HaltChip.Spec (haltRow witness.data row) := by
  have hassump : (haltTable witness).component.CircuitAssumptions
      (Environment.fromArray row witness.data) := by
    rw [haltTable_component]
    rw [show ∀ env, (HaltChip.component (p := p)).CircuitAssumptions env = True from
      fun _ => HaltChip.circuit_Assumptions_apply _ _]
    trivial
  have spec := ((haltTable witness).component.weakSoundness
    (env := Environment.fromArray row witness.data)
    hassump (by simpa only [Table.environment, haltTable_data] using tableConstraints row rowMem)
    (haltTable_fullGuarantees witness byteGuarantees programGuarantees memoryGuarantees rowMem)).1
  rw [haltTable_component,
    show ∀ env, (HaltChip.component (p := p)).Spec env =
        HaltChip.Spec (valueFromOffset HaltChip.Inputs 0 env) from
      fun _ => HaltChip.circuit_Spec_apply _ _ _] at spec
  exact spec

/-- Every Halt row satisfies the chip's semantic `Spec`: `Component.weakSoundness` with the
trivial `Assumptions`, the row's constraints, byte/program guarantees from the finished-channel
engine, structural State/Exit guarantees, and the supplied memory pull guarantee. -/
theorem haltTable_spec (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels)
    (memoryGuarantees : (haltTable witness).ChannelGuarantees memoryChannel.toRaw) :
    ∀ row ∈ (haltTable witness).table,
      HaltChip.Spec (haltRow witness.data row) := by
  have tableMem : haltTable witness ∈ witness.tables :=
    haltTableSlot.table_mem witness
  have tableConstraints : (haltTable witness).Constraints :=
    constraints _ tableMem
  have grounded := (sp1_finishedChannel_guarantees witness constraints balanced).2
    _ tableMem
  intro row rowMem
  exact haltRow_spec_of_facts witness tableConstraints grounded.1 grounded.2
    memoryGuarantees rowMem

/-! ## Active Halt rows -/

/-- The active rows of the Halt table: at most one (the exit hand-off balance forces it), the
halting shard's real ECALL witness row. -/
@[expose] noncomputable def realHaltRows
    (witness : EnsembleWitness (sp1Ensemble (p := p))) : List (Array (ZMod p)) :=
  (haltTable witness).table.filter fun row =>
    (haltRow witness.data row).is_real = 1

/-- Membership in the active Halt rows unpacks to physical-table membership plus the live
selector. -/
theorem mem_realHaltRows (witness : EnsembleWitness (sp1Ensemble (p := p)))
    {row : Array (ZMod p)} (rowMem : row ∈ realHaltRows witness) :
    row ∈ (haltTable witness).table ∧
      (haltRow witness.data row).is_real = 1 := by
  rw [realHaltRows, List.mem_filter] at rowMem
  simpa only [decide_eq_true_eq] using rowMem

/-- The `SyscallInstrs` table's per-row full guarantee bundle. Seven channels rather than the halt
table's five: the two extra buses are the ones only this chip speaks on, and both carry `True`, so
D2's carve-outs stay *derived from balance* rather than promised here. -/
private theorem syscallInstrsTable_fullGuarantees
    (table : Table (ZMod p)) (data : ProverData (ZMod p)) (component : table.component = SyscallInstrsChip.component)
    (sameData : table.data = data)
    (byteGuarantees : table.ChannelGuarantees byteChannel.toRaw)
    (programGuarantees : table.ChannelGuarantees programChannel.toRaw)
    {row : Array (ZMod p)}
    (memoryGuarantees : table.component.operations.ChannelGuarantees
      memoryChannel.toRaw (Environment.fromArray row data))
    (rowMem : row ∈ table.table) :
    table.component.operations.FullGuarantees
      (Environment.fromArray row data) := by
  have hlist : table.component.circuit.channelsWithGuarantees =
      [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw,
       exitChannel.toRaw, syscallChannel.toRaw, publicValuesChannel.toRaw] := by
    rw [component]
    rfl
  simp only [Component.guarantees_iff, Component.rowOperations]
  rw [GeneralFormalCircuit.guarantees_iff]
  intro channel channelMem
  show table.component.rowOperations.ChannelGuarantees channel
    (Environment.fromArray row data)
  rw [← Component.channelGuarantees_iff]
  rw [hlist] at channelMem
  rcases List.mem_cons.mp channelMem with rfl | channelMem
  · simpa only [Table.environment, sameData] using byteGuarantees row rowMem
  rcases List.mem_cons.mp channelMem with rfl | channelMem
  · intro i hi hmult
    exact stateChannel_interaction_guarantees _ hmult
  rcases List.mem_cons.mp channelMem with rfl | channelMem
  · simpa only [Table.environment, sameData] using programGuarantees row rowMem
  rcases List.mem_cons.mp channelMem with rfl | channelMem
  · exact memoryGuarantees
  rcases List.mem_cons.mp channelMem with rfl | channelMem
  · intro i hi hmult
    exact exitChannel_interaction_guarantees _ hmult
  rcases List.mem_cons.mp channelMem with rfl | channelMem
  · intro i hi hmult
    exact syscallChannel_interaction_guarantees _ hmult
  · rw [List.mem_singleton.mp channelMem]
    intro i hi hmult
    exact publicValuesChannel_interaction_guarantees _ hmult

/-- The per-row `Spec` extraction through `Component.weakSoundness`. The Memory guarantee is taken
**at this row's environment** rather than table-wide, because that is the form the walk can supply:
its currency antecedent hands one row's pulls their `isU64 ∧ ClkBound` at a time. -/
theorem syscallInstrsRow_spec_of_component
    (table : Table (ZMod p)) (data : ProverData (ZMod p)) (component : table.component = SyscallInstrsChip.component)
    (sameData : table.data = data)
    (tableConstraints : table.Constraints)
    (byteGuarantees : table.ChannelGuarantees byteChannel.toRaw)
    (programGuarantees : table.ChannelGuarantees programChannel.toRaw)
    {row : Array (ZMod p)}
    (memoryGuarantees : table.component.operations.ChannelGuarantees
      memoryChannel.toRaw (Environment.fromArray row data))
    (rowMem : row ∈ table.table) :
    SyscallInstrsChip.Spec (syscallInstrsRow data row) := by
  have hassump : table.component.CircuitAssumptions
      (Environment.fromArray row data) := by
    rw [component]
    rw [show ∀ env, (SyscallInstrsChip.component (p := p)).CircuitAssumptions env = True from
      fun _ => SyscallInstrsChip.circuit_Assumptions_apply _ _]
    trivial
  have spec := (table.component.weakSoundness
    (env := Environment.fromArray row data)
    hassump (by simpa only [Table.environment, sameData] using tableConstraints row rowMem)
    (syscallInstrsTable_fullGuarantees table data component sameData byteGuarantees programGuarantees
      memoryGuarantees rowMem)).1
  rw [component,
    show ∀ env, (SyscallInstrsChip.component (p := p)).Spec env =
        SyscallInstrsChip.Spec (valueFromOffset SyscallInstrsChip.Inputs 0 env) from
      fun _ => SyscallInstrsChip.circuit_Spec_apply _ _ _] at spec
  exact spec

/-- The legacy assembly specializes component-local syscall soundness. -/
theorem syscallInstrsRow_spec_of_facts
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (tableConstraints : (syscallInstrsTable witness).Constraints)
    (byteGuarantees : (syscallInstrsTable witness).ChannelGuarantees byteChannel.toRaw)
    (programGuarantees : (syscallInstrsTable witness).ChannelGuarantees programChannel.toRaw)
    {row : Array (ZMod p)}
    (memoryGuarantees : (syscallInstrsTable witness).component.operations.ChannelGuarantees
      memoryChannel.toRaw (Environment.fromArray row witness.data))
    (rowMem : row ∈ (syscallInstrsTable witness).table) :
    SyscallInstrsChip.Spec (syscallInstrsRow witness.data row) :=
  syscallInstrsRow_spec_of_component _ witness.data (syscallInstrsTable_component witness)
    (syscallInstrsTable_data witness)
    tableConstraints byteGuarantees programGuarantees memoryGuarantees rowMem

/-- **Every `SyscallInstrs` row satisfies the chip's semantic `Spec`.** This is the extractor the
stash was missing: it registered the table and decoded its rows, but nothing carried the row's
meaning out of the ensemble, so every downstream fact about a syscall edge was unreachable. -/
theorem syscallInstrsTable_spec (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels)
    (memoryGuarantees : (syscallInstrsTable witness).ChannelGuarantees memoryChannel.toRaw) :
    ∀ row ∈ (syscallInstrsTable witness).table,
      SyscallInstrsChip.Spec (syscallInstrsRow witness.data row) := by
  have tableMem : syscallInstrsTable witness ∈ witness.tables :=
    syscallInstrsTableSlot.table_mem witness
  have tableConstraints : (syscallInstrsTable witness).Constraints :=
    constraints _ tableMem
  have grounded := (sp1_finishedChannel_guarantees witness constraints balanced).2
    _ tableMem
  intro row rowMem
  exact syscallInstrsRow_spec_of_facts witness tableConstraints grounded.1 grounded.2
    (by simpa only [Table.environment, syscallInstrsTable_data] using memoryGuarantees row rowMem) rowMem

/-- The active rows of the `SyscallInstrs` table. -/
@[expose] noncomputable def realSyscallInstrsRows
    (witness : EnsembleWitness (sp1Ensemble (p := p))) : List (Array (ZMod p)) :=
  (syscallInstrsTable witness).table.filter fun row =>
    (syscallInstrsRow witness.data row).is_real = 1

/-- Membership in the active syscall rows unpacks to physical-table membership plus the live
selector. -/
theorem mem_realSyscallInstrsRows (witness : EnsembleWitness (sp1Ensemble (p := p)))
    {row : Array (ZMod p)} (rowMem : row ∈ realSyscallInstrsRows witness) :
    row ∈ (syscallInstrsTable witness).table ∧
      (syscallInstrsRow witness.data row).is_real = 1 := by
  rw [realSyscallInstrsRows, List.mem_filter] at rowMem
  simpa only [decide_eq_true_eq] using rowMem

end SP1Clean.Soundness
