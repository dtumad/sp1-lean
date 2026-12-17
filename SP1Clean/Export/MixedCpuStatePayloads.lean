module

import SP1Clean.Export.MixedCpuStateRows
import SP1Clean.Proofs.Completeness.MixedSyscallHandoff
public import SP1Clean.Export.WriteGeneratedByteClients
public import SP1Clean.Export.WriteHostSourceGrounding

/-! # Physical State messages of mixed ECALL and normalization rows

Every genuine syscall starts at its incoming five limbs and pushes its uncarried
clock and selected PC. A generated StateBump consumes precisely that same raw
message when a carry occurs. The scheduler retains the disabled suffix.
-/

public section

namespace SP1Clean.Export.MixedCpuState
open Circuit Air.Flat Channels Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteSourceRegistry

/-- Every generated ECALL carries its actual incoming coordinates and raw successor,
including the selected HALT parking address and a possibly uncarried clock. -/
theorem ecall_edge (f : AccessFrontier) (call : CoreSyscallEvent) :
    let r := syscallInstruction (p := SP1Prime) f call
    SyscallInstrsChip.statePulledMessage r = (StateRecord.canonical call.clock call.pc.toNat).toMessage ∧
      SyscallInstrsChip.statePushedMessage r = (syscallPushedState call).toMessage := by
  intro r
  have low := clkLow_eq (p := SP1Prime) call.clock call.pc.toNat
  have high : (cpuStateCols (p := SP1Prime) call.clock call.pc.toNat).clk_high = (call.clock / 2^24 : ℕ) := by
    rw [cpuStateCols_clk_high,Nat.shiftRight_eq_div_pow]
  constructor
  · unfold SyscallInstrsChip.statePulledMessage StateRecord.toMessage
    rw [StateMsg.mk.injEq]
    refine ⟨high,low,?_,?_,?_⟩
    all_goals simp [r,syscallInstruction,StateRecord.canonical,cpuStateCols,Nat.shiftRight_eq_div_pow]
  · unfold SyscallInstrsChip.statePushedMessage StateRecord.toMessage
    rw [StateMsg.mk.injEq]
    refine ⟨?_,?_,rfl,rfl,rfl⟩
    · change (cpuStateCols (p := SP1Prime) call.clock call.pc.toNat).clk_high = _
      rw [high]
      unfold syscallPushedState
      split <;> rfl
    · change (cpuStateCols (p := SP1Prime) call.clock call.pc.toNat).clk_0_16 + (cpuStateCols (p := SP1Prime) call.clock call.pc.toNat).clk_16_24 * 65536 + 264 = _
      rw [low]
      unfold syscallPushedState
      split <;> exact (Nat.cast_add _ _).symm

/-- Decode all input columns of the installed StateBump table under the evaluator of
the final witness, preserving the chronological selection and every padding input. -/
theorem bump_inputs (registers : List MemoryBumpEvent) (pushes : List StateBumpEvent)
    (data evaluation : ProverData SP1Field) (mh sh) :
    (InstalledAssembly.bumpTables registers pushes data mh sh).2.table.map (stateBumpRow evaluation) =
      stateBumpTraceInputs pushes ++ List.replicate (WitnessGeneration.demandPadding pushes.length)
        StateBumpChip.paddingInputs := by
  let c := providerTableFor (p := SP1Prime) .stateBump
  have decode (ins : List (c.Input SP1Field)) (gen : ProverData SP1Field) (fits fixed consistent) :
      (Table.build c ins gen (.empty _) fits fixed consistent).table.map (stateBumpRow evaluation) = ins :=
    Table.build_inputs c ins gen (.empty _) fits fixed consistent evaluation
  unfold InstalledAssembly.bumpTables
  dsimp only []
  erw [decode]
  change stateBumpTraceInputs pushes ++ List.replicate
    (WitnessGeneration.demandPadding (stateBumpTraceInputs (p := SP1Prime) pushes).length) _ = _
  simp only [stateBumpTraceInputs,List.length_map]

/-- The physical two-site contribution of one generated normalization row. -/
@[expose] def bumpPair (r : SP1Clean.StateBumpChip.Inputs SP1Field) : List (TypedInteraction (Channels.stateChannel (p := SP1Prime))) :=
  statePairInteractions r.is_real (StateBumpChip.pulledMessage r,StateBumpChip.pushedMessage r)

/-- The active normalization inputs carry the raw and normalized record of each
selected mixed row, before any demand padding. -/
theorem bump_active (inputs : List MixedBumpInput) :
    (stateBumpTraceInputs (MixedBumpInput.stateRows inputs)).flatMap bumpPair =
      inputs.flatMap (fun i => if i.raw = i.raw.normalize then [] else
        statePairInteractions 1 (i.raw.toMessage,i.raw.normalize.toMessage)) := by
  induction inputs with
  | nil => rfl
  | cons i tail ih =>
    by_cases fixed : i.raw = i.raw.normalize
    · simpa only [MixedBumpInput.stateRows,List.filterMap_cons,MixedBumpInput.stateBump?,ite_eq_left fixed,
        stateBumpTraceInputs,List.flatMap_cons,List.nil_append] using ih
    · simp only [MixedBumpInput.stateRows,List.filterMap_cons,MixedBumpInput.stateBump?,ite_eq_right fixed,stateBumpTraceInputs,
        List.map_cons,List.flatMap_cons] at *
      rw [ih]
      apply congrArg (· ++ _)
      simp only [bumpPair,StateRecord.pulledMessage_stateBumpCols,StateRecord.pushedMessage_stateBumpCols]
      rfl

/-- The exact physical normalization table, ordered by mixed tape position. A changed
record pays a raw pull and a normalized push, followed by the physical padding pairs. -/
theorem bump_pairs (registers : List MemoryBumpEvent) (inputs : List MixedBumpInput)
    (data : ProverData SP1Field) (mh sh) :
    let states := MixedBumpInput.stateRows inputs
    let t := (InstalledAssembly.bumpTables registers states data mh sh).2
    typedTableInteractionsWith t Channels.stateChannel =
      inputs.flatMap (fun i => if i.raw = i.raw.normalize then [] else
        statePairInteractions 1 (i.raw.toMessage,i.raw.normalize.toMessage)) ++
      (List.replicate (WitnessGeneration.demandPadding states.length) StateBumpChip.paddingInputs).flatMap bumpPair := by
  intro states t
  have exactRows := stateBumpTable_typedState_of_component t data rfl
  change typedTableInteractionsWith t Channels.stateChannel = t.table.flatMap (fun cells => bumpPair (stateBumpRow data cells)) at exactRows
  rw [exactRows,← List.flatMap_map]
  rw [bump_inputs registers states data data mh sh,List.flatMap_append]
  apply congrArg (· ++ _)
  change (stateBumpTraceInputs (MixedBumpInput.stateRows inputs)).flatMap bumpPair = _
  exact bump_active inputs

/-- The CPU State pull/push pair at one ECALL input, including its physical selector. -/
@[expose] def ecallPair (r : SP1Clean.SyscallInstrsChip.Inputs SP1Field) : List (TypedInteraction (Channels.stateChannel (p := SP1Prime))) :=
  statePairInteractions r.is_real (SyscallInstrsChip.statePulledMessage r,SyscallInstrsChip.statePushedMessage r)

/-- Chronological ECALL State edges, before the generated demand padding. -/
@[expose] def ecallAt : MixedCompiledRow → List (TypedInteraction (Channels.stateChannel (p := SP1Prime)))
  | .ordinary _ => []
  | .syscall _ _ call => statePairInteractions 1
      ((StateRecord.canonical call.clock call.pc.toNat).toMessage,(syscallPushedState call).toMessage)

/-- Unpartition the active ECALL bucket back to the original mixed tape, keeping its
zero-selector physical suffix as a separately identified list. -/
theorem ecall_pairs (rows : List MixedCompiledRow) :
    (MixedSyscallTable.inputs rows).flatMap ecallPair = rows.flatMap ecallAt ++
      (List.replicate (WitnessGeneration.demandPadding (rows.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).length)
        MixedSyscallTable.padding).flatMap ecallPair := by
  rw [MixedSyscallTable.inputs,List.flatMap_append]
  apply congrArg (· ++ _)
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    cases row with
    | ordinary r =>
      simpa only [List.filterMap_cons,MixedCompiledRow.syscallInput?,List.flatMap_cons,ecallAt,List.nil_append] using ih
    | syscall f n call =>
      simp only [List.filterMap_cons,MixedCompiledRow.syscallInput?,List.flatMap_cons,ecallAt,ih]
      apply congrArg (· ++ _)
      simp only [ecallPair,(ecall_edge f call).1,(ecall_edge f call).2]
      rfl

/-- All three system groups in the projected mixed supervisor recover the physical
scheduler inputs under the final evaluator, including every ECALL and checkpoint row. -/
theorem system_inputs {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (finish : HostHintQueue.State SP1Field) (data : ProverData SP1Field) (hint : ProverHint SP1Field)
    (header : SP1PublicIO SP1Field) (packets : List WriteObservations.Packet)
    (bank : WriteMixedControlTables.Remaining image source target finish) :
    let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank
    let core := HostLocalCore.localWitness (hostWitness w)
    let ins := rows.map MixedCompiledRow.bumpInput
    let states := MixedBumpInput.stateRows ins
    (LocalCore.systemTable core 1).table.map (stateBumpRow core.data) =
      stateBumpTraceInputs states ++ List.replicate (WitnessGeneration.demandPadding states.length) StateBumpChip.paddingInputs ∧
      (LocalCore.systemTable core 2).table.map (haltRow core.data) = MixedHaltPadding.inputs source target ∧
      (LocalCore.systemTable core 3).table.map (syscallInstrsRow core.data) = MixedSyscallTable.inputs rows := by
  intro w core ins states
  have actual := system_cells run routed finish data hint header packets bank
  rw [actual.1,actual.2.1,actual.2.2,List.map_map]
  refine ⟨bump_inputs _ _ data core.data _ _, MixedHaltPadding.all_inputs source target data core.data,?_⟩
  have originalInput (cells : Array SP1Field) :
      syscallInstrsRow core.data (cells.extract 0 (SyscallInstrsChip.component (p := SP1Prime)).width) =
      HostCallLedger.input (Environment.fromArray cells core.data) := HostCallProjection.input_prefix cells core.data core.data
  simp only [Function.comp_def,originalInput]
  exact MixedSyscallTable.all_inputs rows data core.data hint (WriteMixedSourceTables.heights run routed).ecall

end SP1Clean.Export.MixedCpuState
