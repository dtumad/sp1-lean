module

public import SP1Clean.Proofs.Completeness.MixedProgramFetches
public import SP1Clean.Proofs.Completeness.MixedSyscallTable
import SP1Clean.Proofs.Chips.SyscallInstrsChip.Ledger
import SP1Clean.Soundness.HostCallProjection

/-! # ECALL fetches on the mixed syscall table

The physical instruction-to-host row pulls the committed ECALL word at the
event's PC, with its fixed register operands. Padding retains a disabled pull
at each additional physical row.
-/

public section

open Clean

namespace SP1Clean.TraceGen
open Circuit Air.Flat Semantics Machine FormalModel.Shard Channels Soundness

/-- The released ECALL reader and ROM agree on all PC limbs, register fields and flags. -/
theorem syscallInstruction_programMessage (incoming : AccessFrontier) (call : CoreSyscallEvent) :
    SyscallInstrsChip.programMessage (syscallInstruction (p := SP1Prime) incoming call) =
      ProgramTable.message (ecallProgramRow (ProgramTable.pcLimbs call.pc)) := by
  simp only [SyscallInstrsChip.programMessage,syscallInstruction,cpuStateCols,ProgramTable.message,ecallProgramRow,
    ProgramTable.pcLimbs,Word.ofBitVec64_eq_limbs,BitVec.extractLsb'_toNat]
  rfl

namespace MixedProgramFetches

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent} {limits : ResourceLimits}
    (run : AdmissibleExecution limits SP1Prime image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)

include run routed in
/-- At every routed ECALL, the complete decoded ROM payload is the message consumed by its actual instruction row. -/
theorem syscall_fetch (incoming : AccessFrontier) (clock : ℕ) (call : CoreSyscallEvent)
    (member : MixedCompiledRow.syscall incoming clock call ∈ rows) :
    fetch? image (.syscall incoming clock call) = some (SyscallInstrsChip.programMessage (syscallInstruction incoming call)) := by
  obtain ⟨compiled,same,size⟩ := admissibleExecution_routeMixedRows run
  obtain rfl := Option.some.inj (routed.symm.trans same)
  obtain ⟨cut,atRow⟩ := List.getElem?_of_mem member
  have inEvents := (List.getElem?_eq_some_iff.mp atRow).1.trans_eq size
  have atEvent := List.getElem?_eq_getElem inEvents
  cases e : events[cut] with
  | ordinary =>
    rw [e] at atEvent
    obtain ⟨_,_,_,_,_,_,_,_,_,found⟩ := routeMixedRows?_at routed atEvent
    cases Option.some.inj (found.symm.trans atRow)
  | syscall other =>
    rw [e] at atEvent
    obtain ⟨_,_,_,_,_,found⟩ := routeMixedRows?_at routed atEvent
    cases Option.some.inj (found.symm.trans atRow)
    obtain ⟨_,_,_,_,_,step,_⟩ := admissibleExecution_syscall_from_prefix run atEvent
    cases step with
    | syscall ran =>
      obtain ⟨_,_,_,fetched,_,_,_,rfl⟩ := HostState.step_observations ran
      rw [syscallInstruction_programMessage]
      simp only [fetch?,pc,HostExecution.toEvent,fetched]
      rfl

end MixedProgramFetches

namespace MixedSyscallTable

private theorem row_program (env : Environment SP1Field) :
    HostCallLedger.producer.operations.interactionValuesWith programChannel.toRaw env =
      [programChannel.pulledIfValue (HostCallLedger.input env).is_real (SyscallInstrsChip.programMessage (HostCallLedger.input env))] := by
  rw [Operations.interactionValuesWith,← HostCallProjection.other_interactions _ (by
    apply ne_of_apply_ne RawChannel.name
    decide),Component.interactionsWith_eq]
  change List.map (AbstractInteraction.eval env)
      (((SyscallInstrsChip.main (varFromOffset SyscallInstrsChip.Inputs 0 : Var SyscallInstrsChip.Inputs SP1Field)).operations
        (size SyscallInstrsChip.Inputs)).interactionsWith programChannel.toRaw) = _
  rw [SyscallInstrsChip.Ledger.syscallInstrsInteractionsWith_program]
  simp only [List.map_cons,List.map_nil]
  refine List.cons_eq_cons.mpr ⟨?_,rfl⟩
  change AbstractInteraction.eval env
    ((programChannel.pulledIf (varFromOffset SyscallInstrsChip.Inputs 0).is_real
      (SyscallInstrsChip.programMsg (varFromOffset SyscallInstrsChip.Inputs 0))).toRaw) = _
  rw [Channel.eval_pulledIf]
  rw [HostCallLedger.input,← eval_varFromOffset_valueFromOffset]
  simp only [SyscallInstrsChip.programMsg,SyscallInstrsChip.programMessage,circuit_norm]

/-- One complete physical pull per generated ECALL input, followed by every zero-multiplicity padding pull. -/
theorem program_ledger (compiled : List MixedCompiledRow) (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    (table compiled data hint fit).interactionsWith programChannel.toRaw =
      (compiled.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).map (fun r => programChannel.pulledValue (SyscallInstrsChip.programMessage r)) ++
        List.replicate (WitnessGeneration.demandPadding (compiled.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).length)
          (programChannel.pulledIfValue 0 (SyscallInstrsChip.programMessage padding)) := by
  let actual := table compiled data hint fit
  let pull (r : SyscallInstrsChip.Inputs SP1Field) := programChannel.pulledIfValue r.is_real (SyscallInstrsChip.programMessage r)
  have ledger : actual.interactionsWith programChannel.toRaw = (inputs compiled).map pull := by
    rw [← all_inputs compiled data actual.data hint fit,List.map_map]
    change actual.table.flatMap _ = _
    rw [List.map_eq_flatMap]
    apply List.flatMap_congr
    intro row _
    exact row_program (Environment.fromArray row actual.data)
  rw [ledger, inputs, WitnessGeneration.demandRows_map]
  congr 1
  apply List.map_congr_left
  intro r seen
  obtain ⟨entry,_,h⟩ := List.mem_filterMap.mp seen
  cases entry with
  | ordinary => contradiction
  | syscall f c call => cases h; rfl

/-- Reading just the active pulls gives the chronological ECALL subsequence, including repeated identical fetches. -/
theorem active_program_ledger (compiled : List MixedCompiledRow) (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    ((table compiled data hint fit).interactionsWith programChannel.toRaw).filter (fun i => decide (i.mult ≠ 0)) =
      (compiled.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).map (fun r => programChannel.pulledValue (SyscallInstrsChip.programMessage r)) := by
  rw [program_ledger,List.filter_append,List.filter_replicate]
  simp only [Channel.pulledIfValue,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,List.append_nil]
  apply List.filter_eq_self.mpr
  intro i seen
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp seen
  exact decide_eq_true (one_ne_zero : (1 : SP1Field) ≠ 0)

/-- The generated active pulls are exactly the ECALL subsequence of fetches from the
original program image, retaining its event order and duplicate PCs. -/
theorem active_program_fetches {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (run : AdmissibleExecution limits SP1Prime image source target events) {compiled : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some compiled)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    ((table compiled data hint fit).interactionsWith programChannel.toRaw).filter (fun i => decide (i.mult ≠ 0)) =
      (compiled.filterMap fun r => match r with
        | .ordinary _ => none
        | .syscall _ _ _ => MixedProgramFetches.fetch? image r).map programChannel.pulledValue := by
  rw [active_program_ledger,List.map_filterMap,List.map_filterMap]
  apply List.filterMap_congr rfl
  intro r member
  cases r with
  | ordinary => rfl
  | syscall f clk call =>
    change some _ = (MixedProgramFetches.fetch? _ _).map _
    rw [MixedProgramFetches.syscall_fetch run routed _ _ _ member]
    rfl

end MixedSyscallTable
end SP1Clean.TraceGen
