module

public import SP1Clean.Proofs.Completeness.MixedSyscallFetches
import SP1Clean.Proofs.Chips.SyscallInstrsChip.Ledger
import SP1Clean.Soundness.HostCallProjection

/-! # Generic syscall routing on the mixed ECALL table

All eight native host codes dispatch through HostCall. Their generic syscall routing
byte is zero. The released instruction still records one occurrence per physical row.
-/

public section

open Clean

namespace SP1Clean.TraceGen.MixedSyscallTable

open Circuit Air.Flat Channels Machine Semantics Soundness FormalModel.Shard
open SyscallInstrsChip SyscallInstrsChip.Ledger WitnessGeneration

private theorem routing_site (r : Var SyscallInstrsChip.Inputs SP1Field) (offset : Nat) :
    ((SyscallInstrsChip.main r).operations offset).interactionsWith syscallChannel.toRaw =
      [(syscallChannel.pushedIf (tableByteVar r) (syscallMsg r)).toRaw] := by
  simp only [Operations.interactionsWith,syscallInstrsInteractionBlocks,isZeroInteractions,
    pcArmInteractions,writeArmInteractions,dispatchArmInteractions,commitArmInteractions,
    u16toU8SafeInteractions,u16CompareInteractions,fieldBoundArmInteractions,
    cpuStateInteractions,registerAccessColsInteractions,registerAccessTimestampInteractions,
    ChannelInteraction.toRaw_channel,List.filter_cons,List.filter_nil,List.append_nil,
    List.nil_append,List.cons_append,decide_eq_true_eq,ite_true,ite_false,
    byteChannel_eq_syscallChannel_false,stateChannel_eq_syscallChannel_false,memoryChannel_eq_syscallChannel_false,
    programChannel_eq_syscallChannel_false,exitChannel_eq_syscallChannel_false,publicValuesChannel_eq_syscallChannel_false]
  rfl

private theorem row_weight (env : Environment SP1Field) :
    (HostCallLedger.producer.operations.interactionValuesWith syscallChannel.toRaw env).map Interaction.mult =
      [tableByte (HostCallLedger.input env)] := by
  rw [Operations.interactionValuesWith,← HostCallProjection.other_interactions _ (by apply ne_of_apply_ne RawChannel.name; decide),
    Component.interactionsWith_eq]
  let r := varFromOffset (F := SP1Field) SyscallInstrsChip.Inputs 0
  change ((List.map (AbstractInteraction.eval env) (((SyscallInstrsChip.main r).operations (size SyscallInstrsChip.Inputs)).interactionsWith syscallChannel.toRaw)).map _) = _
  rw [routing_site]
  simp only [List.map_cons,List.map_nil,Channel.eval_pushedIf,Channel.pushedIfValue]
  rw [HostCallLedger.input,← eval_varFromOffset_valueFromOffset]
  simp only [r,tableByte,tableByteVar,circuit_norm]

private theorem supported_weight {r : SyscallInstrsChip.Inputs SP1Field} (real : r.is_real = 1)
    (selectors : SelectorsValid r) (supported : SyscallKind.Supported r.op_a_memory.prev_value.toBitVec64) :
    tableByte r = 0 := by
  obtain ⟨kind,code⟩ := supported
  have value := (tableByte_syscallEventOfRow r selectors real).symm
  change (tableByte r).val = r.op_a_memory.prev_value.toBitVec64.toNat / 256 % 256 at value
  rw [← code] at value
  have short : kind.code.toNat < 256 := by cases kind <;> decide
  exact (ZMod.val_eq_zero _).mp (by simpa only [Nat.div_eq_of_lt short,Nat.zero_mod] using value)

/-- The complete generic syscall bus has one disabled occurrence per scheduled ECALL
row, including real calls. Its physical height counts every occurrence. -/
theorem routing_weights {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} {compiled : List MixedCompiledRow}
    (run : AdmissibleExecution limits SP1Prime image source target events)
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some compiled)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    ((table compiled data hint fit).interactionsWith syscallChannel.toRaw).map Interaction.mult =
      List.replicate (demandHeight (compiled.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).length) 0 := by
  let actual := table compiled data hint fit
  have weights : (actual.interactionsWith syscallChannel.toRaw).map Interaction.mult = (inputs compiled).map tableByte := by
    rw [← all_inputs compiled data actual.data hint fit,List.map_map]
    change (actual.table.flatMap _).map _ = _
    rw [List.map_flatMap,List.map_eq_flatMap]
    apply List.flatMap_congr
    intro row _
    exact row_weight (actual.environment row)
  obtain ⟨_,same,ready⟩ := admissibleExecution_syscallInputs run
  cases Option.some.inj (routed.symm.trans same)
  have zero (r : SyscallInstrsChip.Inputs SP1Field) (inside : r ∈ inputs compiled) : tableByte r = 0 := by
    rcases List.mem_append.mp inside with live | disabled
    · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp live
      obtain ⟨real,_,conditions⟩ := ready.get (i := i) (by rw [ready.length_eq]; exact hi) hi
      obtain ⟨contract,_,guard⟩ := conditions data hint
      exact supported_weight real contract.2.2.2.2.2.1 (guard real).2
    · rw [List.eq_of_mem_replicate disabled]
      change ((0 : SP1Field) - 0) * _ = 0
      simp
  rw [weights,← input_height]
  exact List.ext_getElem (by simp) (fun i ha hb => by simp only [List.getElem_map,List.getElem_replicate]; exact zero _ (List.getElem_mem _))

end SP1Clean.TraceGen.MixedSyscallTable
