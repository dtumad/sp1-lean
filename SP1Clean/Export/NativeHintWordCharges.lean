module

public import SP1Clean.Export.NativeHintResources
import SP1Clean.Soundness.HintWordChargePartition
import SP1Clean.Soundness.HostQueueCPUReplay
public import SP1Clean.Semantics.Resources.HintReadDemand
import SP1Clean.Export.NativeWriteCallCoverage

/-! # HINT_READ word charges on an accepted eight-handler witness

The physical HostCall permutation gives the read headers their original decoded x11 lengths.
Together with the exact cursor inventory this accounts for all padded transfers, even in
segments that include allocating WRITEs.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteObservationAssembly

open Circuit Air.Flat Channels Semantics Soundness NativeCore HostHintReadCPU HostHintReadLocal WriteSourceRegistry
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

private def readStamp (stamp : ℕ × HintQueue.Event) : Option (ℕ × ℕ) :=
  match stamp.2 with
  | .read n => some (stamp.1,n)
  | _ => none

private theorem cpu_stamp (data : ProverData SP1Field) (r : ExecutionRow SP1Prime) :
    (HostQueueCPUReplay.stampedCPU data r).bind readStamp = (HintReadDemand.length? r.event).map (fun n => (StateMsg.timeNat (r.edge data).1,n)) := by
  unfold HostQueueCPUReplay.stampedCPU
  cases r.event with
  | ordinary => rfl
  | syscall call =>
    simp only [queueEvent?, queueCallEvent?, HintReadDemand.length?]
    by_cases len : call.rawCode = SyscallKind.hintLength.code
    · simp [len, SyscallKind.code, readStamp]
    · rw [ite_eq_right len]
      by_cases read : call.rawCode = SyscallKind.hintRead.code <;> simp [read, readStamp]

private theorem header_stamps (first : Table SP1Field) (rest : List (Table SP1Field)) :
    ((HostQueueOrder.activeRows (first :: rest)).filterMap (fun r => readStamp (HostQueueCPUOrder.eventTime r, HostQueueHistory.event r))) =
      (HostHintReadCoverage.activeEnvs first first.data).map (fun env => let call := (HostHintReadCoverage.input env).call
        (clkNat call.clk_high call.clk_low,Word.toNat call.arg2)) := by
  rcases rest with _ | ⟨t, _ | ⟨u, rest⟩⟩ <;>
    simp [HostQueueOrder.activeRows, TransitionView.readIndexedActiveRows,TransitionView.readIndexedRows,
      HostQueueOrder.indices, HostQueueOrder.view, HostQueueOrder.readView, HostHintReadCoverage.activeEnvs,
      List.filter_map,List.filterMap_map,List.map_map,Table.environment,Function.comp_def,readStamp,HostQueueHistory.event,HostQueueCPUOrder.eventTime,HostQueueOrder.time,HostQueueOrder.edge,HostHintReadChip.Inputs.next]
  all_goals
    apply congrArg (List.map _)
    apply List.filter_congr
    intro row _
    exact congrArg (@decide _) (Subsingleton.elim _ _)

/-- The original CPU clock and unpadded length of every HINT_READ, with physical multiplicities. -/
theorem native_hint_stamps (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (funded : ExternalSourcesOpen w)
    (c : GroundingCarrier (cpuBoundary w)) :
    (c.ordered.filterMap (fun row => (HintReadDemand.length? row.event).map
      (fun n => (StateMsg.timeNat (row.edge (nativeHost w).data).1,n)))).Perm
      ((HostHintReadCoverage.activeEnvs (handlerTable (nativeHost w)) (handlerTable (nativeHost w)).data).map
        fun env => let call := (HostHintReadCoverage.input env).call
        (clkNat call.clk_high call.clk_low,Word.toNat call.arg2)) := by
  let host := nativeHost w
  have h := native_replay_inputs w checked fit funded
  have ok := HostHintQueueBoundary.projected_constraints _ (HostFinalMemory.baseWitness_constraints _
    (HostObserved.baseWitness_constraints _ h.checked))
  obtain ⟨store,stored⟩ := native_persistent_queue w checked fit funded
  have observedCalls := (HostQueueCallProjection.calls_projection_of_guarantees (includeVerify := true) host ok
    (native_host_bytes w checked fit funded) (native_host_queue_specs checked fit funded stored)).2
  have signed := native_nonwrite_projection w checked fit funded HostQueueCallProjection.stamped (by
    intro call write
    have code := of_decide_eq_true write
    change call.code.toBitVec64 = SyscallKind.write.code at code
    simp [HostQueueCallProjection.stamped, HostQueueCallProjection.project, queueCallEvent?, code, SyscallKind.code])
  have sys := HostQueueCPUReplay.cpu_inventory host ok
  have cpu := c.exhaustive.filterMap (HostQueueCPUReplay.stampedCPU host.data)
  rw [sys] at cpu
  have all := (cpu.trans (signed.trans observedCalls)).filterMap readStamp
  rw [List.filterMap_filterMap, List.filterMap_map] at all
  simp only [Function.comp_def,cpu_stamp] at all
  exact all.trans (List.Perm.of_eq (header_stamps (handlerTable host) _))

/-- All and only the real CPU HINT_READ lengths reach the original physical read headers. -/
theorem native_hint_lengths (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (funded : ExternalSourcesOpen w)
    (c : GroundingCarrier (cpuBoundary w)) :
    (c.events.filterMap HintReadDemand.length?).Perm
      ((HostHintReadCoverage.activeEnvs (handlerTable (nativeHost w)) (handlerTable (nativeHost w)).data).map
        fun env => Word.toNat (HostHintReadCoverage.input env).call.arg2) := by
  have lengths := (native_hint_stamps checked fit funded c).map Prod.snd
  simpa only [ExecutionCarrier.events,List.filterMap_map,List.map_filterMap,List.map_map,
    Function.comp_def,Option.map_map,Option.map_id'] using lengths

/-- The physical cursor walk accounts for every real transfer in the actual handler span sums. -/
theorem native_hint_spans (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (funded : ExternalSourcesOpen w) :
    let table := handlerTable (nativeHost w)
    (cpuWords w).length = ((HostHintReadCoverage.activeEnvs table table.data).map
      fun env => Address.toNat (HostHintReadCoverage.input env).span.count).sum := by
  let host := nativeHost w
  have h := native_replay_inputs w checked fit funded
  have localOK := HostHintQueueBoundary.projected_constraints _ (HostFinalMemory.baseWitness_constraints _
    (HostObserved.baseWitness_constraints _ h.checked))
  have guarantees (ch : RawChannel SP1Field) (valid : ∀ last, (WriteSourceRegistry.raw (supervisor (observed w)) (.host (.word last))).ChannelGuarantees ch) :
      ∀ table ∈ wordTables host, table.ChannelGuarantees ch := by
    intro table member
    obtain ⟨last,rfl⟩ := word_table_eq (supervisor (observed w)) member
    exact valid last
  have cursor : host.BalancedChannel HintReadWordChip.stateChannel.toRaw := by
    change BalancedInteractions ((hostWitness (supervisor (observed w))).interactionsWith _)
    exact Eq.mpr (congrArg BalancedInteractions (host_protocol_ledger (supervisor (observed w)) _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) h.cursor
  exact HostHintReadPartition.word_charge_headers (handlerTable host) (handlerTable_component host)
    (localOK _ (handlerTable_mem host))
    (wordTables host) (wordTables_aligned host)
    (word_steps_of_guarantees host localOK (guarantees _ h.bytes) (guarantees _ h.words)) (native_hint_handler_clocks checked fit funded)
    (cursor_balanced_of_balancedChannel host (GroundingResources.sourceInterface (p := SP1Prime) source.host.io.hints
      (FinalMemoryChecks.checkTables target.sail.memorySnapshot)) cursor)
/-- Actual enabled transfer occurrences equal the padded word count decoded from the CPU
tape, for every exhaustive chronological carrier on this accepted observer. -/
theorem native_hint_words (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (funded : ExternalSourcesOpen w)
    (c : GroundingCarrier (cpuBoundary w)) :
    (cpuWords w).length = HintReadDemand.continuing (c.events.filterMap HintReadDemand.length?) +
      (c.events.filterMap HintReadDemand.length?).length := by
  let host := nativeHost w
  obtain ⟨store,stored⟩ := native_persistent_queue w checked fit funded
  have tableSpec := native_host_queue_specs checked fit funded stored (handlerTable host) (List.mem_cons_self ..)
  have count := native_hint_spans checked fit funded
  have spans : ∀ env ∈ HostHintReadCoverage.activeEnvs (handlerTable host) (handlerTable host).data,
      Address.toNat (HostHintReadCoverage.input env).span.count = Word.toNat (HostHintReadCoverage.input env).call.arg2 / 8 + 1 := by
    intro env m
    have active := of_decide_eq_true (List.mem_filter.mp m).2
    obtain ⟨row,here,rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    have valid := tableSpec row here
    rw [handlerTable_component] at valid
    have live := HostHintReadCoverage.active_spec _ valid active
    have span : HintReadSpan.Spec _ := live.2.2.2.2.2.2.2.1
    change Address.toNat (HostHintReadCoverage.input ((handlerTable host).environment row)).span.count = Word.toNat (HostHintReadCoverage.input ((handlerTable host).environment row)).call.arg2 / 8 + 1
    rw [span.2.2.2.2.2.2,live.2.2.2.1]
  have values := congrArg List.sum (List.map_congr_left spans)
  have lengths := native_hint_lengths checked fit funded c
  refine count.trans (values.trans ?_)
  simp only [HintReadDemand.continuing, lengths.length_eq, (lengths.map (· / 8)).sum_eq, List.map_map, Function.comp_def, List.length_map]
  change (List.map (fun e => Word.toNat (HostHintReadCoverage.input e).call.arg2 / 8 + 1) _).sum =
    (List.map (fun e => Word.toNat (HostHintReadCoverage.input e).call.arg2 / 8) _).sum + _
  generalize HostHintReadCoverage.activeEnvs (handlerTable (nativeHost w)) (handlerTable (nativeHost w)).data = envs
  induction envs with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,List.sum_cons,List.length_cons] at *; omega

end SP1Clean.Export.WriteObservationAssembly
