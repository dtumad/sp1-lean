import SP1Clean.Export.NativeHintResources
import SP1Clean.Soundness.HintWordChargePartition
import SP1Clean.Soundness.HostQueueCPUReplay
import SP1Clean.Semantics.Resources.HintReadDemand

/-! # HINT_READ word charges on an accepted eight-handler witness

The physical HostCall permutation gives the read headers their original decoded x11 lengths.
Together with the exact cursor inventory this accounts for all padded transfers, even in
segments that include allocating WRITEs.
-/

namespace SP1Clean.Export.WriteObservationAssembly

open Circuit Air.Flat Channels Semantics Soundness NativeCore HostHintReadCPU HostHintReadLocal WriteSourceRegistry
private abbrev F := ZMod SP1Prime
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

private def readLength (stamp : ℕ × HintQueue.Event) : Option ℕ :=
  match stamp.2 with
  | .read n => some n
  | _ => none

private theorem cpu_length (data : ProverData F) (r : ExecutionRow SP1Prime) :
    (HostQueueCPUReplay.stampedCPU data r).bind readLength = HintReadDemand.length? r.event := by
  unfold HostQueueCPUReplay.stampedCPU
  cases r.event with
  | ordinary => rfl
  | syscall call =>
    simp only [queueEvent?, queueCallEvent?, HintReadDemand.length?]
    by_cases len : call.rawCode = SyscallKind.hintLength.code
    · simp [len, SyscallKind.code, readLength]
    · rw [ite_eq_right len]
      by_cases read : call.rawCode = SyscallKind.hintRead.code <;> simp [read, readLength]

private theorem header_lengths (first : Table F) (rest : List (Table F)) :
    ((HostQueueOrder.activeRows (first :: rest)).filterMap (fun r => readLength (HostQueueCPUOrder.eventTime r, HostQueueHistory.event r))) =
      (HostHintReadCoverage.activeEnvs first first.data).map (fun env => Word.toNat (HostHintReadCoverage.input env).call.arg2) := by
  rcases rest with _ | ⟨t, _ | ⟨u, rest⟩⟩ <;>
    simp [HostQueueOrder.activeRows, TransitionView.readIndexedActiveRows,TransitionView.readIndexedRows,
      HostQueueOrder.indices, HostQueueOrder.view, HostQueueOrder.readView, HostHintReadCoverage.activeEnvs,
      List.filter_map,List.filterMap_map,List.map_map,Table.environment,Function.comp_def,readLength,HostQueueHistory.event]
  all_goals
    apply congrArg (List.map _)
    apply List.filter_congr
    intro row _
    exact congrArg (@decide _) (Subsingleton.elim _ _)

/-- All and only the real CPU HINT_READ lengths reach the original physical read headers. -/
theorem native_hint_lengths (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (funded : ExternalSourcesOpen w)
    (h : ReplayInputs w) (c : GroundingCarrier (cpuBoundary w)) :
    (c.events.filterMap HintReadDemand.length?).Perm
      ((HostHintReadCoverage.activeEnvs (handlerTable (nativeHost w)) (handlerTable (nativeHost w)).data).map
        fun env => Word.toNat (HostHintReadCoverage.input env).call.arg2) := by
  let host := nativeHost w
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
  have all := (cpu.trans (signed.trans observedCalls)).filterMap readLength
  rw [List.filterMap_filterMap, List.filterMap_map] at all
  simp only [Function.comp_def,cpu_length] at all
  change (c.ordered.map ExecutionRow.event |>.filterMap _).Perm _
  rw [List.filterMap_map]
  exact all.trans (List.Perm.of_eq (header_lengths (handlerTable host) _))

/-- Actual enabled transfer occurrences equal the padded word count decoded from the CPU
tape, for every exhaustive chronological carrier on this accepted observer. -/
theorem native_hint_words (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (funded : ExternalSourcesOpen w)
    (h : ReplayInputs w) (c : GroundingCarrier (cpuBoundary w)) :
    (cpuWords w).length = HintReadDemand.continuing (c.events.filterMap HintReadDemand.length?) +
      (c.events.filterMap HintReadDemand.length?).length := by
  let host := nativeHost w
  have localOK := HostHintQueueBoundary.projected_constraints _ (HostFinalMemory.baseWitness_constraints _
    (HostObserved.baseWitness_constraints _ h.checked))
  obtain ⟨store,stored⟩ := native_persistent_queue w checked fit funded
  have unique := HostLocalCore.hostCalls_clocks_nodup_of_orderingChannels host localOK h.cpu
  have full := ((native_cpu_calls w checked fit funded).map HostCallLedger.clock).nodup_iff.mp unique
  rw [List.map_append] at full
  have clocks : ((HostHintReadCoverage.activeEnvs (handlerTable host) (handlerTable host).data).map HostHintReadPartition.callClock).Nodup := by
    apply HostHintReadHandoff.callClock_nodup_of_receiver
    exact ReceiverView.tableMessages_keys_nodup _ _ (HostLocalHandoff.receiverTables_aligned host) _ (List.nodup_append.mp full).1 0 (by decide)
  have guarantees (ch : RawChannel F) (valid : ∀ last, (WriteSourceRegistry.raw (supervisor (observed w)) (.host (.word last))).ChannelGuarantees ch) :
      ∀ table ∈ wordTables host, table.ChannelGuarantees ch := by
    intro table member
    obtain ⟨last,rfl⟩ := word_table_eq (supervisor (observed w)) member
    exact valid last
  have cursor : host.BalancedChannel HintReadWordChip.stateChannel.toRaw := by
    change BalancedInteractions ((hostWitness (supervisor (observed w))).interactionsWith _)
    exact Eq.mpr (congrArg BalancedInteractions (host_protocol_ledger (supervisor (observed w)) _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) h.cursor
  have count := HostHintReadPartition.word_charge_partition (handlerTable host) (handlerTable_component host)
    (localOK _ (handlerTable_mem host)) (native_host_queue_specs checked fit funded stored _ (List.mem_cons_self ..))
    (wordTables host) (wordTables_aligned host)
    (word_steps_of_guarantees host localOK (guarantees _ h.bytes) (guarantees _ h.words)) clocks
    (cursor_balanced_of_balancedChannel host (GroundingResources.sourceInterface (p := SP1Prime) source.host.io.hints
      (FinalMemoryChecks.checkTables target.sail.memorySnapshot)) cursor)
  have lengths := native_hint_lengths checked fit funded h c
  refine count.trans ?_
  simp only [HintReadDemand.continuing, lengths.length_eq, (lengths.map (· / 8)).sum_eq, List.map_map, Function.comp_def, List.length_map]
  change (List.map (fun e => Word.toNat (HostHintReadCoverage.input e).call.arg2 / 8 + 1) _).sum =
    (List.map (fun e => Word.toNat (HostHintReadCoverage.input e).call.arg2 / 8) _).sum + _
  generalize HostHintReadCoverage.activeEnvs (handlerTable (nativeHost w)) (handlerTable (nativeHost w)).data = envs
  induction envs with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,List.sum_cons,List.length_cons] at *; omega

end SP1Clean.Export.WriteObservationAssembly
