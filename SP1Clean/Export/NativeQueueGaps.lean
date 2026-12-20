module

public import SP1Clean.Export.NativeQueueTransitions
import SP1Clean.Semantics.Host.QueueReplay

/-! # Queue preservation at every physical CPU position between queue updates -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU HostHintReadLocal WriteSourceRegistry HostHintQueue WriteEffects WriteAllocation
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- Full CPU payload agreement fixes the natural timestamp on the physical HINT edge. -/
theorem QueueMatches.time {c : GroundingCarrier (cpuBoundary w)} {i : Fin c.ordered.length}
    {row : SyscallInstrsChip.Inputs SP1Field} (atRow : c.ordered[i.val] = .syscall row)
    {q : HostQueueOrder.Row (p := SP1Prime)} (matched : QueueMatches w row q) :
    c.timeline.start i.val = HostQueueOrder.time (HostQueueOrder.edge q).2 := by
  have time := native_carrier_clock (w := w) c i
  change StateMsg.timeNat (c.ordered[i.val].edge _).1 = c.timeline.start i.val at time
  rw [atRow] at time
  exact time.symm.trans ((congrArg (fun m : HostCallChip.Message SP1Field => clkNat m.clk_high m.clk_low) matched.2).trans
    (HostQueueCPUOrder.call_time q))

private theorem no_ticket_at {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)} {store : Store}
    (tape : ObservedWriteTape w store ds) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (i : Fin c.ordered.length) (gap : ∀ op ∈ queueOperations (observed w), HostQueueOrder.time (queueEdge op).2 ≠ c.timeline.start i.val)
    (d : Dispatch SP1Field) (md : d ∈ ds) (atCpu : DispatchAt c i d) : d.flags.direct + d.flags.hook ≠ 1 := by
  intro allocates
  have issued := (physical_dispatch_valid w checked fit raw d (tape.exhaustive.mem_iff.mp md)).2 allocates
  obtain ⟨o,live,same⟩ := List.mem_map.mp ((native_allocation_tickets w checked fit raw).1.mem_iff.mp
    (List.mem_map_of_mem (f := fun d : Dispatch SP1Field => d.ticket d.flags) issued))
  have valid := allocation_header_valid _ ((observed_constraints w).mp checked) o live
  have equal : o.timestamp.address = d.request.header.clock := valid.2.2.1.symm.trans (congrArg QueueTicket.clock same)
  exact gap (.inr o) (List.mem_append_right _ (List.mem_map_of_mem live))
    ((o.timestamp.time valid.2.1).symm.trans ((congrArg Address.toNat equal).trans atCpu.1.symm))

private theorem gap_write {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) {store : Store}
    (tape : ObservedWriteTape w store ds) {limit : ℕ} (previous : PrefixSteps c valid limit)
    (k : Fin ds.length) (early : (position k).val < limit)
    (gap : ∀ op ∈ queueOperations (observed w), HostQueueOrder.time (queueEdge op).2 ≠ c.timeline.start (position k).val)
    {state : State SP1Field} (before : QueueStateAt store c valid (position k).val state) :
    QueueStateAt store c valid ((position k).val+1) state := by
  let d := ds[k.val]
  have md : d ∈ ds := List.getElem_mem k.isLt
  have dv := (physical_dispatch_valid w checked fit raw d (tape.exhaustive.mem_iff.mp md)).1
  have flags := dv.route_flags (tape.origin d md).1
  have noAlloc := no_ticket_at tape checked fit raw (position k) gap d md (writes.atCall k)
  have inputs := previous.cpu_inputs (position k) early
  obtain ⟨current,bytes,next,here,there,_,effect,_,_⟩ :=
    writes.cpu_step (native_replay_inputs w checked fit raw) k (fun j h => previous j (lt_trans h early)) inputs.1 inputs.2
  intro actual done
  have reached := before current here
  obtain rfl := Option.some.inj (done.symm.trans there)
  change d.route.Effect current.host bytes actual.host at effect
  cases route : d.route with
  | hint | hook =>
    rw [flags,route] at noAlloc
    simp [routeFlags,DispatchFlags.hook] at noAlloc
  | stdout | stderr | publicValues | ignored =>
    rw [route] at effect
    rw [effect]
    exact reached

/-- A CPU step with no matched physical queue operation preserves its complete incoming
list. All possible allocating WRITEs and HINT_READ rows are excluded via the genuine ledgers. -/
theorem SailWrites.queue_gap {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) {store : Store}
    (tape : ObservedWriteTape w store ds) {limit : ℕ} (previous : PrefixSteps c valid limit) (i : Fin c.ordered.length) (early : i.val < limit)
    (gap : ∀ op ∈ queueOperations (observed w), HostQueueOrder.time (queueEdge op).2 ≠ c.timeline.start i.val)
    (state : State SP1Field) (before : QueueStateAt store c valid i.val state) : QueueStateAt store c valid (i.val+1) state := by
  by_cases write : ∃ row, c.ordered[i.val] = .syscall row ∧ (HostCallChip.message row).code.toBitVec64 = SyscallKind.write.code
  · obtain ⟨k,rfl,_⟩ := (writes.covers i).mp write
    exact gap_write writes checked fit raw tape previous k early gap before
  have member := c.exhaustive.mem_iff.mp (List.getElem_mem i.isLt)
  intro next done
  obtain ⟨current,paired,success⟩ := paired_predecessor i done
  have same := replayStep?_hints_unchanged (source := current) (target := next) (event := c.ordered[i.val].event) (by
    intro call eq
    cases atRow : c.ordered[i.val] with
    | instruction row => rw [atRow] at eq; cases eq
    | halt row =>
      rw [atRow] at eq member
      have inputs := native_halt_inputs valid (native_replay_inputs w checked fit raw) member
      cases eq
      change Word.toBitVec64 row.x5_memory.prev_value ≠ SyscallKind.write.code ∧
        Word.toBitVec64 row.x5_memory.prev_value ≠ SyscallKind.hintRead.code
      rw [inputs.code]; decide
    | syscall row =>
      rw [atRow] at eq member
      cases eq
      have nw (yes : (HostCallChip.message row).code.toBitVec64 = SyscallKind.write.code) := write ⟨row,atRow,yes⟩
      refine ⟨nw,?_⟩
      rcases native_control_or_queue checked fit raw member nw with ⟨q,matched⟩ | control
      · exact (gap (.inl q) (List.mem_append_left _ (List.mem_map_of_mem (f := Sum.inl) matched.1)) (matched.time atRow).symm).elim
      · exact control.1) success
  rw [same]
  exact before current paired

end SP1Clean.Export.WriteObservationAssembly
