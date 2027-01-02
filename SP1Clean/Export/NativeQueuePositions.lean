module

public import SP1Clean.Export.NativeControlGrounding
import SP1Clean.Export.NativeWriteCallCoverage

/-! # Positions of all physical queue operations on the same chronological CPU replay -/

public section

namespace SP1Clean.Export.WriteObservationAssembly
open Clean.Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore HostHintReadCPU HostHintReadLocal WriteSourceRegistry WriteEffects WriteAllocation
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- The complete payload and natural timestamp at a physical queue transition identify its
original CPU event. An allocation must also carry that chronological dispatcher's exact ticket. -/
@[expose] def QueueAt (c : GroundingCarrier (cpuBoundary w)) (ds : List (Dispatch SP1Field))
    (i : Fin c.ordered.length) (op : QueueOperation) : Prop :=
  c.timeline.start i.val = HostQueueOrder.time (queueEdge op).2 ∧
    match op with
    | .inl q => ∃ row, c.ordered[i.val] = .syscall row ∧ QueueMatches w row q
    | .inr header => ∃ d ∈ ds, DispatchAt c i d ∧ header.ticket = d.ticket d.flags

private theorem hint_at (c : GroundingCarrier (cpuBoundary w)) (ds : List (Dispatch SP1Field))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (q : HostQueueOrder.Row (p := SP1Prime)) (mq : q ∈ hintHandlerRows (observed w)) : ∃ i, QueueAt c ds i (.inl q) := by
  let host := nativeHost w
  let call := HostQueueCPUOrder.call q
  have handler : call ∈ HostLocalHandoff.calls host :=
    (HostQueueCallProjection.calls_split (includeVerify := true) host).mem_iff.mpr
      (List.mem_append_left _ (List.mem_map_of_mem (f := HostQueueCPUOrder.call) mq))
  have cpu := (native_cpu_calls w checked fit raw).mem_iff.mpr (List.mem_append_left _ handler)
  obtain ⟨env, active, same⟩ := List.mem_map.mp cpu
  let input := HostCallLedger.input env
  have live : ExecutionRow.syscall input ∈ LocalCore.executionRows (cpuCore w) := by
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨input,?_,rfl⟩
    have physical := List.mem_map_of_mem (f := HostCallLedger.input) active
    rw [HostLocalCore.hostCallTable_projection host] at physical
    exact physical
  obtain ⟨n,hn,eq⟩ := List.mem_iff_getElem.mp (c.exhaustive.mem_iff.mpr live)
  let i : Fin c.ordered.length := ⟨n,hn⟩
  have time := native_carrier_clock c i
  change StateMsg.timeNat (c.ordered[n].edge _).1 = c.timeline.start n at time
  rw [eq] at time
  have stamp := congrArg (fun m : HostCallChip.Message SP1Field => clkNat m.clk_high m.clk_low) same
  exact ⟨i,time.symm.trans (stamp.trans (HostQueueCPUOrder.call_time q)),input,eq,mq,same⟩

private theorem open_at (c : GroundingCarrier (cpuBoundary w)) {store : Store} {ds : List (Dispatch SP1Field)}
    (tape : ObservedWriteTape w store ds) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {o : Open SP1Field} (mo : o ∈ (allocationInputs (observed w)).1) : ∃ i, QueueAt c ds i (.inr o) := by
  have tickets := (native_allocation_tickets w checked fit raw).1
  obtain ⟨d,md,ticket⟩ := List.mem_map.mp (tickets.mem_iff.mpr (List.mem_map_of_mem (f := Open.ticket) mo))
  have seen := tape.exhaustive.mem_iff.mpr (allocating_dispatch_active w checked fit raw d md)
  obtain ⟨k,hk,same⟩ := List.mem_iff_getElem.mp seen
  obtain ⟨position,_,attached⟩ := tape.cpu_positions c
  let i : Fin ds.length := ⟨k,hk⟩
  have bind : DispatchAt c (position i) d := same ▸ (attached i).1
  have valid := allocation_header_valid _ ((observed_constraints w).mp checked) o mo
  have stamp : d.request.header.clock = o.timestamp.address := (congrArg QueueTicket.clock ticket).trans valid.2.2.1
  exact ⟨position i,bind.1.trans ((congrArg Address.toNat stamp).trans (o.timestamp.time valid.2.1)),d,seen,bind,ticket.symm⟩

/-- The whole physical queue walk is an ordered subsequence of this CPU trace. Both public
boundaries are retained, including the empty walk, and each actual handler or allocation
belongs to exactly one CPU position. -/
theorem ObservedWriteTape.queue_positions {store : Store} {ds : List (Dispatch SP1Field)} (tape : ObservedWriteTape w store ds)
    (c : GroundingCarrier (cpuBoundary w)) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    ∃ (ops : List QueueOperation) (position : Fin ops.length → Fin c.ordered.length),
      ops.Perm (queueOperations (observed w)) ∧
      Multiset.Walk.IsWalk queueEdge (SP1Clean.HostHintQueueBoundary.initial source.host.io.hints) (finalQueue (observed w)) ops ∧
      StrictMono position ∧ ∀ k, QueueAt c ds (position k) ops[k.val] ∧ ∀ j, QueueAt c ds j ops[k.val] → j = position k := by
  obtain ⟨ops, allOps, walk, times⟩ := native_ordered_queue w checked fit raw
  have each (op) (m : op ∈ ops) : ∃ i, QueueAt c ds i op := by
    rcases List.mem_append.mp (allOps.mem_iff.mp m) with handler | header
    · obtain ⟨q,live,rfl⟩ := List.mem_map.mp handler
      exact hint_at c ds checked fit raw q live
    · obtain ⟨o,live,rfl⟩ := List.mem_map.mp header
      exact open_at c tape checked fit raw live
  choose position atCpu using fun k : Fin ops.length => each ops[k.val] (List.getElem_mem k.isLt)
  refine ⟨ops,position,allOps,walk,?_,fun k => ⟨atCpu k,fun j other => Fin.ext (c.timeline.strictMono_start.injective (other.1.trans (atCpu k).1.symm))⟩⟩
  intro i j lt
  have ordered := List.pairwise_iff_getElem.mp times i.val j.val (by simp) (by simp) lt
  simp only [List.getElem_map] at ordered
  by_contra wrong
  have reverse := c.timeline.strictMono_start.monotone (show (position j).val ≤ (position i).val from le_of_not_gt wrong)
  rw [(atCpu i).1,(atCpu j).1] at reverse
  exact (Nat.not_lt_of_ge reverse) ordered

end SP1Clean.Export.WriteObservationAssembly
