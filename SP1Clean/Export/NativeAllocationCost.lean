module

public import SP1Clean.Export.NativeDispatchAccounting
public import SP1Clean.Export.WriteAllocationCharges
import SP1Clean.Semantics.Resources.HostReceiptResources
import Mathlib.Tactic.IntervalCases
import SP1Clean.Export.WriteAllocationBudget

/-! # Exact allocation work of the recovered eight-call CPU tape

A direct WRITE adds one immutable queue node, a hook adds exactly its authenticated
returned buffers, and all other retirements charge zero. Matching dispatcher tickets
to allocator walks identifies this semantic sum with the actual sealed frontier.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Machine Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU
  HostHintReadLocal WriteSourceRegistry WriteEffects WriteAllocation

attribute [local instance 2000] FiniteField.instDecidableEq
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

private theorem write_allocations {policy : HostPolicy} {program : Semantics.GuestProgram} {current next : ExecutionState}
    {call : CoreSyscallEvent} (step : ExecutionStep policy program current (.syscall call) next)
    (code : call.rawCode = SyscallKind.write.code) :
    current.eventResources policy (.syscall call) .allocatedHints = next.host.io.hints.length - current.host.io.hints.length := by
  cases step with
  | syscall ran =>
    obtain ⟨pc,execution,_,_,success,rfl,_,rfl⟩ := HostState.step_observations ran
    have kind := SyscallKind.code_injective code
    simp [ExecutionState.eventResources,HostState.eventResources,success,HostState.executionResources,HostState.hintEvent,
      kind,HintQueue.Event.allocations]

private theorem direct_count (t : QueueTicket SP1Field) (yes : t.direct = 1) : allocationTicketCount t = 1 := by
  simp only [allocationTicketCount,yes,sub_self,zero_mul,add_zero]
  exact (show Address.toNat (#v[1,0,0] : fields 3 SP1Field) = 1 by decide)

private theorem hook_count (d : Dispatch SP1Field) (direct : d.flags.direct = 0) (hook : d.flags.hook = 1) :
    allocationTicketCount (d.ticket d.flags) = Address.toNat d.returned := by
  unfold allocationTicketCount
  apply congrArg Address.toNat
  apply Vector.ext
  intro i hi
  interval_cases i <;> simp [Dispatch.ticket,direct,hook,threeLimbs,circuit_norm]

private def allocationCharge (route : WriteRoute) (returned : ℕ) : ℕ :=
  match route with
  | .hint => 1
  | .hook _ => returned
  | _ => 0

private theorem charge_route (d : Dispatch SP1Field) (route : WriteRoute) (flags : d.flags = routeFlags route) :
    dispatchAllocations d = allocationCharge route (Address.toNat d.returned) := by
  unfold dispatchAllocations
  cases route with
  | hint => exact (by
      rw [ite_eq_left (by simp [flags,routeFlags,DispatchFlags.hook])]
      exact direct_count _ (by change d.flags.direct = 1; rw [flags]; rfl))
  | hook fd => exact (by
      rw [ite_eq_left (by simp [flags,routeFlags,DispatchFlags.hook])]
      exact hook_count d (by simp [flags,routeFlags]) (by simp [flags,routeFlags,DispatchFlags.hook]))
  | stdout | stderr | publicValues | ignored => exact (by
      rw [ite_eq_right (by simp [flags,routeFlags,DispatchFlags.hook])]
      rfl)

private theorem effect_allocations (route : WriteRoute) {prior next : HostState} {bytes : Bytes}
    (effect : route.Effect prior bytes next) (returned : ℕ)
    (hook : ∀ fd, route = .hook fd → ∀ hints rest, prior.replies = ⟨⟨fd,bytes⟩,hints⟩ :: rest → hints.length = returned) :
    next.io.hints.length - prior.io.hints.length = allocationCharge route returned := by
  cases route with
  | hint | stdout | stderr | publicValues | ignored =>
    simp only [WriteRoute.Effect] at effect
    simp [effect,allocationCharge]
  | hook fd =>
    obtain ⟨hints,rest,head,after⟩ := effect
    rw [after,List.length_append,Nat.add_sub_cancel_right]
    exact hook fd rfl hints rest head

private theorem cpu_allocations {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)}
    {d : Dispatch SP1Field} {i : Fin c.ordered.length} (issued : DispatchAt c i d) {current next : ExecutionState}
    (step : ExecutionStep (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) current c.ordered[i.val].event next) :
    current.eventResources (FormalModel.Shard.policy SP1Prime image) c.ordered[i.val].event .allocatedHints =
      next.host.io.hints.length - current.host.io.hints.length := by
  obtain ⟨_,row,ordered,code,_⟩ := issued
  rw [ordered] at step ⊢
  apply write_allocations step
  change Word.toBitVec64 (HostCallChip.message row).code = _
  rw [code]
  decide

private theorem hook_gate {flags : DispatchFlags SP1Field} {fd : BitVec 32} (shape : flags = routeFlags (.hook fd)) :
    flags.hook = 1 ∧ flags.direct + flags.hook = 1 := by
  subst flags
  simp [routeFlags,DispatchFlags.hook]

private theorem write_delta {store : Store} {ds : List (Dispatch SP1Field)} {d : Dispatch SP1Field} (tape : ObservedWriteTape w store ds)
    (live : d ∈ ds) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {prior next : HostState} {bytes : Bytes} (remaining : prior.replies = source.host.replies.drop (Address.toNat d.previous.replies))
    (effect : d.route.Effect prior bytes next) :
    next.io.hints.length - prior.io.hints.length = dispatchAllocations d := by
  obtain ⟨dv,allocates⟩ := physical_dispatch_valid w checked fit raw d (tape.exhaustive.mem_iff.mp live)
  have flags := dv.route_flags (tape.origin d live).1
  rw [charge_route d d.route flags]
  apply effect_allocations d.route effect
  intro fd route hints rest head
  obtain ⟨hook,gate⟩ := hook_gate (flags.trans (congrArg routeFlags route))
  obtain ⟨reply,found,length,_⟩ := native_hook_reply w checked fit raw d (allocates gate) hook
  exact (congrArg List.length (returned_hints_at_cursor tape.endpoints found remaining head)).symm.trans length

private theorem allocation_at_call {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} {last : ExecutionState} {store : Store}
    (execution : NativeRealizedExecution w valid c paths last) (writes : SailWrites w valid c ds paths position)
    (tape : ObservedWriteTape w store ds) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (k : Fin ds.length) {current : ExecutionState} (atCut : c.pairedTrajectory valid (position k).val = some current) :
    current.eventResources (FormalModel.Shard.policy SP1Prime image) c.ordered[(position k).val].event .allocatedHints =
      dispatchAllocations ds[k.val] := by
  let i := position k
  have pre : PrefixSteps c valid i.val := fun j early => execution.grounded j (early.trans i.isLt)
  have inputs := execution.grounded.cpu_inputs i i.isLt
  obtain ⟨prior,bytes,actual,before,_,_,effect,step,_⟩ :=
    writes.cpu_step (native_replay_inputs w checked fit raw) k pre inputs.1 inputs.2
  obtain ⟨other,_,_,same,remaining,_⟩ := writes.execute k pre
  have left : current = prior := Option.some.inj (atCut.symm.trans before)
  have right : other = prior := Option.some.inj (same.symm.trans before)
  exact left ▸ (cpu_allocations (writes.atCall k) step).trans
    (write_delta tape (List.getElem_mem k.isLt) checked fit raw (right ▸ remaining) effect)

/-- On one realized CPU execution, the semantic number of allocated hints is exactly
the active physical node count, including retired nodes and hooks returning zero buffers. -/
theorem NativeRealizedExecution.allocatedHints {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} {last : ExecutionState} {store : Store}
    (execution : NativeRealizedExecution w valid c paths last) (writes : SailWrites w valid c ds paths position)
    (tape : ObservedWriteTape w store ds) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    executionResources (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) source.realize c.events .allocatedHints =
      (allocationInputs (observed w)).2.length := by
  apply Eq.trans _ (native_dispatch_allocation_count w checked fit raw)
  apply execution.dispatch_sum writes tape checked fit raw .allocatedHints rfl dispatchAllocations
  · intro k current next atCut _
    exact allocation_at_call execution writes tape checked fit raw k atCut
  · intro current next event step safe
    obtain ⟨_,_,_,cost,_⟩ := HostReceiptProfile.step_cost step safe
    exact cost

/-- The private seal of this same execution records its complete natural allocation
frontier, including each immutable node that was allocated and then consumed. -/
theorem NativeRealizedExecution.allocation_frontier {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} {last : ExecutionState} {store : Store}
    (execution : NativeRealizedExecution w valid c paths last) (writes : SailWrites w valid c ds paths position)
    (tape : ObservedWriteTape w store ds) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    Address.toNat (finalQueue (observed w)).allocated = source.host.io.hints.length +
      executionResources (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) source.realize c.events .allocatedHints :=
  (native_sealed_allocation_count w checked fit raw).trans
    (congrArg (source.host.io.hints.length + ·) (execution.allocatedHints writes tape checked fit raw).symm)

end SP1Clean.Export.WriteObservationAssembly
