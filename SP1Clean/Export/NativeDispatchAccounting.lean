module

public import SP1Clean.Export.NativeExecutionEndpoint
import SP1Clean.Soundness.SparseResourceAccounting
public import SP1Clean.Semantics.Host.HostReplay
import SP1ToMathlib.MultisetWalk.Charges

/-! # Cumulative work supported on the genuine WRITE dispatcher inventory

A single sparse sum identifies any additive semantic resource on the CPU carrier with
its per-dispatch work, once the observations at a WRITE and the zero work at all other
steps have been established.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Machine Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU
  HostHintReadLocal WriteSourceRegistry WriteEffects WriteAllocation

variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- Sum the work at every physical WRITE exactly once along the same realized execution. -/
theorem NativeRealizedExecution.dispatch_sum {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)}
    {ds : List (Dispatch SP1Field)} {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length}
    {last : ExecutionState} {store : Store} (execution : NativeRealizedExecution w valid c paths last)
    (writes : SailWrites w valid c ds paths position) (tape : ObservedWriteTape w store ds)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (kind : ResourceKind) (additive : kind.cumulative = true) (charge : Dispatch SP1Field → ℕ)
    (atWrite : ∀ (k : Fin ds.length) {current next : ExecutionState}, c.pairedTrajectory valid (position k).val = some current →
      ExecutionStep (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) current c.ordered[(position k).val].event next →
      current.eventResources (FormalModel.Shard.policy SP1Prime image) c.ordered[(position k).val].event kind = charge ds[k.val])
    (other : ∀ {current next : ExecutionState} {event : ExecutionEvent},
      ExecutionStep (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) current event next →
      HostFrameSafe event →
      current.eventResources (FormalModel.Shard.policy SP1Prime image) event kind = 0) :
    executionResources (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) source.realize c.events kind =
      ((physicalDispatches (observed w)).map charge).sum := by
  let stamp (d : Dispatch SP1Field) := c.timeline.stepOf (Address.toNat d.request.header.clock)
  let meter (n : ℕ) := executionResources (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid)
    source.realize (c.events.take n) kind
  have ranked (k : Fin ds.length) : stamp ds[k.val] = (position k).val := by
    change c.timeline.stepOf _ = _
    rw [← (writes.atCall k).1]
    exact c.timeline.stepOf_eq le_rfl (c.timeline.start_lt_of_lt (Nat.lt_succ_self _))
  have sorted : ds.Pairwise (fun a b => stamp a < stamp b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj early
    rw [ranked ⟨i,hi⟩,ranked ⟨j,hj⟩]
    exact writes.increasing (show (⟨i,hi⟩ : Fin ds.length) < ⟨j,hj⟩ from early)
  have inside d (m : d ∈ ds) : stamp d < c.ordered.length := by
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp m
    exact (ranked ⟨n,hn⟩).symm ▸ (position ⟨n,hn⟩).isLt
  have seen (i : Fin c.ordered.length) : c.events[i.val]? = some c.ordered[i.val].event := by
    simp only [ExecutionCarrier.events,List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some]
  have active d (m : d ∈ ds) : meter (stamp d + 1) = meter (stamp d) + charge d := by
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp m
    let k : Fin ds.length := ⟨n,hn⟩
    rw [ranked k]
    let i := position k
    obtain ⟨current,next,atCut,step⟩ := execution.path.step_at (seen i)
    rw [show meter (i.val + 1) = meter i.val + _ from cumulative_at_succ execution.path (seen i) atCut step kind additive]
    exact congrArg (meter i.val + ·) (atWrite k atCut step)
  have gap (n : ℕ) (hn : n < c.ordered.length) (missing : ∀ d ∈ ds, stamp d ≠ n) : meter (n+1) = meter n := by
    let i : Fin c.ordered.length := ⟨n,hn⟩
    obtain ⟨current,next,atCut,step⟩ := execution.path.step_at (seen i)
    rw [show meter (n + 1) = meter n + _ from cumulative_at_succ execution.path (seen i) atCut step kind additive]
    apply Nat.add_eq_left.mpr
    have member := c.exhaustive.mem_iff.mp (List.getElem_mem i.isLt)
    apply other step
    cases rowEq : c.ordered[i.val] with
    | instruction row => trivial
    | halt row =>
      rw [rowEq] at member
      change Word.toBitVec64 row.x5_memory.prev_value ≠ SyscallKind.write.code
      rw [(native_halt_inputs valid (native_replay_inputs w checked fit raw) member).code]
      decide
    | syscall row =>
      intro yes
      obtain ⟨k,eq,_⟩ := (writes.covers i).mp ⟨row,rowEq,yes⟩
      exact missing _ (List.getElem_mem k.isLt) ((ranked k).trans (congrArg Fin.val eq))
  have zero : meter 0 = 0 := by cases kind <;> rfl
  have total := Multiset.Walk.sum_charges stamp charge ds c.ordered.length meter sorted inside zero active gap
  have covered : c.events.length ≤ c.ordered.length := by simp only [ExecutionCarrier.events,List.length_map,le_refl]
  simpa only [meter,List.take_of_length_le covered] using total.trans ((tape.exhaustive.map charge).sum_eq)

end SP1Clean.Export.WriteObservationAssembly
