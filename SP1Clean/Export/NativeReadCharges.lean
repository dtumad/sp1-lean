import SP1Clean.Export.NativeExecutionEndpoint
import SP1Clean.Soundness.SparseResourceAccounting

/-! # Total read work from the authenticated native dispatch inventory

Each physical WRITE contributes the natural value of its own incoming x12. Every other
event contributes zero. This includes ignored descriptors, zero-length requests and
overlapping reads at different cuts.
-/

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Machine Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU
  HostHintReadLocal WriteSourceRegistry WriteEffects WriteAllocation

private abbrev F := ZMod SP1Prime
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

private theorem write_charge {policy : HostPolicy} {program : Target.GuestProgram} {before after : ExecutionState}
    {call : CoreSyscallEvent} {length : BitVec 64} (step : ExecutionStep policy program before (.syscall call) after)
    (code : call.rawCode = SyscallKind.write.code) (x12 : before.sail.get_reg? 12 = some length) :
    before.eventResources policy (.syscall call) .readBytes = length.toNat := by
  cases step with
  | syscall success =>
    obtain ⟨pc,run,_,_,ran,_,_,rfl⟩ := HostState.step_observations success
    exact (show _ = run.readByteCount (.ofSail before.sail) by
      simp only [ExecutionState.eventResources,HostState.eventResources,ran,HostState.executionResources]).trans
      (HostExecution.readByteCount_write (SyscallKind.code_injective code) x12)

private theorem other_charge {policy : HostPolicy} {program : Target.GuestProgram} {before after : ExecutionState}
    {call : CoreSyscallEvent} (step : ExecutionStep policy program before (.syscall call) after)
    (code : call.rawCode ≠ SyscallKind.write.code) :
    before.eventResources policy (.syscall call) .readBytes = 0 := by
  cases step with
  | syscall success =>
    obtain ⟨pc,run,_,_,ran,_,_,rfl⟩ := HostState.step_observations success
    have different : run.kind ≠ .write := fun same => code (congrArg SyscallKind.code same)
    have empty : run.readSpans? (.ofSail before.sail) = some [] := by
      cases selected : run.kind <;> simp_all [HostExecution.readSpans?]
    simp only [ExecutionState.eventResources,HostState.eventResources,ran,HostState.executionResources,
      HostExecution.readByteCount,empty,Option.getD_some,List.map_nil,List.sum_nil]

/-- Total requested bytes on precisely the physically active dispatcher rows. -/
def physicalReadBytes (w : EnsembleWitness (native image source target)) : ℕ :=
  ((physicalDispatches (observed w)).map (fun d => d.request.header.length.toNat)).sum

/-- The same full CPU/Sail replay values every active dispatch header exactly once. -/
theorem NativeRealizedExecution.readBytes {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch F)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} {last : ExecutionState} {store : Store}
    (execution : NativeRealizedExecution w valid c paths last) (writes : SailWrites w valid c ds paths position)
    (tape : ObservedWriteTape w store ds) (replay : RealizedMemoryReplay w paths)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (authentic : ReceiptsAuthentic w paths) :
    executionResources (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) source.realize c.events .readBytes =
      physicalReadBytes w := by
  let stamp (d : Dispatch F) := c.timeline.stepOf (Address.toNat d.request.header.clock)
  let charge (d : Dispatch F) := d.request.header.length.toNat
  let meter (n : ℕ) := executionResources (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid)
    source.realize (c.events.take n) .readBytes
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
    rw [show meter (i.val + 1) = meter i.val + _ from cumulative_at_succ execution.path (seen i) atCut step .readBytes rfl]
    congr 1
    have pre : PrefixSteps c valid i.val := fun j early => execution.grounded j (early.trans i.isLt)
    have physical := tape.exhaustive.mem_iff.mp (List.getElem_mem k.isLt)
    obtain ⟨state,bytes,before,_,x12,_⟩ := replay.sail_write_buffer (native_replay_inputs w checked fit raw)
      (native_dispatch_read_coverage w checked fit raw) authentic c valid physical (writes.atCall k) pre
    obtain rfl := Option.some.inj (before.symm.trans atCut)
    obtain ⟨_,row,ordered,code,_⟩ := writes.atCall k
    change c.ordered[i.val] = _ at ordered
    rw [ordered] at step ⊢
    obtain ⟨_,span,hs,header⟩ := (native_dispatch_headers w checked fit raw).2 _ physical
    have length := hs.2.1
    rw [header] at length
    refine (write_charge step ?_ x12).trans (Word.toBitVec64_toNat length)
    change Word.toBitVec64 (HostCallChip.message row).code = _
    rw [code]
    decide
  have gap (n : ℕ) (hn : n < c.ordered.length) (missing : ∀ d ∈ ds, stamp d ≠ n) : meter (n+1) = meter n := by
    let i : Fin c.ordered.length := ⟨n,hn⟩
    obtain ⟨current,next,atCut,step⟩ := execution.path.step_at (seen i)
    rw [show meter (n + 1) = meter n + _ from cumulative_at_succ execution.path (seen i) atCut step .readBytes rfl]
    apply Nat.add_eq_left.mpr
    have member := c.exhaustive.mem_iff.mp (List.getElem_mem i.isLt)
    cases rowEq : c.ordered[i.val] with
    | instruction row => rfl
    | halt row =>
      rw [rowEq] at step member
      apply other_charge step
      change Word.toBitVec64 row.x5_memory.prev_value ≠ SyscallKind.write.code
      rw [(native_halt_inputs valid (native_replay_inputs w checked fit raw) member).code]
      decide
    | syscall row =>
      rw [rowEq] at step
      apply other_charge step
      intro yes
      obtain ⟨k,eq,_⟩ := (writes.covers i).mp ⟨row,rowEq,yes⟩
      exact missing _ (List.getElem_mem k.isLt) ((ranked k).trans (congrArg Fin.val eq))
  have total := Walk.sum_charges stamp charge ds c.ordered.length meter sorted inside rfl active gap
  have covered : c.events.length ≤ c.ordered.length := by simp only [ExecutionCarrier.events,List.length_map,le_refl]
  simpa only [meter,charge,physicalReadBytes,List.take_of_length_le covered] using total.trans ((tape.exhaustive.map charge).sum_eq)

end SP1Clean.Export.WriteObservationAssembly
