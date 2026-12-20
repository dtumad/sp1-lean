module

import SP1Clean.Export.NativeExecutionEndpoint
public import SP1Clean.Export.NativeDispatchAccounting

/-! # Total read work from the authenticated native dispatch inventory

Each physical WRITE contributes the natural value of its own incoming x12. Every other
event contributes zero. This includes ignored descriptors, zero-length requests and
overlapping reads at different cuts.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Machine Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU
  HostHintReadLocal WriteSourceRegistry WriteEffects WriteAllocation

variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

private theorem write_charge {policy : HostPolicy} {program : Semantics.GuestProgram} {before after : ExecutionState}
    {call : CoreSyscallEvent} {length : BitVec 64} (step : ExecutionStep policy program before (.syscall call) after)
    (code : call.rawCode = SyscallKind.write.code) (x12 : before.sail.get_reg? 12 = some length) :
    before.eventResources policy (.syscall call) .readBytes = length.toNat := by
  cases step with
  | syscall success =>
    obtain ⟨pc,run,_,_,ran,_,_,rfl⟩ := HostState.step_observations success
    exact (show _ = run.readByteCount (.ofSail before.sail) by
      simp only [ExecutionState.eventResources,HostState.eventResources,ran,HostState.executionResources]).trans
      (HostExecution.readByteCount_write (SyscallKind.code_injective code) x12)

private theorem other_charge {policy : HostPolicy} {program : Semantics.GuestProgram} {before after : ExecutionState}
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
@[expose] def physicalReadBytes (w : EnsembleWitness (native image source target)) : ℕ :=
  ((physicalDispatches (observed w)).map (fun d => d.request.header.length.toNat)).sum

/-- The same full CPU/Sail replay values every active dispatch header exactly once. -/
theorem NativeRealizedExecution.readBytes {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} {last : ExecutionState} {store : Store}
    (execution : NativeRealizedExecution w valid c paths last) (writes : SailWrites w valid c ds paths position)
    (tape : ObservedWriteTape w store ds) (replay : RealizedMemoryReplay w paths)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (authentic : ReceiptsAuthentic w paths) :
    executionResources (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) source.realize c.events .readBytes =
      physicalReadBytes w := by
  apply execution.dispatch_sum writes tape checked fit raw .readBytes rfl (fun d => d.request.header.length.toNat)
  · intro k current next atCut step
    let i := position k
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
  · intro current next event step other
    cases event with
    | ordinary => rfl
    | syscall call => exact other_charge step other

end SP1Clean.Export.WriteObservationAssembly
