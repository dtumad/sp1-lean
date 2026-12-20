module

public import SP1Clean.Export.NativeExecutionPath
import SP1Clean.Soundness.HostHintReadFinalSnapshot

/-! # Native endpoint PC, clock, and the complete bounded Memory observation -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness HostHintReadCPU WriteSourceRegistry
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- Exact raw balance funds the original verifier-private Sail boundary check on the same public header. -/
theorem native_sail_boundary (w : EnsembleWitness (native image source target))
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    SailBoundary.Spec source target (cpuBoundary w).publicInput := by
  let old := supervisor (observed w)
  let memory := HostObserved.baseWitness old
  rw [show (cpuBoundary w).publicInput = old.publicInput from (HostFinalMemory.baseWitness_publicInput memory).trans (HostObserved.baseWitness_publicInput old)]
  apply HostObserved.target_spec_of_assertion old
  exact prior_assertion_balance w fit raw _ (List.mem_append_right _ (List.mem_singleton_self _)) rfl

/-- The replay reaches precisely the PC and clock of the supplied target. -/
theorem NativeRealizedExecution.target_state {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)}
    {paths : MemoryPaths} {last : ExecutionState} (execution : NativeRealizedExecution w valid c paths last)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    last.clock = target.clock ∧ last.sail.regs.get? LeanRV64D.Register.PC = some target.pc := by
  have boundary := native_sail_boundary w fit raw
  exact ⟨execution.clock.trans (SailBoundary.TargetFor.clock boundary.ranges.1 boundary.2.1),
    execution.pc.trans (congrArg some (SailBoundary.TargetFor.pc boundary.ranges.2 boundary.2.1))⟩

/-- Every bounded register/RAM location at the outgoing cut uses its physical final word, or
its realized incoming word when its entire per-location physical history is empty. -/
theorem NativeRealizedExecution.final_memory {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)}
    {paths : MemoryPaths} {last : ExecutionState} (execution : NativeRealizedExecution w valid c paths last)
    (replay : RealizedMemoryReplay w paths) (loc : MemLoc) (small : loc.busAddress < 2^48) :
    locContent last.sail loc = ((LocalCore.memoryFinalFrontier (cpuCore w) loc).map (fun m => m.value.toBitVec64)).or
      (locContent source.sail.realize loc) := by
  cases endpoint : LocalCore.memoryFinalFrontier (cpuCore w) loc with
  | some msg => exact execution.frontier loc msg endpoint
  | none =>
    obtain ⟨_, _, all⟩ := replay
    rcases (all loc).2.1 with ⟨_, _, empty⟩ | ⟨_, msg, _, found, _⟩
    · obtain ⟨actual, atEnd, same⟩ := execution.cuts _ le_rfl
      have reached : c.pairedTrajectory valid c.ordered.length = some last := by
        change executionTrajectory _ _ _ c.events c.ordered.length = _
        rw [executionTrajectory_after _ _ _ _ _ (by simp only [NativeCore.ExecutionCarrier.events, List.length_map, le_refl])]
        exact execution.path.replay
      obtain rfl := Option.some.inj (atEnd.symm.trans reached)
      have value := (same loc small).symm
      simpa only [MemoryPaths.wordAt, empty, List.map_nil, TraceGen.MemoryHistoryAccess.heldAt, Option.map_id',
        Option.map_none, Option.none_or] using value
    · change LocalCore.memoryFinalFrontier (cpuCore w) loc = some msg at found
      rw [endpoint] at found
      contradiction

end SP1Clean.Export.WriteObservationAssembly
