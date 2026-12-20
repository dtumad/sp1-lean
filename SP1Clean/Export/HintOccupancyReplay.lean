module

public import SP1Clean.Export.NativeExecutionPath
public import SP1Clean.Semantics.Resources.HintQueuePeaks

/-! # The two live resource peaks of the actual CPU and host replay

An accepted queue walk has a represented head at every CPU cut, including the
gaps between host events. Thus one persistent store bounds both resource peaks on
the original paired event tape.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Semantics Semantics.HintQueue Soundness Machine FormalModel.Shard HostHintReadCPU WriteEffects
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}

theorem NativeRealizedExecution.live_peaks {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} {final : ExecutionState}
    (run : NativeRealizedExecution w valid c paths final) (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {store : Store} (stored : PersistentQueue w store) (tape : ObservedWriteTape w store ds)
    (readInputs : ∀ d ∈ ds, RealizedWriteInput paths image source target store d) {limits : ResourceLimits} (bounds : StoreFits limits store) :
    executionResources (policy SP1Prime image) image.program source.realize c.events .liveHints ≤ limits.liveHints ∧
    executionResources (policy SP1Prime image) image.program source.realize c.events .liveHintBytes ≤ limits.liveHintBytes := by
  rw [image.program_eq valid]
  apply execution_le_of_cuts run.path
  intro i within current reached
  have heads := (writes.queue_at_cuts checked fit raw stored tape readInputs c.ordered.length le_rfl run.grounded).2.2
  obtain ⟨state,represented⟩ := heads i (by simpa only [NativeCore.ExecutionCarrier.events,List.length_map] using within)
  exact bounds _ _ (represented current reached)

end SP1Clean.Export.WriteObservationAssembly
