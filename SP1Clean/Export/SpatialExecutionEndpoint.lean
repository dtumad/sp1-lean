module

public import SP1Clean.Export.SpatialWriteExecution
import SP1Clean.Export.SpatialReadAuthentication
public import SP1Clean.Export.NativeExecutionEndpoint

/-! # The complete endpoints of spatial CPU and host replay

The ordered physical WRITE dispatchers and their shared read interpretation drive the
ordinary, host and queue induction. The finalizer and public tables determine the
entire outgoing Sail snapshot, clock and host state on that same CPU walk.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness WriteObservationAssembly

variable (ctx : InstalledAssembly.Context)

/-- A raw accepting witness realizes the complete supplied Sail and host endpoints on
the physical CPU walk. Both temporal and spatial reads use its one Memory history. -/
theorem execution_endpoint (w : EnsembleWitness (withCumulativeResources ctx))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    ∃! store, RealizedObservation (hostObserver ctx w) store := by
  obtain ⟨_,paths,replay⟩ := cpu_memory_replay ctx w checked fit raw
  have authentic := authentic_receipts ctx w checked fit raw replay
  obtain ⟨ok,room,internal⟩ := host_observer_funded ctx w checked fit raw
  obtain ⟨coverage,_,_,storeUnique⟩ := observed_write_tape ctx w checked fit raw
  obtain ⟨store,⟨stored,valid,c,ds,position,tape,writes,outputs⟩,_⟩ :=
    write_execution_of_receipts ctx w checked fit raw paths replay authentic
  obtain ⟨last,execution⟩ := writes.realized_execution ok room internal stored tape replay (authentic.read_input coverage tape)
  have identified := execution.target_eq writes stored tape replay ok room internal outputs
  refine ⟨store,⟨stored,valid,c,ds,paths,position,identified ▸ execution,tape,replay,writes,outputs⟩,?_⟩
  rintro other ⟨stored',_,_,rows,_,_,_,tape',_⟩
  exact (storeUnique other ⟨stored',rows,tape'⟩).trans (storeUnique store ⟨stored,ds,tape⟩).symm

/-- An accepted spatial shard executes the committed image between the literal
source and target states, including the full host effects of all eight call kinds. -/
theorem execution_path_of_statement {header : SP1PublicIO (ZMod SP1Prime)} {heights : List ℕ}
    (accepted : (withCumulativeResources ctx).Statement .logUp header heights) :
    ∃ events, ExecutionPath (FormalModel.Shard.policy SP1Prime ctx.image) ctx.image.program
      ctx.source.realize events ctx.target.realize := by
  obtain ⟨size,w,_,shape,checked,raw⟩ := accepted
  obtain ⟨_,⟨_,valid,c,_,_,_,run,_⟩,_⟩ :=
    execution_endpoint ctx w checked (w.interactionsFit_of_heights (shape ▸ size)) raw
  exact ⟨c.events,by simpa only [ctx.image.program_eq valid] using run.path⟩

end SP1Clean.Export.NativeShard.SpatialReads
