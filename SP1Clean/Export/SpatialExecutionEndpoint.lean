import SP1Clean.Export.SpatialWriteExecution
import SP1Clean.Export.NativeExecutionEndpoint

/-! # The complete endpoints of spatial CPU and host replay

The ordered physical WRITE dispatchers and their shared read interpretation drive the
ordinary, host and queue induction. The finalizer and public tables determine the
entire outgoing Sail snapshot, clock and host state on that same CPU walk.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness WriteObservationAssembly

variable (ctx : InstalledAssembly.Context)

/-- The accepted witness and any authentic interpretation of its physical read receipts
on one realized history determine a full execution at the supplied endpoints. -/
theorem execution_endpoint_of_receipts (w : EnsembleWitness (withCumulativeResources ctx))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp)
    (paths : MemoryPaths) (replay : RealizedMemoryReplay (hostObserver ctx w) paths)
    (authentic : ReceiptsAuthentic (hostObserver ctx w) paths) :
    ∃! store, RealizedObservation (hostObserver ctx w) store := by
  obtain ⟨ok,room,internal⟩ := host_observer_funded ctx w checked fit raw
  obtain ⟨coverage,_,_,storeUnique⟩ := observed_write_tape ctx w checked fit raw
  obtain ⟨store,⟨stored,valid,c,ds,position,tape,writes,outputs⟩,_⟩ :=
    write_execution_of_receipts ctx w checked fit raw paths replay authentic
  obtain ⟨last,execution⟩ := writes.realized_execution ok room internal stored tape replay (authentic.read_input coverage tape)
  have identified := execution.target_eq writes stored tape replay ok room internal outputs
  refine ⟨store,⟨stored,valid,c,ds,paths,position,identified ▸ execution,tape,replay,writes,outputs⟩,?_⟩
  rintro other ⟨stored',_,_,rows,_,_,_,tape',_⟩
  exact (storeUnique other ⟨stored',rows,tape'⟩).trans (storeUnique store ⟨stored,ds,tape⟩).symm

end SP1Clean.Export.NativeShard.SpatialReads
