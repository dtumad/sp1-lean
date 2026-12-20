module

public import SP1Clean.Export.NativeHostStreams
import SP1Clean.Export.NativeTerminalEndpoint

/-! # A native mixed execution between the two supplied full SP1 snapshots

The signed ledger of the installed native observation assembly determines the complete
chronological CPU carrier. Its Sail execution and all eight supported host calls realize both
supplied snapshots, including all guest memory, output streams, queues and commitment banks.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Semantics Semantics.HintQueue Soundness NativeCore HostHintReadCPU HostHintReadLocal
  WriteSourceRegistry WriteEffects WriteAllocation

variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

private theorem host_eq {a b : HostState}
    (hints : a.io.hints = b.io.hints) (banks : ∀ d, a.bank d = b.bank d) (exitCode : a.exitCode = b.exitCode)
    (streams : a.stdout = b.stdout ∧ a.stderr = b.stderr ∧ a.io.publicOutput = b.io.publicOutput ∧
      a.replies = b.replies ∧ a.requests = b.requests) : a = b := by
  obtain ⟨out, err, publicBytes, replies, requests⟩ := streams
  have committed := banks false
  have deferred := banks true
  obtain ⟨⟨_, _⟩, _, _, _, _, _, _, _⟩ := a
  obtain ⟨⟨_, _⟩, _, _, _, _, _, _, _⟩ := b
  simp only [HostState.mk.injEq,HostIO.mk.injEq]
  exact ⟨⟨hints,publicBytes⟩,replies,committed,deferred,requests,out,err,exitCode⟩

private theorem state_eq {state : ExecutionState} (sail : state.sail = target.sail.realize)
    (host : state.host = target.host) (clock : state.clock = target.clock) : state = target.realize := by
  cases state
  change ExecutionState.mk _ _ _ = ExecutionState.mk _ _ _
  simp only [ExecutionState.mk.injEq]
  exact ⟨sail,host,clock⟩

/-- The real replay's final state equals the supplied target in every Sail and host field. -/
theorem NativeRealizedExecution.target_eq {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} {last : ExecutionState} {store : Store}
    (execution : NativeRealizedExecution w valid c paths last) (writes : SailWrites w valid c ds paths position)
    (stored : PersistentQueue w store) (tape : ObservedWriteTape w store ds) (replay : RealizedMemoryReplay w paths)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (output : let s := WriteStreams.fromEndpoints source.host target.host
      paths.output? image source .stdout ds = some s.stdout ∧ paths.output? image source .stderr ds = some s.stderr ∧
      paths.output? image source .publicValues ds = some s.publicOutput) : last = target.realize :=
  state_eq (execution.target_sail replay checked fit raw)
    (host_eq execution.hints (execution.target_bank checked fit raw stored) (execution.target_exit checked fit raw stored)
      (execution.target_streams writes tape checked fit raw output)) (execution.target_state fit raw).1

/-- The persistent queue store and the complete endpoint-realizing physical observation tape. -/
@[expose] def RealizedObservation (w : EnsembleWitness (native image source target)) (store : Store) : Prop :=
  PersistentQueue w store ∧ ∃ (valid : image.Valid) (c : GroundingCarrier (cpuBoundary w))
      (ds : List (Dispatch SP1Field)) (paths : MemoryPaths) (position : Fin ds.length → Fin c.ordered.length),
      NativeRealizedExecution w valid c paths target.realize ∧ ObservedWriteTape w store ds ∧ RealizedMemoryReplay w paths ∧
      SailWrites w valid c ds paths position ∧
      let s := WriteStreams.fromEndpoints source.host target.host
      paths.output? image source .stdout ds = some s.stdout ∧ paths.output? image source .stderr ds = some s.stderr ∧
        paths.output? image source .publicValues ds = some s.publicOutput

/-- Local constraints, raw count fit and balance imply the full source-to-target replay
contract on the exhaustive physical CPU permutation, with a unique persistent queue store,
physical WRITE positions, and the same read histories at every CPU cut. -/
theorem native_execution_endpoint_of_open (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w) :
    ∃! store, RealizedObservation w store := by
  obtain ⟨store, ⟨stored, valid, c, ds, paths, position, last, execution, tape, replay, writes, output⟩, unique⟩ :=
    native_realized_execution w checked fit raw
  have identified := execution.target_eq writes stored tape replay checked fit raw.effects output
  refine ⟨store, ⟨stored,valid,c,ds,paths,position,identified ▸ execution,tape,replay,writes,output⟩,?_⟩
  rintro other ⟨stored',v,carrier,dispatches,history,positions,actual,observed,reads,atWrites,streams⟩
  exact unique other ⟨stored',v,carrier,dispatches,history,positions,target.realize,actual,observed,reads,atWrites,streams⟩

/-- Raw acceptance of a standalone native observer yields the same unique realized observation. -/
theorem native_execution_endpoint (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) : ∃! store, RealizedObservation w store :=
  native_execution_endpoint_of_open w checked fit (.of_balanced raw)

/-- Raw soundness of the installed native observer: both supplied snapshots lie on one
normally retiring Sail/host path carrying exactly the original physical CPU events. -/
theorem native_execution_path (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    ∃ (valid : image.Valid) (c : GroundingCarrier (cpuBoundary w)),
      ExecutionPath (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) source.realize c.events target.realize := by
  obtain ⟨_, ⟨_,valid,c,_,_,_,execution,_⟩,_⟩ := native_execution_endpoint w checked fit raw
  exact ⟨valid,c,execution.path⟩

end SP1Clean.Export.WriteObservationAssembly
