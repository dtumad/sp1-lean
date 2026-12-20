module

public import SP1Clean.Export.NativeQueueSynchronization
public import SP1Clean.Soundness.HostHintReadExecutionPath

/-! # Reconstructing a mixed Sail/host execution from the raw native witness

The physical CPU permutation determines the event tape. Its path starts at the realized
incoming snapshot. At every cut the physical Memory histories return that exact state's
guest words. The outgoing PC, clock, live Memory frontier, and remaining hints are exposed
separately from equality of the complete outgoing snapshot.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding
  HostHintReadCPU HostHintReadLocal WriteSourceRegistry HostHintQueue WriteEffects WriteAllocation

variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- Every ordinary CPU occurrence on the native tape has its complete Sail chip effect and
its authenticated permission, including the memory address window for stores. -/
theorem native_ordinary_steps {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)}
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (grounded : PrefixSteps c valid c.ordered.length) : c.OrdinarySteps valid := by
  intro n current next row atRow prefixReplay ran
  obtain ⟨bound, atRow⟩ := List.getElem?_eq_some_iff.mp atRow
  let i : Fin c.ordered.length := ⟨n, bound⟩
  have inputs := grounded.cpu_inputs i i.isLt
  change c.ordered[i.val] = .instruction row at atRow
  simp only [atRow] at inputs
  obtain ⟨actual, _, step, effect⟩ := native_instruction_step valid c checked fit raw i atRow prefixReplay inputs.1
    (fun mp mem => inputs.2 mp (List.mem_append_left _ mem))
  obtain rfl := Option.some.inj (step.replay.symm.trans ran)
  exact ⟨step, effect, native_instruction_authorization checked fit raw (c.exhaustive.mem_iff.mp (atRow ▸ List.getElem_mem i.isLt))⟩

private theorem path_of_grounding {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)}
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (grounded : PrefixSteps c valid c.ordered.length) {final : ExecutionState}
    (reached : c.pairedTrajectory valid c.events.length = some final) :
    ExecutionPath (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) source.realize c.events final := by
  apply ExecutionPath.of_replay (by simpa only [GroundingCarrier.pairedTrajectory,
    ExecutionCarrier.pairedTrajectory, executionTrajectory, List.take_length, FormalModel.Shard.policy] using reached)
  intro n current next event atEvent prefixReplay ran
  simp only [ExecutionCarrier.events, List.getElem?_map] at atEvent
  obtain ⟨row, atRow, rfl⟩ := Option.map_eq_some_iff.mp atEvent
  cases row with
  | syscall row | halt row => exact (replayHost?_eq_some_iff _ _ _ _ _).mp ran
  | instruction row =>
    exact (native_ordinary_steps checked fit raw grounded atRow prefixReplay ran).1

/-- One normally retiring mixed path on the exact original physical CPU tape, together
with its guest words at every cut and its authenticated outgoing State, Memory and queue. -/
structure NativeRealizedExecution (w : EnsembleWitness (native image source target)) (valid : image.Valid)
    (c : GroundingCarrier (cpuBoundary w)) (paths : MemoryPaths) (final : ExecutionState) : Prop where
  /-- Every ordinary retirement and every host call runs from the realized incoming snapshot. -/
  path : ExecutionPath (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) source.realize c.events final
  /-- All original rows meet the local inductive State and Memory step contract. -/
  grounded : PrefixSteps c valid c.ordered.length
  /-- The final replayed State clock agrees with the public outgoing State clock. -/
  clock : final.clock = StateMsg.timeNat (finalBoundaryStateMessage (cpuBoundary w).publicInput)
  /-- The final replayed Sail PC agrees with the public outgoing State PC. -/
  pc : final.sail.regs.get? LeanRV64D.Register.PC = some (StateMsg.pcBits (finalBoundaryStateMessage (cpuBoundary w).publicInput))
  /-- The remaining semantic hint queue is precisely the outgoing snapshot's list. -/
  hints : final.host.io.hints = target.host.io.hints
  /-- Read-only observations at every actual CPU cut use the words held by the same replay. -/
  cuts : ∀ n ≤ c.ordered.length, ∃ current, c.pairedTrajectory valid n = some current ∧
    ∀ loc, loc.busAddress < 2^48 → paths.wordAt source loc (c.timeline.start n) = locContent current.sail loc
  /-- Every original positive Memory frontier is realized by the final Sail state. -/
  frontier : ∀ loc msg, LocalCore.memoryFinalFrontier (cpuCore w) loc = some msg →
    locContent final.sail loc = some msg.value.toBitVec64

/-- Synchronizing the CPU and queue at their physical cuts yields the mixed execution
for any authenticated interpretation of the observed WRITE inputs on these same paths. -/
theorem SailWrites.realized_execution {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)}
    {ds : List (Dispatch SP1Field)} {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length}
    (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {store : Store} (stored : PersistentQueue w store) (tape : ObservedWriteTape w store ds)
    (replay : RealizedMemoryReplay w paths) (readInputs : ∀ d ∈ ds, RealizedWriteInput paths image source target store d) :
    ∃ final, NativeRealizedExecution w valid c paths final := by
  obtain ⟨grounded, state, frontier, queue⟩ := writes.grounded checked fit raw stored tape readInputs
  have inputs := native_replay_inputs w checked fit raw
  obtain ⟨final, reached, clock, pc⟩ := c.final_replay_of_timeline valid (native_timeline_events inputs c) state
  refine ⟨final, path_of_grounding checked fit raw grounded reached, grounded, clock, pc, queue final ?_, ?_, ?_⟩
  · simpa only [ExecutionCarrier.events, List.length_map] using reached
  · intro n within
    exact replay.reached_prefix inputs c valid within (fun i early => grounded i (lt_of_lt_of_le early within))
  · intro loc msg last
    have value := frontier loc msg last
    have present : c.trajectory valid c.events.length = some final.sail := congrArg (Option.map ExecutionState.sail) reached
    rw [← c.finalClock, ← c.events_length] at value
    exact (localValueAt_stepStart_iff present).mp value

/-- Local constraints, exact interaction-count fit and raw balance of the complete native
assembly recover one exhaustive mixed execution, its physical WRITE transcript and its
unique immutable queue store. All positions, paths, image validity and the final state are derived. -/
theorem native_realized_execution (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w) :
    ∃! store, PersistentQueue w store ∧ ∃ (valid : image.Valid) (c : GroundingCarrier (cpuBoundary w))
      (ds : List (Dispatch SP1Field)) (paths : MemoryPaths) (position : Fin ds.length → Fin c.ordered.length) (final : ExecutionState),
      NativeRealizedExecution w valid c paths final ∧ ObservedWriteTape w store ds ∧ RealizedMemoryReplay w paths ∧
      SailWrites w valid c ds paths position ∧
      let streams := WriteStreams.fromEndpoints source.host target.host
      paths.output? image source .stdout ds = some streams.stdout ∧ paths.output? image source .stderr ds = some streams.stderr ∧
        paths.output? image source .publicValues ds = some streams.publicOutput := by
  obtain ⟨store, ⟨stored, valid, c, ds, paths, position, tape, replay, writes, streams⟩, unique⟩ :=
    native_sail_write_order w checked fit raw
  have observed := (replay.receipts checked fit raw).read_input (native_dispatch_read_coverage w checked fit raw.effects) tape
  obtain ⟨final,execution⟩ := writes.realized_execution checked fit raw.effects stored tape replay observed
  refine ⟨store,⟨stored,valid,c,ds,paths,position,final,execution,tape,replay,writes,streams⟩,?_⟩
  rintro other ⟨sameStore, v, carrier, events, history, positions, _, _, sameTape, interpreted, calls, output⟩
  exact unique other ⟨sameStore, v, carrier, events, history, positions, sameTape, interpreted, calls, output⟩

end SP1Clean.Export.WriteObservationAssembly
