module

public import SP1Clean.Export.WriteCpuReplay

/-! # Ordered Host and Sail grounding on the complete native CPU carrier -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore TimedGrounding HostHintReadCPU WriteSourceRegistry
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
variable {w : EnsembleWitness (assembly image source target final)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views LocalCore.tables HostLocalCore.tables

/-- The single-row proof interface receives exactly the earlier grounded prefix. It
returns the step and frame for the genuine physical event at the next CPU index. -/
@[expose] def CpuAdvance (c : GroundingCarrier (cpuBoundary w)) (valid : image.Valid) : Prop :=
  ∀ i : Fin c.ordered.length, PrefixSteps c valid i.val →
    let row := eventFacts (cpuBoundary w).data (cpuWords w) c.ordered[i.val]
    LocalStepFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline row ∧
      FrameFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline row

private theorem step_start (tl : Timeline) (n : Nat) : tl.stepOf (tl.start n) = n :=
  tl.stepOf_eq le_rfl (tl.start_lt_of_lt (Nat.lt_succ_self _))

private theorem incoming_state (h : ReplayInputs w) (c : GroundingCarrier (cpuBoundary w)) (valid : image.Valid) :
    LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline (initialBoundaryStateMessage (cpuBoundary w).publicInput) := by
  have same : (cpuCore w).publicInput = (cpuBoundary w).publicInput := HostHintQueueBoundary.SourceWitness.localPublicInput (cpuBoundary w)
  have encoded := LocalCore.source_state_encoding_of_checks (cpuCore w) h.cpu.sourceChecks
  rw [same] at encoded
  have initial := LocalCore.initialStateTruth_of_checks valid (cpuCore w) h.cpu.sourceChecks _ _ (c.trajectory_zero valid)
    (c.timeline_start.trans encoded.1)
  rw [same] at initial
  exact initial

private theorem incoming_memory (h : ReplayInputs w) (c : GroundingCarrier (cpuBoundary w)) (valid : image.Valid) :
    LiveOK (c.trajectory valid) source.sail.realize c.timeline (StateMsg.timeNat (initialBoundaryStateMessage (cpuBoundary w).publicInput))
      (LocalCore.memoryInitialFrontier (cpuCore w)) := by
  have checked := HostLocalCore.localWitness_constraints _ (HostHintQueueBoundary.projected_constraints _
    (HostFinalMemory.baseWitness_constraints _ (HostObserved.baseWitness_constraints _ h.checked)))
  have authentic (ch) (m : ch ∈ SnapshotMemoryEnsemble.membershipChannels source.sail.memorySnapshot) :
      (cpuCore w).BalancedChannel ch :=
    Eq.mpr (congrArg BalancedInteractions (WriteSourceRegistry.core_membership_ledger _ ch m))
      (h.boundaries ch (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
  have genesis := LocalCore.memoryInitialFrontier_liveOK_of_channels (cpuCore w) checked h.cpu.sourceChecks h.cpu.byte
    authentic _ c.timeline (c.trajectory_zero valid)
  rw [c.timeline_start] at genesis
  exact genesis

/-- A pointwise next-event derivation suffices to ground the entire witness. All earlier
grounded rows used by that derivation are obtained by induction from the accepted source
and physical ledgers. Both terminal State truth and the actual final Memory words follow. -/
theorem native_cpu_induction (h : ReplayInputs w) (c : GroundingCarrier (cpuBoundary w)) (valid : image.Valid)
    (advance : CpuAdvance c valid) :
    PrefixSteps c valid c.ordered.length ∧
    LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline (finalBoundaryStateMessage (cpuBoundary w).publicInput) ∧
    ∀ loc msg, LocalCore.memoryFinalFrontier (cpuCore w) loc = some msg →
      LocalValueAt (c.trajectory valid) source.sail.realize c.timeline loc
        (StateMsg.timeNat (finalBoundaryStateMessage (cpuBoundary w).publicInput)) msg.value := by
  let inv := fun s : StateMsg SP1Field => PrefixSteps c valid (c.timeline.stepOf (StateMsg.timeNat s))
  let prog := image.toGuestProgram valid
  let traj := c.trajectory valid
  have len : c.rows.length = c.ordered.length := c.aligned.length_eq.trans (List.length_map _)
  have next (row : RowFacts SP1Prime) (m : row ∈ c.rows) (prior : inv row.statePull) :
      LocalStepFact prog traj source.sail.realize c.timeline row ∧ FrameFact prog traj source.sail.realize c.timeline row ∧
        (Grounded prog traj source.sail.realize c.timeline row → inv row.statePush) := by
    obtain ⟨j,bound,eq⟩ := List.mem_iff_getElem.mp m
    let i : Fin c.ordered.length := ⟨j,len ▸ bound⟩
    have aligned := c.aligned.get bound (by simpa only [List.length_map] using i.isLt)
    simp only [List.get_eq_getElem,List.getElem_map,eq] at aligned
    have clock := rowTimeline_pullTime_of_getElem? c.stateWalk (fun r mr => (c.rowOK r mr).timeGap) (List.getElem?_eq_getElem bound)
    change StateMsg.timeNat c.rows[j].statePull = c.timeline.start j at clock
    rw [eq] at clock
    have done := c.timeStep row m j clock
    change PrefixSteps c valid (c.timeline.stepOf (StateMsg.timeNat row.statePull)) at prior
    rw [clock,step_start] at prior
    have sem := advance i prior
    have step := aligned.stepFact sem.1
    have frame := aligned.frameFact sem.2
    refine ⟨step,frame,fun grounded => ?_⟩
    change PrefixSteps c valid (c.timeline.stepOf (StateMsg.timeNat row.statePush))
    rw [done,step_start]
    intro k before
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with past | same
    · exact prior k past
    · have atRow : c.rows[k.val] = row := by simpa only [same] using eq
      rw [atRow]
      exact ⟨grounded,step,frame⟩
  let first := initialBoundaryStateMessage (cpuBoundary w).publicInput
  let last := finalBoundaryStateMessage (cpuBoundary w).publicInput
  have beginInv : inv first := by
    change PrefixSteps c valid (c.timeline.stepOf (StateMsg.timeNat first))
    rw [← c.timeline_start,step_start]
    exact fun i empty => (Nat.not_lt_zero i.val empty).elim
  obtain ⟨finished,_,state,frontier⟩ := walk_with_invariant prog traj source.sail.realize c.timeline (StateMsg.timeNat first) last
    c.final inv c.rows.length c.rows first (LocalCore.memoryInitialFrontier (cpuCore w)) rfl next c.rowOK c.timeStep
    beginInv (incoming_state h c valid) (incoming_memory h c valid) c.stateBalance c.memoryBalance
  change PrefixSteps c valid (c.timeline.stepOf (StateMsg.timeNat last)) at finished
  rw [← c.finalClock,step_start,len] at finished
  refine ⟨finished,state,?_⟩
  intro loc msg present
  obtain ⟨prior,earlier,_,value,_⟩ := c.finalRewrite loc msg present
  exact value ▸ (frontier loc prior earlier).2.2.1

/-- The raw Memory replay equals the realized Sail state at every cut once each of the
actual eight-way CPU cases discharges its local advancing rule. All prefix-state witnesses
and each intermediate grounding invariant are produced internally. -/
theorem RealizedMemoryReplay.all_sail_cuts {paths : MemoryPaths} (replay : RealizedMemoryReplay w paths)
    (h : ReplayInputs w) (c : GroundingCarrier (cpuBoundary w)) (valid : image.Valid) (advance : CpuAdvance c valid) :
    ∀ n ≤ c.ordered.length, ∃ current, c.pairedTrajectory valid n = some current ∧
      ∀ loc, loc.busAddress < 2^48 → paths.wordAt source loc (c.timeline.start n) = locContent current.sail loc := by
  have full := (native_cpu_induction h c valid advance).1
  exact fun _ within => replay.reached_prefix h c valid within (fun i before => full i (before.trans_le within))

end SP1Clean.Export.WriteObservationAssembly
