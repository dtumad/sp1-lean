module

import SP1Clean.Export.SpatialExecutionEndpoint
import SP1Clean.Export.NativeAllocationCost
public import SP1Clean.Export.HintOccupancyReplay
import SP1Clean.Export.SpatialPublicChecks
public import SP1Clean.Export.SpatialResourceSoundness
import SP1Clean.Export.SpatialReadAuthentication

/-! # The complete release execution recovered from spatial acceptance

The original immutable declarations and both public checks remain on the same physical
ledger as the replay. They bind its event tape to the supplied header, full endpoints
and release-specific encoding. The dispatcher measures read bytes on exactly that tape.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard HostHintReadCPU WriteObservationAssembly WriteProbe

variable (ctx : InstalledAssembly.Context)

private theorem declaration_paid (w : EnsembleWitness (withCumulativeResources ctx))
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    (declarationsOf (projectNative ctx w)).BalancedChannel CommitmentDeclaration.channel.toRaw := by
  let native := projectNative ctx w
  have registered : CommitmentDeclaration.channel.toRaw ∈ (withDeclarations ctx).channels := declarations_registered ctx
  have old : CommitmentDeclaration.channel.toRaw ∈ (NativeShard.assembly ctx).channels := List.mem_append_left _ (List.mem_append_left _ registered)
  have physical := (declarations_ledger ctx native CommitmentDeclaration.channel.toRaw registered).trans
    (projectNative_ledger ctx w CommitmentDeclaration.channel.toRaw old (ne_of_apply_ne RawChannel.name (by decide)))
  exact Eq.mpr (congrArg BalancedInteractions physical) (w.balancedChannels_of_balanced fit raw CommitmentDeclaration.channel.toRaw (endpoint_registered ctx old))

/-- The particular replay's resource peaks follow from the live occupancy of the physical
observer store. Stronger verifiers can supply those bounds on the same witness. -/
@[expose] def ReplayedHintPeaks (w : EnsembleWitness (withCumulativeResources ctx)) (events : List ExecutionEvent) : Prop :=
  (∀ store, PersistentQueue (hostObserver ctx w) store → HintQueue.StoreFits ctx.limits store) →
    executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .liveHints ≤ ctx.limits.liveHints ∧
    executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .liveHintBytes ≤ ctx.limits.liveHintBytes

/-- Raw acceptance of one physical spatial witness recovers the actual CPU tape, all
eight host call kinds, both complete endpoints, its exact dispatcher read cost, and the allocation frontier of that same execution. -/
theorem execution_frontier (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    ∃ c : GroundingCarrier (cpuBoundary (hostObserver ctx w)), ExecutionFacts ctx w.publicInput c.events ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize c.events .readBytes =
        physicalReadBytes (hostObserver ctx w) ∧
      Address.toNat (finalQueue (observed (hostObserver ctx w))).allocated = ctx.source.host.io.hints.length +
        executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize c.events .allocatedHints ∧
      ReplayedHintPeaks ctx w c.events := by
  let native := projectNative ctx w
  let dec := declarationsOf native
  let resource := ResourceBoundary.checker (p := SP1Prime) ctx.limits ctx.source ctx.target
  let commitment := CommitmentBoundary.checker (p := SP1Prime) ctx.commitments
  have decOK : dec.Constraints := (commitment.project_constraints (resource.project native)).mp
    ((resource.project_constraints native).mp (projectNative_constraints ctx w checked))
  have decFit : dec.InteractionsFit .logUp := (CommitmentBoundary.checker ctx.commitments).project_fit
    ((ResourceBoundary.checker ctx.limits ctx.source ctx.target).project_fit (projectNative_fit ctx w fit))
  have pub (k : StatementCheck) : k.Spec ctx w.publicInput :=
    (k.ledger_iff ctx w).mp ⟨fit _ (k.registered ctx),raw _ (k.registered ctx)⟩
  obtain ⟨ok,room,internal⟩ := host_observer_funded ctx w checked fit raw
  obtain ⟨store,⟨stored,v,c,_,history,_,run,tape,replay,writes,_⟩,_⟩ := execution_endpoint ctx w checked fit raw
  have head : dec.publicInput = w.publicInput := (commitment.project_publicInput (resource.project native)).trans
    ((resource.project_publicInput native).trans (projectNative_header ctx w))
  have facts := facts_of_realized (w := dec) run stored head decOK decFit internal
    (declaration_paid ctx w fit raw) (pub .commitment) (pub .resources)
  have reads := run.readBytes writes tape replay ok room internal (authentic_receipts ctx w checked fit raw replay)
  have frontier := run.allocation_frontier writes tape ok room internal
  refine ⟨c,facts,by simpa only [ctx.image.program_eq v] using reads,by simpa only [ctx.image.program_eq v] using frontier,?_⟩
  intro bounds
  exact run.live_peaks writes ok room internal stored tape
    ((authentic_receipts ctx w checked fit raw replay).read_input (observed_write_tape ctx w checked fit raw).1 tape) (bounds store stored)

/-- Raw acceptance of one physical spatial witness recovers the actual CPU tape, all
eight host call kinds, both complete endpoints, and its exact dispatcher read cost. -/
theorem execution_facts (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    ∃ c : GroundingCarrier (cpuBoundary (hostObserver ctx w)), ExecutionFacts ctx w.publicInput c.events ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize c.events .readBytes =
        physicalReadBytes (hostObserver ctx w) := by
  obtain ⟨c,facts,reads,_⟩ := execution_frontier ctx w checked fit raw
  exact ⟨c,facts,reads⟩

/-- An accepted spatial shard binds its canonical header and complete endpoints to a
single event tape satisfying the public event and cumulative read-byte ceilings. -/
theorem soundness {header : SP1PublicIO SP1Field} {heights : List ℕ}
    (accepted : (withCumulativeResources ctx).Statement .logUp header heights) :
    ∃ events, ExecutionFacts ctx header events ∧ events.length ≤ ctx.limits.events ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .readBytes ≤ ctx.limits.readBytes := by
  obtain ⟨size,w,input,shape,checked,raw⟩ := accepted
  have fit := w.interactionsFit_of_heights (shape ▸ size)
  obtain ⟨c,facts,readCost⟩ := execution_facts ctx w checked fit raw
  exact ⟨c.events,input ▸ facts,carrier_event_bound ctx w checked fit raw c,
    readCost.trans_le (physical_read_bytes_bound ctx w checked fit raw)⟩

end SP1Clean.Export.NativeShard.SpatialReads
