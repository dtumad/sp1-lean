module

public import SP1Clean.Export.NativeReadCharges
import SP1Clean.Export.NativeHeaderExit
public import SP1Clean.Export.NativeShardDeclarations
import SP1Clean.Soundness.Shard.Contract
import SP1Clean.FormalModel.Contracts.ShardHeaderEquality

/-! # Public soundness of the native eight-handler shard at both complete endpoints

The public statement checks endpoint occupancy and elapsed ticks. The semantic resource
usage of the entire trace is measured on the same realized execution.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard
open Circuit Air.Flat Semantics Machine Soundness HostHintReadCPU NativeCore FormalModel.Shard WriteObservationAssembly
variable {ctx : InstalledAssembly.Context} {header : SP1PublicIO SP1Field} {events : List ExecutionEvent}

/-- Public header binding, complete endpoint execution, and the release/resource facts
which the 118-table verifier establishes on that same tape. -/
structure ExecutionFacts (ctx : InstalledAssembly.Context) (header : SP1PublicIO SP1Field) (events : List ExecutionEvent) : Prop where
  /-- The supplied public input is the canonical encoding of this very statement. -/
  header_eq : header = ctx.header
  /-- The initial snapshot passes all image, ROM, platform and source checks. -/
  executes : Executes SP1Prime ctx.image ctx.source ctx.target events
  /-- The clock phase and the complete ordinary instruction spans hold at their actual cuts. -/
  encoded : ExecutionPath.Encoded (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events
  /-- Every enabled JAL/JALR link write satisfies the pinned release's width. -/
  releaseLinks : ExecutionPath.ReleaseLinks (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events
  /-- Both immutable banks and public declaration flags are well formed. -/
  commitments : ctx.commitments.WellFormed SP1Prime ∧ ctx.commitments.Matches events
  /-- Both full endpoint occupancies, PC and clock widths, and elapsed ticks meet the public check. -/
  resources : ResourceBoundary.Spec ctx.limits ctx.source ctx.target header
  /-- The actual accumulated clock time fits the public tick ceiling. -/
  ticks : executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .ticks ≤ ctx.limits.ticks
  /-- Every true CPU occurrence advances the clock by at least eight ticks. -/
  count : 8 * events.length ≤ ctx.target.clock - ctx.source.clock

attribute [local irreducible] WriteObservationAssembly.withCursors WriteObservationAssembly.preprocessing WriteObservationAssembly.assembly
  SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views HostLocalCore.tables LocalCore.tables

private theorem public_header {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
    (w : EnsembleWitness (WriteObservationAssembly.assembly image source target final)) : (observed w).publicInput = w.publicInput := rfl

private theorem source_header {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
    (w : EnsembleWitness (WriteSourceRegistry.withSources image source target final)) :
    (WriteSourceRegistry.project w).publicInput = w.publicInput := (WriteSourceRegistry.sameRows ..).publicInput w

private theorem supervisor_header {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
    (w : EnsembleWitness (preprocessing image source target final)) : (supervisor w).publicInput = w.publicInput :=
  (source_header ((appended image source target final).project w)).trans ((appended image source target final).publicInput w)

private theorem observer_header (w : EnsembleWitness (observer ctx)) : (cpuBoundary w).publicInput = w.publicInput := by
  let old := supervisor (observed w)
  exact ((HostFinalMemory.baseWitness_publicInput (HostObserved.baseWitness old)).trans (HostObserved.baseWitness_publicInput old)).trans
    ((supervisor_header (observed w)).trans (public_header w))

private theorem canonical {w : EnsembleWitness (observer ctx)} {v : ctx.image.Valid} {c : GroundingCarrier (cpuBoundary w)} {paths : MemoryPaths}
    (run : NativeRealizedExecution w v c paths ctx.target.realize) (checked : w.Constraints) (fit : w.InteractionsFit .logUp)
    (raw : ExternalSourcesOpen w) (head : w.publicInput = header) (declared : CommitmentBoundary.Spec ctx.commitments header) :
    ExecutionSourceValid ctx.image ctx.source ∧ header = ctx.header := by
  have inputs := native_replay_inputs w checked fit raw
  have source := LocalCore.public_contract_of_byte (cpuCore w) inputs.cpu.sourceChecks inputs.cpu.verifierByte
  have boundary := native_sail_boundary w fit raw
  have exit := run.public_exit checked fit raw
  have outer := (observer_header w).trans head
  have orig : (cpuCore w).publicInput = header := (HostHintQueueBoundary.SourceWitness.localPublicInput (cpuBoundary w)).trans outer
  rw [orig] at source
  rw [outer] at boundary exit
  refine ⟨source.2.1,?_⟩
  apply SP1StateBoundary.eq_of_bindings source.1 source.2.1.2.2.1 boundary.ranges.1 source.2.2.1 boundary.2.1 boundary.2.2 declared
  rw [← exit,ZMod.natCast_zmod_val]

/-- Attach the canonical public input, immutable declarations, release encoding and
resource facts to an already realized execution of the very same observer and endpoints. -/
theorem facts_of_realized {w : EnsembleWitness (withDeclarations ctx)} {v : ctx.image.Valid}
    {c : GroundingCarrier (cpuBoundary (projectObserver w))} {paths : MemoryPaths} {store : HintQueue.Store}
    (run : NativeRealizedExecution (projectObserver w) v c paths ctx.target.realize)
    (stored : PersistentQueue (projectObserver w) store) (same : w.publicInput = header)
    (ok : w.Constraints) (fullFit : w.InteractionsFit .logUp) (internal : ExternalSourcesOpen (projectObserver w))
    (declaration : w.BalancedChannel CommitmentDeclaration.channel.toRaw)
    (declared : CommitmentBoundary.Spec ctx.commitments header) (resources : ResourceBoundary.Spec ctx.limits ctx.source ctx.target header) :
    ExecutionFacts ctx header c.events := by
  have checked := (declarationLayout ctx).constraints w (observer_lookup_free ctx) ok
  have fit := projectObserver_fit w fullFit
  have head := (projectObserver_header w).trans same
  obtain ⟨source,canonicalHeader⟩ := canonical run checked fit internal head declared
  have enc := run.encoding checked fit internal
  have path := run.path
  rw [← ctx.image.program_eq v] at enc path
  have spent := resources.path_work path (by rw [← (observer_header _).trans head]; exact run.clock)
  have agrees := commitments_match (c := c) w ok fullFit internal declaration stored
  exact ⟨canonicalHeader,⟨source,path⟩,enc.1,enc.2,⟨declared.1,agrees⟩,resources,spent.2.1,spent.2.2⟩

/-- A constrained funded declaration witness determines an ordered, exhaustive physical
event carrier whose very tape establishes both complete endpoints and their public facts. -/
theorem soundness_of_declarations (w : EnsembleWitness (withDeclarations ctx))
    (same : w.publicInput = header) (ok : w.Constraints) (fullFit : w.InteractionsFit .logUp)
    (fullRaw : w.Balanced .logUp) (declared : CommitmentBoundary.Spec ctx.commitments header)
    (resources : ResourceBoundary.Spec ctx.limits ctx.source ctx.target header) :
    ∃ c : GroundingCarrier (cpuBoundary (projectObserver w)), ExecutionFacts ctx header c.events ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize c.events .readBytes =
        physicalReadBytes (projectObserver w) := by
  have checked := (declarationLayout ctx).constraints w (observer_lookup_free ctx) ok
  have fit := projectObserver_fit w fullFit
  have raw := projectObserver_open w fullRaw
  let obs := projectObserver w
  obtain ⟨store,⟨stored,v,c,_,history,_,run,tape,replay,writes,_⟩,_⟩ := native_execution_endpoint_of_open obs checked fit raw
  have paid := w.balancedChannels_of_balanced fullFit fullRaw _ (declarations_registered ctx)
  have facts := facts_of_realized run stored same ok fullFit raw.effects paid declared resources
  have reads := run.readBytes writes tape replay checked fit raw.effects (replay.receipts checked fit raw)
  exact ⟨c,facts,by simpa only [ctx.image.program_eq v] using reads⟩

/-- Every accepting height vector and public header yields one normally retiring full-state
execution of the image with its canonical header and byte-accurate commitment statement. -/
theorem soundness {heights : List ℕ} (accepted : (assembly ctx).Statement .logUp header heights) :
    ∃ events, ExecutionFacts ctx header events := by
  obtain ⟨w,same,_,ok,fit,raw,_,_,_,declared,resources⟩ := observer_of_statement accepted
  obtain ⟨c,facts,_⟩ := soundness_of_declarations w same ok fit raw declared resources
  exact ⟨c.events,facts⟩

/-- Every semantic clause of the full resource-bounded release statement on the recovered
tape is equivalent to bounding the measured execution usage at these independently chosen limits. -/
theorem ExecutionFacts.release_iff_fits (facts : ExecutionFacts ctx header events) :
    ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events ↔
    (executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events).Fits ctx.limits := by
  refine ⟨fun e => e.1.1.2.2.1, fun fits => ?_⟩
  obtain ⟨incoming,outgoing,_,_,time,pc⟩ := facts.resources.1
  rw [← ctx.source.resources_realize] at incoming
  rw [← ctx.target.resources_realize] at outgoing
  exact ⟨⟨⟨facts.executes,facts.encoded,fits,incoming,outgoing,time,pc⟩,facts.releaseLinks⟩,facts.commitments⟩

/-- At the native tick preset the elapsed time also enforces the numerical event ceiling. -/
theorem ExecutionFacts.native_event_bound (facts : ExecutionFacts ctx header events) (preset : ctx.limits = ResourceLimits.native SP1Prime) :
    events.length ≤ ctx.limits.events := by
  rw [preset]
  exact ResourceEnsemble.native_event_bound (preset ▸ facts.resources.1) facts.count

end SP1Clean.Export.NativeShard
