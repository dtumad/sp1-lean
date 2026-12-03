import SP1Clean.Export.SpatialObserverFunding
import SP1Clean.Export.WriteObserverSlotLedger
import SP1Clean.Proofs.Completeness.WritePlacementLedger

/-! # The WRITE byte-position ledger on the final spatial witness

The two actual guarded tables are the chronological dispatcher and grouped guest
words. Their independently padded heights include all inactive placement sites.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Machine TraceGen FormalModel.Shard WriteEffects WriteEffects.Witness
open WriteObservationAssembly WriteSourceRegistry
private abbrev F := ZMod SP1Prime
private abbrev bus := (WriteEffects.positionChannel (p := SP1Prime)).toRaw
private abbrev last (ctx : InstalledAssembly.Context) := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints

/-- Two physical positions on every padded dispatcher and every padded grouped guest word. -/
def writePositionSites (events : List ExecutionEvent) (packets : List WriteObservations.Packet) :=
  2 * (WitnessGeneration.demandHeight (events.countP WriteObservations.isWriteCall) +
    WitnessGeneration.demandHeight (WriteObservations.wordProbes packets))

attribute [local irreducible] WriteSourceRegistry.base WriteObservationAssembly.preprocessing WriteObservationAssembly.build in
private theorem observer_positions {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {readers : WriteAllocation.Readers} {entries : List Entry} (collected : native? image source events readers = some entries)
    {packets : List WriteObservations.Packet} (observed : WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets)
    (data : ProverData F) (dh gh) {final : HostHintQueue.State F}
    (w : EnsembleWitness (base image source target final)) {suffix : List (Table F)} (registry : suffix.map Table.component = tables source target)
    (dispatch : suffix[8]? = some (dispatchTable (inputs entries).dispatches data dh))
    (group : suffix[9]? = some (groupTable (entries.flatMap (Entry.placementGroups (.fromEndpoints source.host target.host))) data gh)) :
    CheckedLedger ((withPublicChecks (build w suffix registry)).interactionsWith bus) (writePositionSites events packets) := by
  have reg : bus ∈ WriteObservationAssembly.channels := List.mem_of_getElem? (i := 9) rfl
  have same := build_pair_ledger w suffix registry bus reg (ne_of_apply_ne RawChannel.name (by decide)) (by decide)
    8 9 rfl _ _ dispatch group
  rw [same]
  have result := compiled_positions run collected data dh gh
  obtain ⟨actual,built,_,got,_,calls,_⟩ := native_inputs run readers
  cases Option.some.inj (collected.symm.trans built)
  cases Option.some.inj (got.symm.trans observed)
  have size := result.1.trans (congrArg₂ (fun n m => 2 * (WitnessGeneration.demandHeight n + WitnessGeneration.demandHeight m))
    calls (placementGroups_length (.fromEndpoints source.host target.host) entries))
  exact CheckedLedger.of_size_lt size (by unfold writePositionSites; rw [← size]; exact result.2.1) result.2.2

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List Entry} {suffix : List (Table F)} (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

private abbrev release : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
  ⟨execution.1.1.mono bounds,execution.1.2⟩

/-- Each group pays exactly the dispatch interval of its own WRITE, on the witness held
by the final verifier with its public counters and complete spatial memory. -/
theorem compiled_writePositions {readers : WriteAllocation.Readers} (collected : native? ctx.image ctx.source events readers = some entries)
    (seen : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets)
    (dh gh) (dispatch : suffix[8]? = some (dispatchTable (inputs entries).dispatches data dh))
    (group : suffix[9]? = some (groupTable (entries.flatMap (Entry.placementGroups (.fromEndpoints ctx.source.host ctx.target.host))) data gh))
    (block added : List (Table F)) (roles extraRows) :
    let run := release execution bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full := accountReads event
    CheckedLedger (full.interactionsWith bus) (writePositionSites events packets) := by
  intro run initial ordered spatial event full
  let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
  let original := WriteGeneratedByteClients.supervisor run routed (last ctx) data hint ctx.header packets bank
  have mem : bus ∈ (observer ctx).channels := List.mem_of_getElem? (i := 9) rfl
  have kept := (writePositions_retained ctx).2.compiler_ledger routed data hint packets execution bounds prepared mem
    (ne_of_apply_ne RawChannel.name (by decide)) (ne_of_apply_ne RawChannel.name (by decide)) block added roles extraRows
  rw [show full.interactionsWith bus = _ from kept.1]
  exact observer_positions run.1 collected seen data dh gh original prepared.registered dispatch group

end SP1Clean.Export.NativeShard.SpatialReads
