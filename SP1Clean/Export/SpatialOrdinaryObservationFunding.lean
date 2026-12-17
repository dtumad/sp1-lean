module

public import SP1Clean.Export.SpatialObserverFunding
public import SP1Clean.Export.WriteOrdinaryReceipts

/-! # Ordinary instruction receipts on the spatial witness

The rebuilt Memory and WRITE tables preserve the physical receipt and observation
ledgers. Both balances refer to the same generated supervisor and event tape.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Machine Semantics Soundness TraceGen FormalModel.Shard WriteObservationAssembly WriteSourceRegistry

private abbrev receipt := (InstructionReceipt.channel (p := SP1Prime)).toRaw

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)} (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

/-- Both complete ordinary observation protocols on the mixed execution's physical witness. -/
theorem compiled_ordinaryObservation (block added : List (Table SP1Field)) (roles extraRows) :
    let run := execution.1.mono bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    CheckedLedger (full.interactionsWith receipt) (WriteOrdinaryReceipts.sites (mixed.filterMap MixedCompiledRow.ordinaryObservation?)) ∧
      CheckedLedger (full.interactionsWith SP1Clean.OrdinaryObservation.stateChannel.toRaw) (2 * WitnessGeneration.demandHeight (events.countP ExecutionEvent.isOrdinary) + 4) := by
  intro run initial ordered spatial event full
  let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
  let supervisor := WriteGeneratedByteClients.supervisor run routed ctx.rebasedHintQueue data hint ctx.header packets bank
  have kept (ch : RawChannel SP1Field) (seen : ch ∈ (observer ctx).channels) (retained : RetainedLedger ctx ch)
      (external : ch ∈ HostFinalMemory.externalChannels (p := SP1Prime))
      (declaration : ch ≠ (CommitmentDeclaration.channel (p := SP1Prime)).toRaw)
      (byte : ch ≠ (Channels.byteChannel (p := SP1Prime)).toRaw)
      (readback : ch ≠ WriteProbe.readbackChannel.toRaw)
      (silent : ch.name ∉ (tables ctx.source ctx.target).flatMap (fun c => c.circuit.channels.map RawChannel.name))
      (endpoints : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name,(WriteEffects.closeChannel (p := SP1Prime)).name]) :
      full.interactionsWith ch = supervisor.interactionsWith ch := by
    have original : ch ∈ (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).channels := HostObserved.external_registered external
    exact (retained.compiler_ledger routed data hint packets execution bounds prepared seen declaration byte block added roles extraRows).1.trans
      (public_original_ledger supervisor suffix prepared.registered ch original readback silent endpoints)
  have moveReceipt := kept receipt (List.mem_of_getElem? (i := 48) rfl) (ordinary_retained ctx).1
    (by simp [HostFinalMemory.externalChannels,receipt]) (ne_of_apply_ne RawChannel.name (by decide))
    (ne_of_apply_ne RawChannel.name (by decide)) (ne_of_apply_ne RawChannel.name (by decide)) (of_decide_eq_true rfl) (by decide)
  have moveState := kept SP1Clean.OrdinaryObservation.stateChannel.toRaw (List.mem_of_getElem? (i := 49) rfl) (ordinary_retained ctx).2
    (by simp [HostFinalMemory.externalChannels]) (ne_of_apply_ne RawChannel.name (by decide))
    (ne_of_apply_ne RawChannel.name (by decide)) (ne_of_apply_ne RawChannel.name (by decide)) (of_decide_eq_true rfl) (by decide)
  rw [moveReceipt,moveState]
  exact ⟨WriteOrdinaryReceipts.compiled run routed data hint ctx.header packets bank,
    WriteMixedHostTables.compiled_observation_state run routed data hint ctx.header packets bank⟩

end SP1Clean.Export.NativeShard.SpatialReads
