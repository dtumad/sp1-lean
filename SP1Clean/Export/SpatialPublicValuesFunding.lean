module

public import SP1Clean.Export.MixedPublicValuesRegistry
public import SP1Clean.Export.SpatialObserverFunding

/-! # Funding the historical PublicValues channel on the compiled spatial witness -/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat Machine Semantics Soundness TraceGen FormalModel.Shard WriteObservationAssembly WriteSourceRegistry

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

/-- The spatial witness funds the complete PublicValues ledger of both COMMIT variants
at the actual ECALL and sixteen bank heights, including all disabled sites. -/
theorem compiled_publicValues (block added : List (Table SP1Field)) (roles extraRows) :
    let run := execution.1.mono bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    CheckedLedger (full.interactionsWith Channels.publicValuesChannel.toRaw) (WriteMixedHostTables.historicalSites run rows) := by
  intro run initial ordered spatial event full
  let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
  let supervisor := WriteGeneratedByteClients.supervisor run routed ctx.rebasedHintQueue data hint ctx.header packets bank
  have seen : Channels.publicValuesChannel.toRaw ∈ (observer ctx).channels := List.mem_of_getElem? (i := 33) rfl
  have retained := (ecall_retained ctx).2.compiler_ledger routed data hint packets execution bounds prepared seen
    (ne_of_apply_ne RawChannel.name (by decide)) (ne_of_apply_ne RawChannel.name (by decide)) block added roles extraRows
  have original : Channels.publicValuesChannel.toRaw ∈ (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).channels := by
    apply (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).tables_channels _ (List.mem_of_getElem? (original_at ctx.image ctx.source ctx.target ctx.rebasedHintQueue (.host .ecall)))
    change Channels.publicValuesChannel.toRaw ∈ (HostCallLedger.producer (p := SP1Prime)).circuit.channels
    change Channels.publicValuesChannel.toRaw ∈ (HostCallChip.elaborated (p := SP1Prime)).channelsWithGuarantees ++ _
    rw [HostCallChip.channelsWithGuarantees_eq]
    repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  have same : full.interactionsWith Channels.publicValuesChannel.toRaw = supervisor.interactionsWith Channels.publicValuesChannel.toRaw := retained.1.trans
    (public_original_ledger supervisor suffix prepared.registered Channels.publicValuesChannel.toRaw original
      (ne_of_apply_ne RawChannel.name (by decide)) (of_decide_eq_true rfl) (by decide))
  have generated := WriteMixedHostTables.supervisor_publicValues run routed data hint ctx.rebasedHintQueue ctx.header packets bank
  rw [same.trans generated]
  exact WriteMixedHostTables.historicalLedger_checked run routed data hint

end SP1Clean.Export.NativeShard.SpatialReads
