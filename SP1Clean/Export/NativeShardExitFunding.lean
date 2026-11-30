import SP1Clean.Export.NativeShardCompilation
import SP1Clean.Export.WriteMixedExitLedger

/-! # The public Exit ledger of the canonical 118-table witness

The statement verifier and the immutable commitment source preserve the exact
physical Exit proof of the mixed supervisor, including both outputs of its
optional HALT checkpoint and every padded ECALL site.
-/

namespace SP1Clean.Export.NativeShard
open Circuit Air.Flat Channels Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteObservationAssembly WriteSourceRegistry
private abbrev F := ZMod SP1Prime
private abbrev bus := (exitChannel (p := SP1Prime)).toRaw
private abbrev last (ctx : InstalledAssembly.Context) := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints

private theorem exit_observed (ctx : InstalledAssembly.Context) : bus ∈ (observer ctx).channels := by
  apply List.mem_append_left
  change bus ∈ WriteObservationAssembly.channels ++ (withSources ctx.image ctx.source ctx.target (last ctx)).channels
  rw [channels_eq]
  apply List.mem_append_right
  apply List.mem_cons_of_mem
  exact (base ctx.image ctx.source ctx.target (last ctx)).tables_channels _
    (List.mem_of_getElem? (halt_at ctx.image ctx.source ctx.target (last ctx))) (by
      repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

/-- The public Exit protocol belongs to the 118-table statement's physical channel registry. -/
theorem exit_registered (ctx : InstalledAssembly.Context) : bus ∈ (assembly ctx).channels :=
  List.mem_append_left _ (List.mem_append_left _ (exit_observed ctx))

/-- The generated Exit ledger balances at the canonical public header and fits at its actual number of occurrences. -/
theorem fundedWitness_exit {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix) :
    let bounds := preset.trans InstalledAssembly.fixedProviderPreset_le_native
    CheckedLedger ((fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared).interactionsWith bus)
      (WriteMixedExitLedger.occurrences ctx.source ctx.target rows) := by
  intro bounds
  let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
    ⟨execution.1.1.mono bounds,execution.1.2⟩
  let input := WriteGeneratedByteClients.demand run routed (last ctx) data hint ctx.header packets suffix
  have limbs := ((releaseStatementExecution_iff ctx.commitments).mp execution).1.headerSpecs.1
  let typed := WriteGeneratedByteClients.reads run routed (last ctx) data hint ctx.header packets limbs suffix prepared.byteReads
  let bank := WriteByteProviderInstallation.ofReaders ctx.image ctx.source ctx.target (last ctx) data input (fun i m => (typed i m).2)
  let original := supervisorFromReads run routed (last ctx) data hint ctx.header packets input typed
  let observed := withPublicChecks (build original suffix prepared.registered)
  change CheckedLedger ((statementWitness (ctx := ctx) execution observed data).interactionsWith bus) _
  rw [statementWitness_other (ctx := ctx) execution observed data bus (exit_observed ctx) (ne_of_apply_ne RawChannel.name (by decide))]
  exact WriteMixedExitLedger.public_checked run routed data hint packets bank suffix prepared.registered ctx.commitments execution.1.1 preset

end SP1Clean.Export.NativeShard
