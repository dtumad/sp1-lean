import SP1Clean.Export.SpatialProgramCompilation
import SP1Clean.Export.MixedFetcherBalance
import SP1Clean.Proofs.Completeness.InstalledProgramPayload
import SP1Clean.Proofs.Completeness.OrdinaryProgramFetches

/-! # Funding the spatial Program channel from the committed ROM

Every generated CPU or ECALL pull has the complete message selected by its actual fetch.
The counted ROM pays those pulls with their multiplicities. Disabled CPU rows and the
optional checkpoint HALT row are included in the physical occurrence bound.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard Channels
open WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary WriteObservationAssembly
private abbrev F := ZMod SP1Prime
private abbrev program := (programChannel (p := SP1Prime)).toRaw
variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}

/-- The event tape funds the whole Program ledger at its genuine ROM and instruction heights. -/
theorem compiled_program
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)
    (block added : List (Table F)) (roles extra) :
    let bounds := preset.trans InstalledAssembly.fixedProviderPreset_le_native
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      ⟨execution.1.1.mono bounds,execution.1.2⟩
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extra
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full := accountReads event
    (full.interactionsWith program).length ≤ 541065217 ∧ LogUpBalanced (full.interactionsWith program) := by
  intro bounds run initial ordered spatial event full
  obtain ⟨_,size,residual⟩ := compiled_program_geometry (ctx := ctx) execution preset routed data hint packets prepared block added roles extra
  refine ⟨size,fun msg => (residual msg).trans (sub_eq_zero.mpr ?_)⟩
  apply WriteMixedSourceTables.fetcher_program_sum run routed data hint _ _ msg
  intro r member
  obtain ⟨rom,valid,dispatch⟩ := MixedProgramFetches.ordinary_fetch run routed member
  exact rom.trans (congrArg some (InstructionProgram.active_payload _ _ valid dispatch _ _ hint).symm)

end SP1Clean.Export.NativeShard.SpatialReads
