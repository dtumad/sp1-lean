module

import SP1Clean.Export.SpatialReadCompilation
public import SP1Clean.Export.SpatialHintWordCharges

/-! # Exact guest-write charges on the canonical spatial compiler witness

The execution supplies its mixed rows and two HINT transfer tables through the usual
compiler. The final Byte provider installation preserves the charge on those same cells.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard WriteObservationAssembly

/-- A release execution in the installed preset produces a checked 123-table witness
whose two transfer tables charge its actual guest-write usage. -/
theorem compiled_hint_write_bytes {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ w : EnsembleWitness (withCumulativeResources ctx), w.publicInput = ctx.header ∧ w.Constraints ∧
      hintWriteBytes ctx w = executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .writeBytes := by
  let data := ProverData.empty SP1Field
  let hint := ProverHint.empty SP1Field
  obtain ⟨mixed,route,packets,_,base,b,_,rows⟩ := compiled (ctx := ctx) execution preset data hint
  let w := accountReads base
  let typed := rows.byteReaders
  refine ⟨ByteFunding.replace ctx w typed, (ByteFunding.header ctx w typed).trans
    ((CumulativeInstallation.compile_header _ (dispatchSlot ctx) base ctx.limits.readBytes).trans rows.header),
    ByteFunding.constraints ctx w typed rows.constraints, ?_⟩
  exact (hint_write_bytes_replace ctx w typed).trans (rows.hintRows.cumulative.write_bytes ctx)

end SP1Clean.Export.NativeShard.SpatialReads
