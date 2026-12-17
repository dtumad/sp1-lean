module

public import SP1Clean.Export.BoundaryPayloadCompiler
public import SP1Clean.Export.SpatialTapeStatement
import SP1Clean.Export.HintOccupancyProjection

/-! # Exact execution labels for the complete payload verifier

The checker reads the ECALL array at its original position in the supplied
130-table witness. The raw witness and the label check share the public clocks.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Machine Semantics BoundaryPayload
variable (ctx : InstalledAssembly.Context)

/-- The raw 130-table checker uses the finite empty lookup inventory. -/
@[expose] def description : EnsembleCheck (assembly ctx) := EnsembleCheck.ofLookupFree (lookupFree ctx)

private theorem ecall_cells {old marked full : Ensemble SP1Field SP1PublicIO} {keep : RawChannel SP1Field → Prop}
    {extra : List (Component SP1Field)} (same : Ensemble.SameRows keep old marked)
    (suffix : Ensemble.AppendedTables marked full extra) (w : EnsembleWitness full) (inside : 58 < old.tables.length) :
    let prior := same.transport (suffix.project w)
    (prior.tables[58]'(by rw [← prior.same_length]; exact inside)).table =
      (w.tables[58]'(by rw [← w.same_length,suffix.tables,List.length_append,← same.length]; omega)).table := by
  intro prior
  exact (same.rows (suffix.project w) ⟨58,inside⟩).trans (suffix.rows w ⟨58,same.length ▸ inside⟩)

attribute [local irreducible] assembly HintPeaks.assembly HostResources.assembly SpatialReads.assembly NativeShard.assembly

/-- Test the exact submitted tape and every raw AIR obligation on one native witness. -/
@[expose] def checkExecution (w : EnsembleWitness (assembly ctx)) (candidate : List ExecutionEvent) : Bool :=
  let cells := (w.tables[58]'(by rw [← w.same_length,table_count]; decide)).table
  (description ctx).checkWitness w && EventTape.check ctx.source.clock ctx.target.clock (callsOfRows cells) candidate

/-- At the supplied physical heights, Boolean acceptance checks the full raw constraints
and signed channels and the complete path with exactly the proposed labels. -/
theorem checkExecution_iff (w : EnsembleWitness (assembly ctx)) (candidate : List ExecutionEvent) :
    checkExecution ctx w candidate = true ↔
      (assembly ctx).interactionsFit .logUp w.heights ∧ w.Constraints ∧ w.Balanced .logUp ∧
        ExecutionPath (FormalModel.Shard.policy SP1Prime ctx.image) ctx.image.program ctx.source.realize candidate ctx.target.realize := by
  let peaks := project ctx w
  let base := HintPeaks.project ctx peaks
  have first := ecall_cells (preserved ctx) (appended ctx) w (by change 58 < (HintPeaks.assembly ctx).tables.length; rw [HintPeaks.table_count]; decide)
  have second := ecall_cells (HintPeaks.preserved ctx) (HintPeaks.appended ctx) peaks (by rw [HostResources.allocation_table_count]; decide)
  have eq := second.trans first
  rw [checkExecution,Bool.and_eq_true,EnsembleCheck.checkWitness_iff,← eq]
  change (_ ∧ HostResources.checkTape ctx base candidate = true) ↔ _
  have labels (ok : w.Constraints) (fit : (assembly ctx).interactionsFit .logUp w.heights) (raw : w.Balanced .logUp) := by
    obtain ⟨pOK,pFit,pPaid⟩ := project_valid ctx w ok (w.interactionsFit_of_heights fit) raw
    obtain ⟨aOK,aFit,aPaid⟩ := HintPeaks.project_valid ctx peaks pOK pFit pPaid
    exact HostResources.checkTape_iff ctx base aOK aFit aPaid candidate
  exact ⟨fun ⟨⟨fit,ok,raw⟩,tape⟩ => ⟨fit,ok,raw,(labels ok fit raw).mp tape⟩,
    fun ⟨fit,ok,raw,path⟩ => ⟨⟨fit,ok,raw⟩,(labels ok fit raw).mpr path⟩⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
