module

public import SP1Clean.Export.BoundaryPayloadCompiler
public import SP1Clean.Export.SpatialTapeStatement
import SP1Clean.Export.HintOccupancyProjection

/-! # Exact execution labels for the complete payload verifier

The checker reads the ECALL array at its original position in the supplied
130-table witness. The raw witness and the label check share the public clocks.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Machine Semantics BoundaryPayload
variable (ctx : InstalledAssembly.Context)

/-- The raw 130-table checker uses the finite empty lookup inventory. -/
@[expose] def description : EnsembleCheck (assembly ctx) := EnsembleCheck.ofLookupFree (lookupFree ctx)

private theorem ecall_at :
    (assembly ctx).tables[(publisherIndex (.host .ecall)).val]? =
      some (WriteSourceRegistry.publisher (.host .ecall)) := by
  rw [decorated_at ctx (by decide), HintPeaks.retains_prior ctx (by decide) (by decide), HostResources.ecall_at ctx]
  rfl

attribute [local irreducible] assembly HintPeaks.assembly HostResources.assembly SpatialReads.assembly NativeShard.assembly

/-- Test the exact submitted tape and every raw AIR obligation on one native witness. -/
@[expose] def checkExecution (w : EnsembleWitness (assembly ctx)) (candidate : List ExecutionEvent) : Bool :=
  let cells := ((TableSlot.ofGetElem? (component := WriteSourceRegistry.publisher (p := SP1Prime) (.host .ecall))
    (i := (publisherIndex (.host .ecall)).val) (by exact ecall_at ctx)).table w).table
  (description ctx).checkWitness w && EventTape.check ctx.source.clock ctx.target.clock (callsOfRows cells) candidate

/-- At the supplied physical heights, Boolean acceptance checks the full raw constraints
and signed channels and the complete path with exactly the proposed labels. -/
theorem checkExecution_iff (w : EnsembleWitness (assembly ctx)) (candidate : List ExecutionEvent) :
    checkExecution ctx w candidate = true ↔
      (assembly ctx).interactionsFit .logUp w.heights ∧ w.Constraints ∧ w.Balanced .logUp ∧
        ExecutionPath (FormalModel.Shard.policy SP1Prime ctx.image) ctx.image.program ctx.source.realize candidate ctx.target.realize := by
  let peaks := project ctx w
  let base := HintPeaks.project ctx peaks
  have first := (preserved ctx).project_rows (appended ctx) w
    ⟨(publisherIndex (.host .ecall)).val,by rw [HintPeaks.table_count]; decide⟩
  have second := (HintPeaks.preserved ctx).project_rows (HintPeaks.appended ctx) peaks
    (TableSlot.ofGetElem? (HostResources.ecall_at ctx)).index
  have eq : ((TableSlot.ofGetElem? (HostResources.ecall_at ctx)).table base).table =
      ((TableSlot.ofGetElem? (ecall_at ctx)).table w).table := second.trans first
  rw [checkExecution,Bool.and_eq_true,EnsembleCheck.checkWitness_iff,← eq]
  change (_ ∧ HostResources.checkTape ctx base candidate = true) ↔ _
  have labels (ok : w.Constraints) (fit : (assembly ctx).interactionsFit .logUp w.heights) (raw : w.Balanced .logUp) := by
    obtain ⟨pOK,pFit,pPaid⟩ := project_valid ctx w ok (w.interactionsFit_of_heights fit) raw
    obtain ⟨aOK,aFit,aPaid⟩ := HintPeaks.project_valid ctx peaks pOK pFit pPaid
    exact HostResources.checkTape_iff ctx base aOK aFit aPaid candidate
  exact ⟨fun ⟨⟨fit,ok,raw⟩,tape⟩ => ⟨fit,ok,raw,(labels ok fit raw).mp tape⟩,
    fun ⟨fit,ok,raw,path⟩ => ⟨⟨fit,ok,raw⟩,(labels ok fit raw).mpr path⟩⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
