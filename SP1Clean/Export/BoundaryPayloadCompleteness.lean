module

public import SP1Clean.Export.BoundaryPayloadScheduleCuts
import SP1Clean.Export.BoundaryPayloadFieldFit
import SP1Clean.Export.BoundaryPayloadCompiledBalance
public import SP1Clean.Export.BoundaryPayloadTape
import SP1Clean.Export.NativeShardCompleteness

/-! # Constructive completeness of the 130-table native shard

Every release execution in the installed shard preset builds one witness from
the public context and its exact labels. All constraints, signed balances and
field occurrence bounds refer to the physical heights of that same witness.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Machine FormalModel.Shard BoundaryPayload
variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] assembly HintPeaks.assembly HostResources.assembly SpatialReads.assembly NativeShard.assembly

/-- The data-only compiler succeeds and the full native AIR accepts exactly the supplied tape at the canonical header. -/
theorem complete {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ out : EnsembleWitness (assembly ctx), TraceGen.SparseTape.compileBoundary? ctx events = some out ∧
      out.publicInput = ctx.header ∧ checkExecution ctx out events = true := by
  obtain ⟨w,made,header,accepted⟩ := HintPeaks.complete ctx execution preset
  obtain ⟨oldFit,ok,paid,path⟩ := (HintPeaks.checkExecution_iff ctx w events).mp accepted
  have fits := w.interactionsFit_of_heights oldFit
  obtain ⟨ram,host,_⟩ := compiled_source_counts execution preset made
  obtain ⟨known,valid⟩ := scheduled_valid ctx execution preset w ok fits paid ram host
  let input := scheduledInputs ctx w
  let groups := input.groups
  have perm : (groups.flatMap RetirementGroup.receipts).Perm (receiverReceipts input.ram input.host) := scheduled_receipts ctx w
  have total : (groups.flatMap RetirementGroup.receipts).length = (ramRecords ctx w).length + (hostRecords ctx w).length := by
    exact perm.length_eq.trans (by simp only [receiverReceipts,input,scheduledInputs,List.length_append,List.length_map])
  have room := receiver_fits execution preset made groups total (tape_groups_nonempty valid.tape)
  let out := extendWitness ctx w input room
  have allFit := compiled_field_fit execution preset made fits groups total room valid
  have allOK := compiled_constraints ctx w ok input room valid
  have allPaid := compiled_balanced ctx w paid groups known room valid perm
  have sameHeader : out.publicInput = w.publicInput := ((appended ctx).extend_publicInput ..).trans ((preserved ctx).symm.publicInput w)
  refine ⟨out,?_,sameHeader.trans header,(checkExecution_iff ctx out events).mpr
    ⟨(out.interactionsFit_iff .logUp).mpr allFit,allOK,allPaid,path⟩⟩
  unfold TraceGen.SparseTape.compileBoundary?
  rw [made]
  change (if fit : input.Fits then some (extendWitness ctx w input fit) else none) = some out
  rw [dite_eq_left (show input.Fits from room)]

end SP1Clean.Export.NativeShard.SpatialReads.Payload
