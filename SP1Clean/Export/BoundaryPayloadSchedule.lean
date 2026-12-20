module

public import SP1Clean.Export.BoundaryPayloadCompiler
public import SP1Clean.Export.SparseHintPeakRows
public import SP1Clean.Proofs.Completeness.BoundaryPayloadGrouping

/-! # Computing complete payload tables from the public context and event tape

RAM and host receiver rows come from the actual 125-table trace. Grouping uses
those same receiver rows and the complete incoming snapshot measurement. The
only additional executable guard is that the four dynamic heights fit UInt64.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat BoundaryPayload
variable (ctx : InstalledAssembly.Context)

/-- One contribution for every active native receiver, with its original clock and both unsigned amounts. -/
@[expose] def receiverReceipts (ram : List (Ram SP1Field)) (host : List (Host SP1Field)) : List (Contribution SP1Field) :=
  ram.map Ram.measured ++ host.map Host.receipt

/-- Compute the receiver input lists once and share them with the chronological scan and table generation. -/
@[expose] def scheduledInputs (w : EnsembleWitness (prior ctx)) : Inputs :=
  let ram := (ramRecords ctx w).map Ram.encode
  let host := (hostRecords ctx w).map Host.fromHeader
  let receipts := receiverReceipts ram host
  ⟨ram,host,compileGroups (ctx.source.resources .boundaryBytes) (clockGroups receipts)⟩

/-- The chronological groups retain the exact multiplicities of the original active sources. -/
theorem scheduled_receipts (w : EnsembleWitness (prior ctx)) :
    let input := scheduledInputs ctx w
    (input.groups.flatMap RetirementGroup.receipts).Perm (receiverReceipts input.ram input.host) := by
  intro input
  let xs := receiverReceipts input.ram input.host
  change ((compileGroups (ctx.source.resources .boundaryBytes) (clockGroups xs)).flatMap RetirementGroup.receipts).Perm xs
  rw [List.flatMap_def,compileGroups_receipts]
  exact clockGroups_perm xs

/-- Install all five new tables on the generated peak witness at its concrete physical heights. -/
@[expose] def schedule? (w : EnsembleWitness (prior ctx)) : Option (EnsembleWitness (assembly ctx)) :=
  let input := scheduledInputs ctx w
  if fit : input.Fits then some (extendWitness ctx w input fit) else none

end SP1Clean.Export.NativeShard.SpatialReads.Payload

namespace SP1Clean.TraceGen.SparseTape
open Air.Flat Semantics Machine Export NativeShard SpatialReads

/-- Generate the complete 130-table native shard from just the public context and proposed execution labels. -/
@[expose] def compileBoundary? (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) :
    Option (EnsembleWitness (Payload.assembly ctx)) := do
  let witness ← compileHintPeaks? ctx events
  Payload.schedule? ctx witness

end SP1Clean.TraceGen.SparseTape
