import SP1Clean.Export.BoundaryPayloadSchedule
import SP1Clean.Export.BoundaryPayloadTape
import SP1CleanTest.Alignment.Core.SparseObservedRows

/-! # End-to-end execution labels and complete signed payload rows

The mixed shard pops an empty hint, allocates two bytes directly, consumes a hook reply
and writes the same two bytes to stdout. Its zero-valued RAM transfer and host debit share
one retirement. An empty shard preserves the original carried memory and host state.
-/

namespace SP1CleanTest.Alignment.Core.SparseBoundaryPayload
open Circuit Air.Flat SP1Clean SP1Clean.Machine SP1Clean.Semantics SP1Clean.TraceGen SP1Clean.Export SP1Clean.BoundaryPayload
open SP1Clean.Export.NativeShard.SpatialReads
open SP1CleanTest.Alignment.Core.SparseQueueRows (image events)
open SP1CleanTest.Alignment.Core.SparseObservedRows (source)
private abbrev F := ZMod SP1Prime

private def summaries (table : Table F) : List (Nat × Nat × Nat × Nat) :=
  table.table.map fun cells =>
    let row := valueFromOffset Retirement 0 (table.environment cells)
    (Address.toNat row.clock, Address.toNat row.count, Address.toNat row.change.amounts.consumed,
      Address.toNat row.change.amounts.produced)

private def checkCase (labels : List ExecutionEvent) (suffixHeights : List Nat)
    (changes : List (Nat × Nat × Nat × Nat)) (rank : Nat) (wrong : List ExecutionEvent) : Bool := Id.run do
  let some target := source.replayNative? (FormalModel.Shard.policy SP1Prime image) image.program labels | return false
  let ctx : InstalledAssembly.Context := ⟨image,source,target,default,InstalledAssembly.fixedProviderPreset⟩
  let some witness := SparseTape.compileBoundary? ctx labels | return false
  let some retire := witness.tables[128]? | return false
  let some endTable := witness.tables[129]? | return false
  let [cells] := endTable.table | return false
  let endpoint := valueFromOffset Endpoints 0 (endTable.environment cells)
  return (toElements witness.publicInput) == (toElements ctx.header) && witness.tables.length == 130 && (witness.heights.drop 125) == suffixHeights &&
    summaries retire == changes && Address.toNat endpoint.1 == rank && endpoint.2 == 1 &&
    Payload.checkExecution ctx witness labels && !(Payload.checkExecution ctx witness wrong)

/-- Four physical retirement summaries carry five contributions, including a zero-change RAM word.
The genuine physical witness rejects changing the order of the submitted execution labels. -/
example : checkCase events [1,4,8,4,1] [(273,2,8,0),(833,1,0,10),(1105,1,8,0),(1377,1,0,2)]
    1378 events.reverse = true := by native_decide

/-- An empty execution has no dynamic signed rows and still pays its single zero-rank endpoint.
The exact-label checker rejects inserting an ordinary retirement at the same public boundary. -/
example : checkCase [] [0,0,0,0,1] [] 0 [.ordinary] = true := by native_decide

end SP1CleanTest.Alignment.Core.SparseBoundaryPayload
