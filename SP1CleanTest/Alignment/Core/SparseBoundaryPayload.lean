module

import SP1CleanTest.Alignment.Core.SparseHintPeakRows
import SP1CleanTest.Alignment.Core.SparseSpatialCells
public import SP1Clean.Export.ShardExecutionChain
public import SP1Clean.Export.BoundaryPayloadSchedule
public import SP1Clean.Export.BoundaryPayloadTape
public import SP1CleanTest.Alignment.Core.SparseObservedRows

/-! # End-to-end execution labels and complete signed payload rows

The mixed shard pops an empty hint, allocates two bytes directly, consumes a hook reply
and writes the same two bytes to stdout. Its zero-valued RAM transfer and host debit share
one retirement. An empty shard preserves the original carried memory and host state.
-/

public section

open Clean hiding Table

namespace SP1CleanTest.Alignment.Core.SparseBoundaryPayload
open Circuit Air.Flat SP1Clean SP1Clean.Machine SP1Clean.Semantics SP1Clean.TraceGen SP1Clean.Export SP1Clean.BoundaryPayload
open SP1Clean.Export.NativeShard.SpatialReads
open SP1CleanTest.Alignment.Core.SparseQueueRows (image events)
open SP1CleanTest.Alignment.Core.SparseObservedRows (source)

private def summaries (table : Table SP1Field) : List (Nat × Nat × Nat × Nat) :=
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

/-- Split through the hint and WRITE traffic, checking every shard's compiler output and complete
boundary. The first cut and the last two cuts exercise identity shards at both ends of the tape. -/
private def checkPartition (events : List ExecutionEvent) : Bool := Id.run do
  let some target := source.replayNative? (FormalModel.Shard.policy SP1Prime image) image.program events | return false
  let ctx : InstalledAssembly.Context := ⟨image,source,target,default,InstalledAssembly.fixedProviderPreset⟩
  let cuts := [0,3,6,100,0]
  let some pieces := Payload.partition? ctx events cuts | return false
  let some shards := Payload.compilePartition? ctx events cuts | return false
  let mut prior := source
  for ((localCtx,labels),shard) in pieces.zip shards do
    unless prior.equivalent localCtx.source do return false
    let some w := SparseTape.compileBoundary? localCtx labels | return false
    unless Payload.checkExecution localCtx w labels && w.heights == shard.heights &&
        toElements w.publicInput == toElements shard.header do return false
    prior := localCtx.target
  let records := Payload.coreCommitments ctx.commitments shards
    (Payload.withCoordinates (fun _ => SP1PublicValues.decode .base (.replicate 187 0)))
  unless Payload.opensCoordinates shards records do return false
  unless FormalModel.StockExecutionChain.scan (Payload.snapshotCoordinates source) records ==
      some (Payload.snapshotCoordinates target) do return false
  let shifted := records.map fun v => {v with prev_exit_code := 9, exit_code := 9}
  if Payload.opensCoordinates shards shifted then return false
  unless FormalModel.StockCommitmentChain.check ctx.commitments (pieces.map Prod.snd) records do return false
  return pieces.map (fun piece => piece.2.length) == [0,3,6,4,0,0] && shards.length == pieces.length &&
    pieces.flatMap Prod.snd == events && prior.equivalent target &&
    (Payload.compilePartition? ctx events.reverse [3]).isNone

set_option compiler.extract_closed false in
/-- Run the mixed and empty shards, partition and component checks on demand in the compiled
boundary suite. Disabling closed-term extraction keeps the work inside each timed call. -/
def checks : List (String × (Unit → Bool)) := [
  ("partition", fun _ => checkPartition events),
  -- Four retirements carry five contributions, including a zero-change RAM word. Reject
  -- a permutation of the submitted execution labels on this same physical witness.
  ("mixed", fun _ => checkCase events [1,4,8,4,1]
    [(273,2,8,0),(833,1,0,10),(1105,1,8,0),(1377,1,0,2)] 1378 events.reverse),
  -- No dynamic rows, one zero-rank endpoint. Reject an inserted ordinary retirement.
  ("empty", fun _ => checkCase [] [0,0,0,0,1] [] 0 [.ordinary]),
  ("observed_rows", fun _ => SparseObservedRows.observed_rows events),
  ("measured_peaks", fun _ => SparseHintPeakRows.measured_peaks events),
  ("observed_cells", fun _ => SparseSpatialCells.observed_cells events)]

end SP1CleanTest.Alignment.Core.SparseBoundaryPayload
