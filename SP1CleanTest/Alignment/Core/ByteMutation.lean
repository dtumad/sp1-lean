/-
Authors: Devon Tuma
-/
module

import all SP1CleanTest.Alignment.Support.BoundaryPayloadExport
import SP1Clean.Export.BoundaryPayloadSchedule
import ToClean.Air.BalanceScan
import ToClean.Air.BalanceIndex

/-! # A multiplicity-only fault in the native eight-call byte ledger

Use the same guest and independent native witness as the boundary export
fixture. The mutation is applied to one producer after extracting the ledger.
This exercises weighted balance and its deterministic challenge scan in
isolation. It does not assert that a forged CPU witness passes any row gates.
-/

namespace SP1CleanTest.Core.ByteMutation
open Clean Air.Flat LogUpCircuit
open SP1Clean SP1Clean.Semantics SP1Clean.TraceGen SP1Clean.Export
open SP1CleanTest.Alignment.BoundaryPayloadExport (claim)

private def traffic? (hints : List Bytes) : Option (List (Interaction SP1Field)) := do
  let (events, target) ← claim.run? hints
  guard (claim.observes target.host events)
  let ctx : InstalledAssembly.Context :=
    ⟨claim.image, claim.boot hints, target, claim.commitments, claim.limits⟩
  let some witness := SparseTape.compileBoundary? ctx events | failure
  return witness.interactions

private def key : Array SP1Field := #[6, 0, 16, 0]

private def byte (row : Interaction SP1Field) : Bool := row.channel.name == "SP1Byte"

private def producer (weight : SP1Field) (row : Interaction SP1Field) : Bool :=
  byte row && row.direction == .push && row.msg == key && row.mult == weight

private def alter (row : Interaction SP1Field) : Interaction SP1Field :=
  if producer 240 row then { row with mult := 239 } else row

-- Preserve the ordered keys and zero-weight positions in the entire shard.
private def signature (row : Interaction SP1Field) :=
  (row.channel.name, row.direction, row.msg, row.mult == 0)

-- A fixed nonconstant linear form exercises all four message coordinates.
private def scan? (rows : List (Interaction SP1Field)) : Option SP1Field := do
  let input ← pack? (Channels.byteChannel (p := SP1Prime)).toRaw rows.length rows
  return Fingerprint.check input fun i => if i.val == 0 then 1 else -(i.val : SP1Field)

/-- Replay the eight-call guest. Every key, direction and zero occurrence
stays in place when the unique producer count changes from 240 to 239.
The exact check and the fixed-challenge scan must both detect the deficit. -/
public def check (_ : Unit) : Bool := Id.run do
  let some ledger := traffic? [[42, 7]] | return false
  let altered := ledger.map alter
  let rows := ledger.filter byte
  let changed := altered.filter byte
  let some original := scan? rows | return false
  let some mutated := scan? changed | return false
  return ledger.length == 3255 && ledger.countP (·.mult == 0) == 1676 &&
    ledger.map signature == altered.map signature &&
    rows.length == 990 && rows.countP (·.mult == 0) == 292 &&
    rows.countP (producer 240) == 1 && changed.countP (producer 239) == 1 &&
    (rows.foldl ChannelTotals.add {}).balanced && !(changed.foldl ChannelTotals.add {}).balanced &&
    balanceOf rows key == 0 && balanceOf changed key == -1 && original == 0 && mutated != 0

end SP1CleanTest.Core.ByteMutation
