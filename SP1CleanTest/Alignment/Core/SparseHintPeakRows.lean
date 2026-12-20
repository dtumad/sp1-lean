module

meta import SP1Clean.Export.SparseHintPeakRows
meta import SP1CleanTest.Alignment.Core.SparseObservedRows
import SP1Clean.Export.SparseHintPeakRows
public import SP1CleanTest.Alignment.Core.SparseObservedRows

/-! # Executing the live HINT peak compiler on a complete mixed tape

A direct WRITE prepends two bytes after an empty hint was consumed. The following hook
prepends a one-byte hint, a nine-byte hint and an empty hint in allocation order. Each
immutable pointer receives the count and byte length of its entire suffix.
-/

public section

open Clean hiding Table

namespace SP1CleanTest.Alignment.Core.SparseHintPeakRows
open Circuit Air.Flat SP1Clean SP1Clean.Semantics SP1Clean.TraceGen SP1Clean.Export SP1Clean.HintNodeOccupancy
open SP1CleanTest.Alignment.Core.SparseQueueRows (image events)
open SP1CleanTest.Alignment.Core.SparseObservedRows (source)

private def occurrences (table : Table SP1Field) (name : String) (direction : Channel.Direction) : List (Array SP1Field × Nat) :=
  table.interactions.filterMap fun i =>
    if i.channel.name == name && i.direction == direction then some (i.msg,i.mult.val) else none

private def receipt (pointer count bytes readers : Nat) : Array SP1Field × Nat :=
  ((toElements (Receipt.encode (p := SP1Prime) pointer ⟨count,bytes⟩)).toArray,readers)

def peaks? : Option Bool := do
  let target ← source.replayNative? (FormalModel.Shard.policy SP1Prime image) image.program events
  let ctx : InstalledAssembly.Context := ⟨image,source,target,default,InstalledAssembly.fixedProviderPreset⟩
  match SparseTape.compileHintPeaks? ctx events with
  | none => none
  | some w =>
    match w.tables[114]?, w.tables[123]?, w.tables[124]? with
    | some allocator, some incoming, some fresh =>
      let name := (channel (p := SP1Prime)).name
      let ticket := (nodeTicket (p := SP1Prime)).name
      let published := occurrences allocator ticket .push
      some (w.tables.length == 125 && published.length == 4 && published == occurrences fresh ticket .pull &&
        occurrences incoming name .push == [receipt 0 0 0 1,receipt 1 1 0 0] &&
        occurrences fresh name .pull == [receipt 0 0 0 1,receipt 2 1 2 1,receipt 3 2 3 1,receipt 4 3 12 1] &&
        occurrences fresh name .push == [receipt 2 1 2 1,receipt 3 2 3 1,receipt 4 3 12 1,receipt 5 4 12 0])
    | _, _, _ => none

/-- The unqueried final root still carries the complete four-hint, twelve-byte suffix. -/
theorem measured_peaks : peaks? = some true := by native_decide

end SP1CleanTest.Alignment.Core.SparseHintPeakRows
