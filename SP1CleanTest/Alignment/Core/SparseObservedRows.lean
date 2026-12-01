import SP1Clean.Export.SparseObservedRows
import SP1CleanTest.Alignment.Core.SparseQueueRows

/-! # Executing the complete observed supervisor on a mixed WRITE shard

The guest writes the same unaligned two-byte buffer to a direct hint, a hook, and stdout.
The hook returns an empty hint, a nine-byte hint and a final one-byte hint. Inspecting the
physical stream-block messages checks both occupied lanes of the longer hint and the
reverse allocation order. The original supervisor's Byte providers pay the full observer.
-/

namespace SP1CleanTest.Alignment.Core.SparseObservedRows
open Circuit Air.Flat SP1Clean SP1Clean.Semantics SP1Clean.TraceGen SP1Clean.Export SP1Clean.WriteEffects
open SP1CleanTest.Alignment.Core.SparseQueueRows (image events)

private abbrev F := ZMod SP1Prime
private def guest : Bytes := [9, 7]
private def longHint : Bytes := [11, 12, 13, 14, 15, 16, 17, 18, 19]
private def replies : List Bytes := [[], longHint, [42]]

private def source : ExecutionSnapshot :=
  { SparseQueueRows.source with host.replies := [⟨⟨15,guest⟩,replies⟩] }

private def blocks (table : Table F) (dir : Channel.Direction) : List (Array F × Nat) :=
  table.interactions.filterMap fun i =>
    if i.channel.name == (blockChannel (p := SP1Prime)).name && i.direction == dir && i.mult != 0 then
      some (i.msg, i.mult.val)
    else none

private def message (b : StreamBlock F) : Array F × Nat := ((toElements b).toArray, 1)

/-- Compare the actual paid block messages, including owner, occupied lanes and reader count. -/
private def blockReads (suffix : List (Table F)) : Option Bool := do
  let groups ← suffix[9]?
  let fixed ← suffix[12]?
  let words ← suffix[18]?
  let stdout := encodeBlock (p := SP1Prime) .stdout guest 0
  let direct := message {stdout with stream := 14, reply := Address.ofNat 2}
  let request := message (encodeBlock (.request 0) guest 0)
  let first := message (encodeBlock (.returned 0 1) longHint 0)
  let last := message (encodeBlock (.returned 0 1) longHint 1)
  let short := message (encodeBlock (.returned 0 2) [42] 0)
  return blocks groups .pull == [direct, request, message stdout] &&
    blocks fixed .push == [message stdout, request, first, last, short] &&
    blocks words .push == [direct] && blocks words .pull == [short, first, last]

private def physical? : Option (Nat × Nat × Bool × Bool × Bool × Bool) := do
  let target ← source.replayNative? (FormalModel.Shard.policy SP1Prime image) image.program events
  guard (target.host.io.hints == replies ++ [guest] && target.host.stdout == guest && target.host.replies.isEmpty)
  let ctx : InstalledAssembly.Context := ⟨image,source,target,default,InstalledAssembly.fixedProviderPreset⟩
  let result ← SparseTape.observed? ctx events
  let suffix := result.suffix
  let original := result.original
  let registry := suffix.map (·.component.circuit.name) == (WriteObservationAssembly.tables source target).map (·.circuit.name)
  let correctBlocks ← blockReads suffix
  let originalBytes := WriteGeneratedByteClients.collect image source target original.finish (.empty F) ctx.header original.tables
  let extraBytes := suffix.flatMap (fun t => t.interactions.filter (fun i => i.channel.name == (Channels.byteChannel (p := SP1Prime)).name))
  let residual := Soundness.ByteProviderDemand.tally originalBytes
  return (original.tables.length,suffix.length,registry,correctBlocks,!residual.isEmpty,(residual.addInteractions extraBytes).isEmpty)

/-- All 117 physical tables are present. The original part carries a nonzero Byte surplus
which the real observer consumes exactly. -/
example : physical? = some (98,19,true,true,true,true) := by native_decide

end SP1CleanTest.Alignment.Core.SparseObservedRows
