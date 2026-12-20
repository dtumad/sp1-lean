module

public import SP1Clean.Export.WriteSplitSourceLedgers
public import SP1Clean.Export.SpatialReadInstallation

/-! # The physical WRITE block and its paid local protocols

The five replaced roles and two appended roles expose their physical padded counts
before the final shard-wide ledger projections.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness TraceGen Machine FormalModel.Shard
open WriteProbe WriteProbe.AccessInventory

/-- The five original packet consumers and suppliers, the quiet opening and its fixed source. -/
structure Block where
  /-- Temporal versions backed by the original physical Memory publishers. -/
  point : Table SP1Field
  /-- Version reads for the packet length and aligned buffer words. -/
  probe : Table SP1Field
  /-- Packet headers recovered from the authenticated length reads. -/
  packet : Table SP1Field
  /-- Buffer spans connecting packet headers to the word cursor. -/
  spans : Table SP1Field
  /-- Aligned word reads and their successive cursor positions. -/
  words : Table SP1Field
  /-- Counted versions of unchanged words over a gap in ordered Memory. -/
  opening : Table SP1Field
  /-- Aligned source-word membership table for the opening rows. -/
  fixed : Table SP1Field

/-- The native order of the five existing observer roles. -/
@[expose] def Block.previous (b : Block) := [b.point,b.probe,b.packet,b.spans,b.words]

/-- The two additional roles after the ordered native shard. -/
@[expose] def Block.added (b : Block) := [b.opening,b.fixed]

/-- Local proof obligations of the actual seven generated tables, including all publisher
occurrences on the original temporal channel and the aligned-word snapshot source. -/
structure Block.Certified (b : Block) (ctx : InstalledAssembly.Context) (original : Source → Table SP1Field)
    (registered : ∀ id, (original id).component = AccessInventory.original id) : Prop where
  previous_roles : b.previous.map Table.component = packetComponents
  added_roles : b.added.map Table.component = extra ctx
  rows : ∀ t ∈ b.previous ++ b.added, t.Constraints ∧ t.Guarantees
  readback : CheckedLedger (AccessInventory.ledger original registered b.point) (b.point.length + (records original).length)
  versions : CheckedLedger (b.point.interactionsWith versionChannel.toRaw ++ b.opening.interactionsWith versionChannel.toRaw ++
    b.probe.interactionsWith versionChannel.toRaw) (b.point.length + b.opening.length + b.probe.length)
  reads : CheckedLedger (b.probe.interactionsWith readChannel.toRaw ++ b.packet.interactionsWith readChannel.toRaw ++ b.words.interactionsWith readChannel.toRaw)
    (b.probe.length + b.packet.length + b.words.length)
  headers : CheckedLedger (b.packet.interactionsWith WritePacket.channel.toRaw ++ b.spans.interactionsWith WritePacket.channel.toRaw) (b.packet.length + b.spans.length)
  buffer : CheckedLedger (b.spans.interactionsWith WriteBuffer.channel.toRaw ++ b.words.interactionsWith WriteBuffer.channel.toRaw) (2 * (b.spans.length + b.words.length))
  fixedWords : let ch := (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).channel.toRaw
    CheckedLedger (b.fixed.interactionsWith ch ++ b.opening.interactionsWith ch)
      ((QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).height + b.opening.length)

end SP1Clean.Export.NativeShard.SpatialReads
