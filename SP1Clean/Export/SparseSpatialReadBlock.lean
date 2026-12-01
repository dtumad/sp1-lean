import SP1Clean.Export.SpatialOriginalSlots
import SP1Clean.Export.SpatialReadBlock
import SP1Clean.Export.WriteSplitPacketTables
import ToClean.Air.ComputedReadCounts

/-! # Executable temporal and quiet WRITE probes

The original Memory publishers supply the temporal readback rows. The physical access stream
and incoming memory also determine every untouched interval and quiet probe. The fixed source's
reader counts come from the generated opening table's actual membership pulls.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary
private abbrev F := ZMod SP1Prime

/-- A computed read block carries its registration at the five replaced and two appended slots. -/
abbrev RegisteredBlock (ctx : InstalledAssembly.Context) :=
  {b : Block // b.previous.map Table.component = packetComponents ∧ b.added.map Table.component = extra ctx}

private theorem membership_component {Row : TypeMap} [ProvableType Row] {t : StaticTable F Row}
    {bound : t.height < UInt64.size} {client fixed : Table F} {data : ProverData F}
    (h : t.countedMembership? bound client data = some fixed) : fixed.component = t.component bound := by
  unfold StaticTable.countedMembership? at h
  obtain ⟨ids,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- Route the complete read batch. Quiet intervals and their exact predecessor/successor keys
come from the same ordered terminals used to populate the spatial Memory boundaries. -/
private def splitPhysical? (ctx : InstalledAssembly.Context) (stream : List MemoryHistoryAccess) (ends : List (Terminal F))
    (batch : List (WriteBuffer.PacketRows F)) (physical : List (Readback F)) (data : ProverData F) : Option (RegisteredBlock ctx) :=
  let memory := ctx.source.sail.memory
  let touched := QuietWordIntervals.touchedCells stream
  match Counted.route? physical (batch.flatMap (WriteBuffer.PacketRows.pointReads touched)) with
  | none => none
  | some requested =>
    let opens := QuietOpening.packetOpenings memory touched (ends.map Terminal.key).toArray batch
    let supply := Counted.allocated physical requested
    let openingInputs := opens.map QuietOpening.PacketOpening.supply
    let probes := Counted.probes physical requested ++ opens.flatMap QuietOpening.PacketOpening.probes
    let headers := batch.map fun r => WritePacket.fromHeader r.span.header
    let spans := batch.map WriteBuffer.PacketRows.span
    let words := batch.flatMap WriteBuffer.PacketRows.steps
    if fit : WitnessGeneration.demandHeight supply.length ≤ UInt64.size ∧
        WitnessGeneration.demandHeight openingInputs.length ≤ UInt64.size ∧ WitnessGeneration.demandHeight probes.length ≤ UInt64.size ∧
        WitnessGeneration.demandHeight headers.length ≤ UInt64.size ∧ WitnessGeneration.demandHeight spans.length ≤ UInt64.size ∧
        WitnessGeneration.demandHeight words.length ≤ UInt64.size then
      let opening := QuietOpening.table memory openingInputs data fit.2.1
      let src := QuietOpening.source (p := SP1Prime) memory
      match made : src.countedMembership? (WordIntervalReads.index_bound memory _) opening data with
      | none => none
      | some fixed =>
        let b : Block := ⟨Counted.table supply data fit.1, WriteProbe.table probes data fit.2.2.1,
          WritePacket.table headers data fit.2.2.2.1, WriteBuffer.spanTable spans data fit.2.2.2.2.1,
          WriteBuffer.wordTable words data fit.2.2.2.2.2, opening, fixed⟩
        some ⟨b, rfl, congrArg (fun c => [opening.component,c]) (membership_component made)⟩
    else none

/-- Generate both temporal and quiet supplies against the original publishers' physical records. -/
def splitBlock? (ctx : InstalledAssembly.Context) (stream : List MemoryHistoryAccess) (ends : List (Terminal F))
    (batch : List (WriteBuffer.PacketRows F)) (original : Source → Table F) (data : ProverData F) : Option (RegisteredBlock ctx) :=
  splitPhysical? ctx stream ends batch (Counted.live (records original)) data

/-- Certified temporal and fixed-word assignments recover the exact seven physical tables. -/
theorem splitBlock?_of_route (ctx : InstalledAssembly.Context) (stream : List MemoryHistoryAccess) (ends : List (Terminal F))
    (batch : List (WriteBuffer.PacketRows F)) (original : Source → Table F) (data : ProverData F) :
    let memory := ctx.source.sail.memory
    let touched := QuietWordIntervals.touchedCells stream
    let physical := Counted.live (records original)
    let opens := QuietOpening.packetOpenings memory touched (ends.map Terminal.key).toArray batch
    let src := QuietOpening.source (p := SP1Prime) memory
    ∀ {requested}, Counted.route? physical (batch.flatMap (WriteBuffer.PacketRows.pointReads touched)) = some requested →
    ∀ hs ho hq hp hspan hw,
    let opening := QuietOpening.table memory (opens.map QuietOpening.PacketOpening.supply) data ho
    ∀ {ids}, src.readers? (opening.interactionsWith src.channel.toRaw) = some ids →
    (splitBlock? ctx stream ends batch original data).map Subtype.val = some
      ⟨Counted.table (Counted.allocated physical requested) data hs,
       WriteProbe.table (Counted.probes physical requested ++ opens.flatMap QuietOpening.PacketOpening.probes) data hq,
       WritePacket.table (batch.map fun r => WritePacket.fromHeader r.span.header) data hp,
       WriteBuffer.spanTable (batch.map WriteBuffer.PacketRows.span) data hspan, WriteBuffer.wordTable (batch.flatMap WriteBuffer.PacketRows.steps) data hw,
       opening, src.buildMembership (WordIntervalReads.index_bound memory _) (fun i => ((ReaderCounts.counts ids)[i] : F)) data⟩ := by
  intro memory touched physical opens src requested routed hs ho hq hp hspan hw opening ids selected
  have actual : opening.component ∈ (assembly ctx).tables := List.mem_append_right _ List.mem_cons_self
  have fixed := src.countedMembership?_of_registered (assembly ctx) (WordIntervalReads.index_bound memory _) opening data
    actual List.mem_cons_self selected
  dsimp only [splitBlock?,splitPhysical?]
  rw [routed]
  dsimp only
  rw [dite_eq_left ⟨hs,ho,hq,hp,hspan,hw⟩]
  split
  · rename_i failed
    rw [fixed] at failed
    contradiction
  · rename_i result success
    cases Option.some.inj (fixed.symm.trans success)
    rfl

/-- Read each Memory publisher at its genuine position on the ordered physical witness. -/
def orderedSources (ctx : InstalledAssembly.Context) (ordered : EnsembleWitness (OrderedGaps.assembly ctx))
    (id : Source) : Table F :=
  ordered.tables[WriteSourceRegistry.position id]'(by rw [← ordered.same_length,OrderedGaps.table_count]; exact (publisherIndex id).isLt.trans (by decide))

/-- Replace the five packet roles on the ordered witness, append the quiet source and
opening, and count events from the retained ROM table. -/
def countedBlock? (ctx : InstalledAssembly.Context) (ordered : EnsembleWitness (OrderedGaps.assembly ctx))
    (stream : List MemoryHistoryAccess) (ends : List (Terminal F)) (batch : List (WriteBuffer.PacketRows F))
    (data : ProverData F) : Option (EnsembleWitness (withEventCounter ctx)) :=
  (splitBlock? ctx stream ends batch (orderedSources ctx ordered) data).map fun block =>
    ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx)
      (install ctx ordered block.val.previous block.val.added block.property.1 block.property.2) ctx.limits.events

/-- A successful block is installed with all its original and added tables in verifier order. -/
theorem countedBlock?_of_split (ctx : InstalledAssembly.Context) (ordered : EnsembleWitness (OrderedGaps.assembly ctx))
    (stream : List MemoryHistoryAccess) (ends : List (Terminal F)) (batch : List (WriteBuffer.PacketRows F))
    (original : Source → Table F) (data : ProverData F) {b : Block}
    (cells : ∀ id, (ordered.tables.map Table.table)[WriteSourceRegistry.position id]? = some (original id).table)
    (computed : (splitBlock? ctx stream ends batch original data).map Subtype.val = some b)
    (roles : b.previous.map Table.component = packetComponents) (added : b.added.map Table.component = extra ctx) :
    countedBlock? ctx ordered stream ends batch data = some (ProgramCounterInstallation.compile (assembly ctx)
      ctx.image (programSlot ctx) (install ctx ordered b.previous b.added roles added) ctx.limits.events) := by
  obtain ⟨built,hit,rfl⟩ := Option.map_eq_some_iff.mp computed
  have recordsEq := records_eq_of_arrays (orderedSources ctx ordered) original fun id => by
    have bound := (List.getElem?_eq_some_iff.mp (cells id)).1
    unfold orderedSources
    exact Option.some.inj (by simpa only [List.getElem?_map,List.getElem?_eq_getElem (by simpa using bound),Option.map_some] using cells id)
  have same : splitBlock? ctx stream ends batch (orderedSources ctx ordered) data = splitBlock? ctx stream ends batch original data := by
    unfold splitBlock?
    rw [recordsEq]
  rw [countedBlock?,same,hit]
  rfl

end SP1Clean.Export.NativeShard.SpatialReads
