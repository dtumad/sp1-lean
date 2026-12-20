/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.BootSlotDemand
import SP1Clean.Proofs.Completeness.WriteCountedCost
import ToClean.Air.DemandHeightInterval

/-! # Public heights for physical WRITE packet tables

Each WRITE needs one header probe. Aligned word probes are charged to read
bytes and at most fourteen alignment bytes per packet. The same bound pays
for the untouched-word interval openings and the word decoders.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootExecution.SlotCapacity

open Circuit Air.Flat Semantics Machine FormalModel FormalModel.Shard TraceGen
open NativeShard NativeShard.SpatialReads WitnessGeneration
attribute [local irreducible] Payload.assembly HintPeaks.assembly SpatialReads.assembly OrderedGaps.assembly

open WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
  (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
  (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)

/-- Each WRITE consumes an event and at least 264 ticks. -/
@[expose] def writeCalls (limits : ResourceLimits) := min limits.events (limits.ticks / 264)

/-- One aligned read per eight bytes of the rounded packet footprint. -/
@[expose] def guestWords (limits : ResourceLimits) := (limits.readBytes + 14 * writeCalls limits) / 8

include execution in
theorem packetBounds {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets) :
    packets.length ≤ writeCalls ctx.limits ∧ WriteObservations.wordProbes packets ≤ guestWords ctx.limits := by
  have run := execution.1.1
  obtain ⟨bytes,ticks,words⟩ := WriteObservations.packets_cost run.1.2 collected
  have tickLimit := run.2.2.1 .ticks
  rw [run.1.2.resources_ticks] at tickLimit
  have reads : WriteObservations.requestedBytes packets ≤ ctx.limits.readBytes := bytes.le.trans (run.2.2.1 .readBytes)
  have calls : packets.length ≤ writeCalls ctx.limits := by
    apply le_min ((WriteObservations.packets_length collected).le.trans (List.countP_le_length.trans run.work.1))
    exact (Nat.le_div_iff_mul_le (by decide)).mpr ((Nat.mul_comm ..) ▸ ticks.trans tickLimit)
  unfold guestWords
  exact ⟨calls,by omega⟩

private def packetBudget (limits : ResourceLimits) (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 2^30
  | 1 => demandHeight (guestWords limits + writeCalls limits)
  | 2 | 3 => demandHeight (writeCalls limits)
  | _ => demandHeight (guestWords limits)

private def packetTable (b : Block) (i : Fin 6) : Table SP1Field :=
  [b.point,b.probe,b.packet,b.spans,b.words,b.opening][i.val]'i.isLt

include execution preset in
private theorem packetCosts {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (b : Block) :
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      execution.1.mono (InstalledAssembly.nativeBounds preset)
    let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
    let keys := registerRequests (!batch.isEmpty)
    let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
    let ends := terminals ctx.source.sail.memorySnapshot stream keys data hint
    let original := WriteMixedSourceTables.sourcesForKeys run routed data hint keys
    (splitBlock? ctx stream ends batch original data).map Subtype.val = some b →
    ∀ i, (packetTable b i).length ≤ packetBudget ctx.limits i := by
  intro run batch keys stream ends original computed i
  let touched := QuietWordIntervals.touchedCells stream
  let opens := QuietOpening.packetOpenings ctx.source.sail.memory touched (ends.map Terminal.key).toArray batch
  let physical := Counted.live (records original)
  obtain ⟨m,route,pkts,collect,built⟩ := WriteMixedSourceTables.split_packet_tables run data hint
  have sameMixed := Option.some.inj (route.symm.trans routed)
  subst m
  have samePackets := Option.some.inj (collect.symm.trans collected)
  subst pkts
  obtain ⟨requests,requested,hs,ho,hq,hp,hspan,hw,_,_,_,emitted,_⟩ := built
  obtain ⟨ids,selected,_⟩ := QuietOpening.inputs_source_funded ctx.source.sail.memory touched
    (ends.map Terminal.key).toArray batch data ho
  have scheduled := splitBlock?_of_route ctx stream ends batch original data requested hs ho hq hp hspan hw selected
  have eqn := Option.some.inj (computed.symm.trans scheduled)
  subst b
  obtain ⟨callBudget,wordBudget⟩ := packetBounds execution collected
  have calls : batch.length = packets.length :=
    (WriteBuffer.packetRows_length collected).trans (WriteObservations.packets_length collected).symm
  fin_cases i
  · exact (Counted.supply_height physical requests data hs).trans_le
      (WriteMixedSourceTables.point_source_capacity run routed (!batch.isEmpty) data hint).2.1
  · let rows := Counted.probes physical requests ++ opens.flatMap QuietOpening.PacketOpening.probes
    have size : rows.length = WriteObservations.wordProbes packets + packets.length :=
      (show rows.length = (WriteBuffer.readDemand batch).length by simpa only [List.length_map] using emitted.length_eq).trans
        (WriteBuffer.readDemand_length collected)
    have length := (Table.ofInputs_length (WriteProbe.component (p := SP1Prime)) (WriteProbe.physicalInputs rows) data
      ((WriteProbe.physicalInputs_length rows).trans_le hq) (fun _ => trivial)).trans (WriteProbe.physicalInputs_length rows)
    exact length.trans_le (demandHeight_mono (size.trans_le (Nat.add_le_add wordBudget callBudget)))
  · let rows := batch.map (fun r => WritePacket.fromHeader r.span.header)
    have size : rows.length = packets.length := (List.length_map ..).trans calls
    have length := (Table.ofInputs_length (WritePacket.component (p := SP1Prime)) (guardedRows (F := SP1Field) rows) data
      ((guardedRows_length _).trans_le hp) (fun _ => trivial)).trans (guardedRows_length (F := SP1Field) rows)
    exact length.trans_le (demandHeight_mono (size.trans_le callBudget))
  · change (WriteBuffer.spanTable (batch.map WriteBuffer.PacketRows.span) data hspan).table.length ≤ _
    rw [WriteBuffer.spanTable_length,List.length_map,calls]
    exact demandHeight_mono callBudget
  · change (WriteBuffer.wordTable (batch.flatMap WriteBuffer.PacketRows.steps) data hw).table.length ≤ _
    rw [WriteBuffer.wordTable_length]
    exact demandHeight_mono ((WriteBuffer.packetRows_words (p := SP1Prime) collected).trans_le wordBudget)
  · let rows := opens.map QuietOpening.PacketOpening.supply
    have length := (Table.ofInputs_length (QuietOpening.component (p := SP1Prime) ctx.source.sail.memory)
      (guardedRows (F := SP1Field) rows) data ((guardedRows_length _).trans_le ho) (fun _ => trivial)).trans
      (guardedRows_length (F := SP1Field) rows)
    exact length.trans_le (demandHeight_mono ((QuietOpening.inputs_le_words run.1 collected touched
      (ends.map Terminal.key).toArray).trans wordBudget))

/-- The five packet slots precede the observer suffix. The quiet opening follows it. -/
@[expose] def packetIndex (i : Fin 6) : Nat := if i.val = 5 then 118 else 98 + i.val

private theorem placed {base : EnsembleWitness (SpatialReads.withEventCounter ctx)} {b : Block} {original}
    (registered : Block.Placed b base original) (i : Fin 6) :
    base.heights[packetIndex i]? = some (packetTable b i).length := by
  have earlier (k : Nat) (small : k < 5) :
      (base.tables.map Table.table)[98 + k]? = (b.previous.map Table.table)[k]? := by
    rw [← registered.packet_cells,List.getElem?_take_of_lt small,List.getElem?_drop]
  have last : (base.tables.map Table.table)[118]? = some b.opening.table := by
    have eqn := congrArg (fun xs => xs[0]?) registered.opening_cells
    rw [List.getElem?_take_of_lt (by decide),List.getElem?_drop] at eqn
    exact eqn
  have cells : (base.tables.map Table.table)[packetIndex i]? = some (packetTable b i).table := by
    fin_cases i
    · exact earlier 0 (by decide)
    · exact earlier 1 (by decide)
    · exact earlier 2 (by decide)
    · exact earlier 3 (by decide)
    · exact earlier 4 (by decide)
    · exact last
  rw [heightAt, cells, Option.map_some]

/-- Temporal supply, joint probe, header, span, aligned packet rows and quiet opening. -/
def packet (i : Fin 6) : Rule where
  position := packetIndex i
  height c := packetBudget c.limits i
  covers := by
    intro c hs w preset built n found
    let ctx := context c w.hints w.native.target
    have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1
    obtain ⟨_,routed,_,collected,base,b,computed,rows⟩ := SpatialReads.compiled (ctx := ctx) run preset (.empty SP1Field) (.empty SP1Field)
    have retained := (extensions run preset (compileOpened?_rows built) (computed rfl rfl)).1
    have inside : 98 ≤ packetIndex i ∧ packetIndex i < 121 ∧ packetIndex i ≠ 109 := by fin_cases i <;> decide
    have bound := packetCosts (ctx := ctx) run preset routed collected (.empty SP1Field) (.empty SP1Field) b rows.scheduledBlock i
    have same := retained _ inside.1 inside.2.1 inside.2.2
    exact (Option.some.inj (found.symm.trans (same.trans (placed rows.placement i)))).trans_le bound

/-- A packet rule retains its physical position independently of its row budget. -/
theorem packet_position (i : Fin 6) : (packet i).position = packetIndex i := by rfl

/-- Octet decoding uses exactly the same padded height as the word buffer. -/
@[expose] def octets : Rule where
  position := 104
  height c := demandHeight (guestWords c.limits)
  covers := by
    intro c hs w preset built n found
    let ctx := context c w.hints w.native.target
    have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1
    obtain ⟨_,_,_,collected,_,_,computed,rows⟩ := SpatialReads.compiled (ctx := ctx) run preset (.empty SP1Field) (.empty SP1Field)
    have retained := (extensions run preset (compileOpened?_rows built) (computed rfl rfl)).1
    have same := retained 104 (by decide) (by decide) (by decide)
    exact (Option.some.inj (found.symm.trans (same.trans rows.heights.decoder))).trans_le
      (demandHeight_mono (packetBounds (ctx := ctx) run collected).2)

end SP1Clean.Export.BootExecution.SlotCapacity
