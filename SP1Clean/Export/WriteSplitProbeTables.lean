module

public import SP1Clean.Export.WritePointRouting
public import SP1Clean.Proofs.Completeness.WriteQuietReceiptBalance
import SP1Clean.Proofs.Completeness.WriteProbeBatchLedger

/-! # One WRITE probe table funded by temporal and interval sources

The two publishers share the original register/RAM key inventory. The combined probe table
pads the actual number of x12 and buffer reads once. Every version has its opposite occurrence
and every projected read retains its key, clock, value and multiplicity at the packet boundary.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteMixedSourceTables

open Circuit Air.Flat Semantics Machine TraceGen Soundness FormalModel.Shard
open WriteBuffer WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary

private theorem joint_versions (ls rs : Table SP1Field) (left right : List (Inputs SP1Field)) (data : ProverData SP1Field) (hl hr hj)
    (paidLeft : LogUpBalanced (ls.interactionsWith versionChannel.toRaw ++
      (WriteProbe.table left data hl).interactionsWith versionChannel.toRaw))
    (paidRight : LogUpBalanced (rs.interactionsWith versionChannel.toRaw ++
      (WriteProbe.table right data hr).interactionsWith versionChannel.toRaw)) :
    LogUpBalanced (ls.interactionsWith versionChannel.toRaw ++ rs.interactionsWith versionChannel.toRaw ++
      (WriteProbe.table (left ++ right) data hj).interactionsWith versionChannel.toRaw) := by
  intro msg
  have l := paidLeft msg
  have r := paidRight msg
  rw [balanceOf_append] at l r
  rw [balanceOf_append,balanceOf_append,((joint_ledgers left right data hl hr hj).2.2 msg).1]
  linear_combination l + r

/-- The original 31 Memory publishers and the quiet-opening table together fund one complete
read table. Both supplier tables are valid. Its raw version ledger balances and its read receipts
permute to precisely the released x12 and RAM reads, including repeated messages. -/
theorem split_probe_tables {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some mixed)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let stream := MixedMemoryHistory.stream image source events mixed
    let touched := QuietWordIntervals.touchedCells stream
    let batch := packetRows (p := SP1Prime) events packets
    let keys := registerRequests (!batch.isEmpty)
    let terminals := SparseBoundary.terminals source.sail.memorySnapshot stream keys data hint
    let openings := QuietOpening.packetOpenings source.sail.memory touched (terminals.map Terminal.key).toArray batch
    let quiet := openings.flatMap QuietOpening.PacketOpening.probes
    let original := sourcesForKeys run routed data hint keys
    let physical := Counted.live (records original)
    ∃ requests, Counted.route? physical (batch.flatMap (PacketRows.pointReads touched)) = some requests ∧
      ∃ hs ho hj,
        let supply := Counted.table (Counted.allocated physical requests) data hs
        let opening := QuietOpening.table source.sail.memory (openings.map QuietOpening.PacketOpening.supply) data ho
        let inputs := Counted.probes physical requests ++ quiet
        let probe := WriteProbe.table inputs data hj
        supply.Constraints ∧ supply.Guarantees ∧ opening.Constraints ∧ opening.Guarantees ∧
        probe.Constraints ∧ probe.Guarantees ∧
        LogUpBalanced (AccessInventory.ledger original (sourcesForKeys_registered run routed data hint keys) supply) ∧
        LogUpBalanced (supply.interactionsWith versionChannel.toRaw ++ opening.interactionsWith versionChannel.toRaw ++
          probe.interactionsWith versionChannel.toRaw) ∧
        (inputs.map Inputs.read).Perm ((readDemand batch).map Prod.snd) ∧
        WitnessGeneration.demandHeight inputs.length = WitnessGeneration.demandHeight (readDemand batch).length ∧
        WitnessGeneration.demandHeight inputs.length ≤ 2^28 := by
  intro stream touched batch keys terminals openings quiet original physical
  obtain ⟨requests,route,hs,hp,sc,sg,_,_,sources,pointVersions,emitted,_⟩ := point_tables run routed collected data hint
  let point := Counted.probes physical requests
  have receipt : ((point ++ quiet).map Inputs.read).Perm ((readDemand batch).map Prod.snd) := by
    rw [List.map_append,emitted]
    exact ((QuietOpening.compiled_receipts run.1 routed collected data hint).append_left _).trans (pointReads_partition touched batch)
  have length : (point ++ quiet).length = (readDemand batch).length := by
    simpa only [List.length_map] using receipt.length_eq
  have ticks := run.1.2.2.1 .ticks
  rw [run.1.1.2.resources_ticks] at ticks
  have small : WitnessGeneration.demandHeight (point ++ quiet).length ≤ 2^28 := by
    rw [length]
    exact readDemand_height (p := SP1Prime) run.1.1.2 collected ticks (run.1.2.2.1 .readBytes)
  have hj := small.trans (by decide : 2^28 ≤ UInt64.size)
  have honest (q : Inputs SP1Field) (present : q ∈ point ++ quiet) : WriteProbe.ProverAssumptions q := by
    rcases List.mem_append.mp present with temporal | spatial
    · exact (Counted.route?_spec physical _ route).1 q temporal
    · obtain ⟨o,used,probe⟩ := List.mem_flatMap.mp spatial
      exact (QuietOpening.packetOpening_reads run.1 routed collected data hint o used).1 q probe
  obtain ⟨checked,guarantees⟩ := WriteProbe.table_complete honest data hj
  obtain ⟨ho,hq,_,_,_,_,quietVersions⟩ := QuietOpening.compiled_probes run.1 routed collected data hint
  obtain ⟨_,_,oc,og,_⟩ := QuietOpening.compiled_table run.1 routed collected data hint
  exact ⟨requests,route,hs,ho,hj,sc,sg,oc,og,checked,guarantees,sources,
    joint_versions _ _ point quiet data hp hq hj pointVersions quietVersions,receipt,congrArg _ length,small⟩

end SP1Clean.Export.WriteMixedSourceTables
