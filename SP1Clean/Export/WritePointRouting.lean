module

public import SP1Clean.Export.WriteMixedSupplyBounds
public import SP1Clean.Proofs.Completeness.WritePointReads
import ToClean.Air.DemandHeightInterval
import SP1Clean.Export.WriteMixedSupplyCapacity

/-! # Routing x12 and touched WRITE words through their temporal predecessors

The original Memory stream supplies the ordinary, syscall, hint and refresh accesses.
The boundary adds x12 exactly when there is a WRITE packet. Every touched buffer read
selects its original predecessor or finalizer without adding its address to the boundary.
-/

public section

open Clean

namespace SP1Clean.Export.WriteMixedSourceTables

open Circuit Air.Flat Semantics Machine TraceGen Soundness FormalModel.Shard
open WriteBuffer WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets)

include collected

/-- The temporal half of the released WRITE demand has a successful deterministic route
through the 31 physical Memory publishers. Its probes recover exactly those original reads,
in packet order, including repeated x12 and shared RAM requests. -/
theorem point_route (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let stream := MixedMemoryHistory.stream image source events rows
    let batch := packetRows (p := SP1Prime) events packets
    let sourceRows := Counted.live (records (sourcesForKeys run routed data hint (registerRequests (!batch.isEmpty))))
    let reads := batch.flatMap (PacketRows.pointReads (QuietWordIntervals.touchedCells stream))
    ∃ requests, Counted.route? sourceRows reads = some requests ∧
      (Counted.probes sourceRows requests).map Inputs.read = reads := by
  intro stream batch sourceRows reads
  obtain ⟨requests,route⟩ := Counted.route?_exists sourceRows reads (by
    intro read occurrence
    obtain ⟨packet,member,selected⟩ := List.mem_flatMap.mp occurrence
    obtain ⟨actual,present⟩ := pointRead_at run.1 collected stream member selected
    exact funded_at_keys run routed data hint collected _ actual present)
  exact ⟨requests,route,(Counted.route?_spec _ _ route).2⟩

/-- The point supplier and probe tables are valid at the native limits. The source ledger and
temporal-version ledger balance even when many packets use the same source occurrence. -/
theorem point_tables (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let stream := MixedMemoryHistory.stream image source events rows
    let batch := packetRows (p := SP1Prime) events packets
    let keys := registerRequests (!batch.isEmpty)
    let original := sourcesForKeys run routed data hint keys
    let sourceRows := Counted.live (records original)
    let touched := QuietWordIntervals.touchedCells stream
    let reads := batch.flatMap (PacketRows.pointReads touched)
    ∃ requests, Counted.route? sourceRows reads = some requests ∧
      ∃ hs hq, let supply := Counted.table (Counted.allocated sourceRows requests) data hs
        let inputs := Counted.probes sourceRows requests
        let probe := WriteProbe.table inputs data hq
        supply.Constraints ∧ supply.Guarantees ∧ probe.Constraints ∧ probe.Guarantees ∧
        LogUpBalanced (AccessInventory.ledger original (sourcesForKeys_registered run routed data hint keys) supply) ∧
        LogUpBalanced (supply.interactionsWith versionChannel.toRaw ++ probe.interactionsWith versionChannel.toRaw) ∧
        inputs.map Inputs.read = reads ∧ WitnessGeneration.demandHeight inputs.length ≤ 2^28 := by
  intro stream batch keys original sourceRows touched reads
  obtain ⟨requests,route,emitted⟩ := point_route run routed collected data hint
  have length : (Counted.probes sourceRows requests).length = reads.length := by
    simpa only [List.length_map] using congrArg List.length emitted
  have parts := (pointReads_partition touched batch).length_eq
  simp only [List.length_append,List.length_map] at parts
  have ticks := run.1.2.2.1 .ticks
  rw [run.1.1.2.resources_ticks] at ticks
  have full := readDemand_height (p := SP1Prime) run.1.1.2 collected ticks (run.1.2.2.1 .readBytes)
  have small : WitnessGeneration.demandHeight (Counted.probes sourceRows requests).length ≤ 2^28 := by
    rw [length]
    have subset : reads.length ≤ (readDemand batch).length := Nat.le.intro parts
    exact (WitnessGeneration.demandHeight_mono subset).trans full
  have hs : WitnessGeneration.demandHeight (Counted.allocated sourceRows requests).length ≤ UInt64.size := by
    simpa only [Counted.allocated,List.length_ofFn] using sourcesForKeys_supply_fit run routed data hint keys
  have hq := small.trans (by decide : 2^28 ≤ UInt64.size)
  obtain ⟨sc,sg,pc,pg,paid,versions,ordered,_⟩ := Counted.physical_tables original
    (sourcesForKeys_registered run routed data hint keys) (fun id => (sourcesForKeys_valid run routed data hint keys id).1)
    (sourcesForKeys_bounded run routed data hint keys) reads route data hs hq
  exact ⟨requests,route,hs,hq,sc,sg,pc,pg,paid,versions,ordered,small⟩

end SP1Clean.Export.WriteMixedSourceTables
