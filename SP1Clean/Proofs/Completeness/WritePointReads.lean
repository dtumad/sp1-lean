module

public import SP1Clean.Proofs.Completeness.WritePacketWordSpan
public import SP1Clean.Proofs.Completeness.WriteQuietGap
public import Mathlib.Data.List.Perm.Basic

/-! # Partitioning the real WRITE demand by its physical source

Every packet keeps its x12 read. A RAM word enters the temporal predecessor route exactly
when the original Memory history touches its cell. The other reads retain the packet's
clock and value for the interval-opening route. Repeated requests remain separate.
-/

public section

namespace SP1Clean.WriteBuffer

variable {p : ℕ}

/-- The original predecessor supplies x12 and the touched guest words in packet order. -/
@[expose] def PacketRows.pointReads (touched : Finset ℕ) (packet : PacketRows (ZMod p)) : List (WriteProbe.Read (ZMod p)) :=
  packet.lengthRead :: (packet.steps.filter (fun s => decide (Address.toNat s.read.key / 8 ∈ touched))).map Step.read

/-- The two physical read lists account for precisely the complete ordered packet demand,
up to the permutation that collects reads from the same physical source. -/
theorem pointReads_partition (touched : Finset ℕ) (batch : List (PacketRows (ZMod p))) :
    (batch.flatMap (PacketRows.pointReads touched) ++
      batch.flatMap (fun packet => (packet.steps.filter (fun s => decide (Address.toNat s.read.key / 8 ∉ touched))).map Step.read)).Perm
      ((readDemand batch).map Prod.snd) := by
  rw [readDemand,List.map_flatMap]
  apply (List.flatMap_append_perm batch _ _).trans
  apply List.Perm.flatMap_left
  intro packet _
  have words := (List.filter_append_perm (fun s : Step (ZMod p) => decide (Address.toNat s.read.key / 8 ∈ touched))
    packet.steps).map Step.read
  simpa only [PacketRows.pointReads,PacketRows.reads,List.cons_append,List.map_cons,List.map_map,
    Function.comp_def,List.map_id_fun,decide_not,List.map_append] using words.cons packet.lengthRead

open Semantics Machine TraceGen Soundness FormalModel.Shard WriteProbe WriteProbe.SparseBoundary

private theorem touched_address (stream : List MemoryHistoryAccess) {i : ℕ}
    (touched : i ∈ QuietWordIntervals.touchedCells stream) :
    8 * i ∈ (memoryInitialEntries stream).map MemRecordEntry.addr := by
  rw [memoryInitialEntries_addresses]
  obtain ⟨loc, inStream, eq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp touched)
  cases loc with
  | reg _ => cases eq
  | ram cell =>
    exact List.mem_map.mpr ⟨.ram cell,inStream, by
      change cell.toNat * 8 = 8 * i
      rw [Option.some.inj eq,Nat.mul_comm]⟩

/-- Every temporal read occurs at its original cut and uses either an original Memory key
or the single mandatory x12 row. The physical key condition follows from the real packet. -/
theorem pointRead_at {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (run : AdmissibleExecution limits SP1Prime image source target events)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets)
    (stream : List MemoryHistoryAccess) {packet : PacketRows SP1Field} (member : packet ∈ packetRows events packets) {read : Read SP1Field}
    (selected : read ∈ packet.pointReads (QuietWordIntervals.touchedCells stream)) :
    (packet.cut,read) ∈ readDemand (packetRows events packets) ∧
    (Address.toNat read.key ∈ (memoryInitialEntries stream).map MemRecordEntry.addr ∨
      Address.toNat read.key ∈ registerRequests (!(packetRows (p := SP1Prime) events packets).isEmpty)) := by
  have full (original : read ∈ packet.reads) : (packet.cut,read) ∈ readDemand (packetRows events packets) :=
    List.mem_flatMap.mpr ⟨packet,member,List.mem_map.mpr ⟨read,original,rfl⟩⟩
  rcases List.mem_cons.mp selected with same | fromStep
  · subst read
    refine ⟨full (List.mem_cons_self ..),Or.inr ?_⟩
    have active : (packetRows (p := SP1Prime) events packets).isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem member)
    simp [registerRequests,active,PacketRows.lengthRead,Address.toNat_ofNat _ (by decide : 12 < 2^48)]
  · obtain ⟨s,used,rfl⟩ := List.mem_map.mp fromStep
    obtain ⟨original,touched⟩ := List.mem_filter.mp used
    refine ⟨full (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s,original,rfl⟩)),Or.inl ?_⟩
    have among : Address.toNat s.read.key ∈ packet.steps.map (fun step => Address.toNat step.read.key) :=
      List.mem_map.mpr ⟨s,original,rfl⟩
    rw [footprint_keys run collected member] at among
    obtain ⟨i,_,aligned⟩ := List.mem_map.mp among
    have hit := touched_address stream (of_decide_eq_true touched)
    have exactKey : 8 * (Address.toNat s.read.key / 8) = Address.toNat s.read.key := by omega
    exact exactKey ▸ hit

end SP1Clean.WriteBuffer
