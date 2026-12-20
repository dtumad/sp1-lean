module

public import SP1Clean.Proofs.Completeness.WritePacketWordSpan
public import SP1Clean.Proofs.Completeness.QuietWordIntervals
import SP1Clean.Math.WordEquality

/-! # The untouched part of the released WRITE word demand

Filtering a genuine packet by the original Memory trace gives an exact ordered list
of read receipts. The source snapshot determines every retained word at its Sail cut.
-/

public section

namespace SP1Clean.WriteBuffer

open Semantics Machine TraceGen FormalModel.Shard
open PacketRows (footprint)

/-- The complete receipt of an untouched cell in the incoming snapshot. -/
@[expose] def cellReceipt (memory : ByteMemory) (point : fields 3 SP1Field × ℕ) : WriteProbe.Read SP1Field :=
  ⟨Address.ofNat (8 * point.2),point.1,Word.ofBitVec64 (memory.readWord (8 * point.2))⟩

/-- A real word read at an untouched RAM address is equal in all columns to its fixed receipt. -/
private theorem quiet_step {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some mixed)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets)
    {packet : PacketRows SP1Field} (member : packet ∈ packetRows events packets) {s : Step SP1Field} (used : s ∈ packet.steps)
    (absent : Address.toNat s.read.key / 8 ∉ QuietWordIntervals.touchedCells (MixedMemoryHistory.stream image source events mixed)) :
    s.read = cellReceipt source.sail.memory (packet.span.header.clock,Address.toNat s.read.key / 8) := by
  have demand : (packet.cut,s.read) ∈ readDemand (packetRows events packets) := List.mem_flatMap.mpr
    ⟨packet,member,List.mem_map.mpr ⟨s.read,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s,used,rfl⟩),rfl⟩⟩
  obtain ⟨call,current,frontier,loc,_,_,_,atCut,validKey,key,_,word,observed⟩ := readDemand_at run collected demand
  have fits : loc.busAddress < 2^48 := by rcases validKey with reg | ram; omega; exact ram.2.1
  have natural : Address.toNat s.read.key = loc.busAddress := (congrArg Address.toNat key).trans (Address.toNat_ofNat _ fits)
  have inKeys : Address.toNat s.read.key ∈ packet.steps.map (fun t => Address.toNat t.read.key) := List.mem_map.mpr ⟨s,used,rfl⟩
  rw [footprint_keys run collected member] at inKeys
  obtain ⟨index,inside,same⟩ := List.mem_map.mp inKeys
  have floor := ((footprint packet).mem_cells_iff_range index).mp inside
  have guest := (footprint_of_packet run collected member).1
  cases loc with
  | reg reg =>
    have small := reg.isLt
    change Address.toNat s.read.key = reg.toNat at natural
    omega
  | ram cell =>
    change Address.toNat s.read.key = cell.toNat * 8 at natural
    have indexEq : Address.toNat s.read.key / 8 = cell.toNat := by omega
    rw [indexEq] at absent ⊢
    have canonical : (MemLoc.ram cell).CanonicalAddress := ⟨by omega,fits⟩
    have held := QuietWordIntervals.untouched_at_cut run routed atCut cell canonical absent
    have sample := Option.some.inj (observed.symm.trans held)
    rw [Nat.mul_comm cell.toNat 8] at sample
    have value := Word.eq_of_toBitVec64_eq word (Word.isU64_ofBitVec64 _)
      (sample.trans (Word.toBitVec64_ofBitVec64 _).symm)
    have address : s.read.key = Address.ofNat (8 * cell.toNat) := by simpa only [MemLoc.busAddress,Nat.mul_comm cell.toNat 8] using key
    change WriteProbe.Read.mk s.read.key s.read.clock s.read.value = _
    rw [address,step_clock run collected member used,value]
    rfl

private theorem select_receipts {α β γ : Type} (rows : List α) (cells : List β)
    (key : α → β) (read : α → γ) (fixed : β → γ) (keep : β → Bool)
    (keys : rows.map key = cells) (point : ∀ r ∈ rows, keep (key r) → read r = fixed (key r)) :
    (rows.filter (fun r => keep (key r))).map read = (cells.filter keep).map fixed := by
  rw [← keys,List.filter_map,List.map_map]
  apply List.map_congr_left
  intro r member
  exact point r (List.mem_filter.mp member).1 (List.mem_filter.mp member).2

/-- Selecting only words whose RAM cells have no original Memory event preserves their
multiplicities, packet clock and full Sail values, in the released word order. -/
theorem quiet_packet_receipts {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some mixed)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets)
    {packet : PacketRows SP1Field} (member : packet ∈ packetRows events packets) :
    let touched := QuietWordIntervals.touchedCells (MixedMemoryHistory.stream image source events mixed)
    (packet.steps.filter (fun s => decide (Address.toNat s.read.key / 8 ∉ touched))).map Step.read =
      ((footprint packet).cells.filter (fun i => decide (i ∉ touched))).map
        (fun i => cellReceipt source.sail.memory (packet.span.header.clock,i)) := by
  intro touched
  apply select_receipts packet.steps (footprint packet).cells (fun s => Address.toNat s.read.key / 8) Step.read
    (fun i => cellReceipt source.sail.memory (packet.span.header.clock,i)) (fun i => decide (i ∉ touched))
  · have divide (keys : List ℕ) : (keys.map (8 * ·)).map (· / 8) = keys := by
      simp [List.map_map,Function.comp_def,Nat.mul_comm 8]
    exact (List.map_map ..).symm.trans ((congrArg (List.map (· / 8)) (footprint_keys run collected member)).trans (divide _))
  · exact fun _ used quiet => quiet_step run routed collected member used (of_decide_eq_true quiet)

end SP1Clean.WriteBuffer
