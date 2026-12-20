module

public import SP1Clean.Export.BoundaryPayloadMemoryReplay
import SP1Clean.Export.WriteReplayEffects

/-! # Actual CPU RAM writes stay in the represented window

A physical CPU push has a predecessor on a nonempty per-location walk. Its
first record is an actual word of the incoming Sail snapshot. Reading the first
octet of that word proves the entire aligned word index is in range.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore HostHintReadCPU
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
  {w : EnsembleWitness (assembly image source target final)}

/-- A posted RAM word in any genuine CPU event addresses a represented Sail cell. -/
theorem RealizedMemoryReplay.post_in_window {paths : MemoryPaths} (replay : RealizedMemoryReplay w paths)
    {e : ExecutionRow SP1Prime} (live : e ∈ LocalCore.executionRows (cpuCore w))
    {m : MemoryMsg SP1Field} (posted : m ∈ (eventFacts (cpuBoundary w).data (cpuWords w) e).memPushes)
    {cell : RamCell} (key : MemoryMsg.locOf m = .ram cell) : cell.toNat < 2^45 := by
  obtain ⟨prior, used⟩ := replay.cpu_push live posted
  rw [key] at used
  obtain ⟨_,_,all⟩ := replay
  rcases (all (.ram cell)).2.1 with ⟨_,_,empty⟩ | ⟨first,_,_,_,initial,_,_⟩
  · rw [empty] at used
    exact (List.not_mem_nil used).elim
  · have firstByte := byte_of_ramWord64?_eq_some (cell := cell) (state := source.sail.realize) initial (0 : Fin 8)
    simp only [SailSnapshot.realize,Fin.val_zero,Nat.add_zero] at firstByte
    rw [ByteMemory.toSailMemory_get?] at firstByte
    by_contra outside
    have above : ¬cell.baseAddr.toNat < 2^48 := by rw [RamCell.baseAddr_toNat]; omega
    rw [ite_eq_right above] at firstByte
    cases firstByte

end SP1Clean.Export.WriteObservationAssembly
