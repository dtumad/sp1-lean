import SP1Clean.Export.WriteRealizedReplay
import SP1Clean.Export.WriteCpuMemory
import SP1Clean.FormalModel.Contracts.WriteQuietRange

/-! # Point and quiet versions on one realized Memory history

A quiet version covers aligned RAM keys strictly between two consecutive original
source ranks. Its fixed snapshot word agrees with the replay at every clock because
the original frontier and therefore its complete history at each such key are empty.
-/

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Semantics Soundness WriteProbe WriteSourceRegistry
private abbrev F := ZMod SP1Prime

variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State F}
    {w : EnsembleWitness (assembly image source target final)} {paths : MemoryPaths}

/-- A receipt attests the actual word held by this one history at its own key and clock. -/
def MemoryPaths.Reads (paths : MemoryPaths) (s : ExecutionSnapshot) (r : Read F) : Prop :=
  paths.wordAt s (keyLocation r.key) (Address.toNat r.clock) = some r.value.toBitVec64

/-- Original point versions serve the same read interpretation as spatial versions. -/
theorem RealizedMemoryReplay.point_version (replay : RealizedMemoryReplay w paths) {v : Version F}
    (origin : AccessInventory.Meaning (rawSource ((appended image source target final).project (observed w))) v) :
    v.Serves (paths.Reads source) := fun input checked same => replay.read (origin.serves input checked same)

/-- In the absence of an initial frontier record, the complete per-location walk is
empty and replay returns its realized incoming value at every clock. -/
theorem RealizedMemoryReplay.word_of_no_frontier (replay : RealizedMemoryReplay w paths) (loc : MemLoc)
    (missing : LocalCore.memoryInitialFrontier (cpuCore w) loc = none) (clock : ℕ) :
    paths.wordAt source loc clock = locContent source.sail.realize loc := by
  obtain ⟨_,_,all⟩ := replay
  rcases (all loc).2.1 with absent | ⟨first,_,present,_⟩
  · simp [MemoryPaths.wordAt,absent.2.2,TraceGen.MemoryHistoryAccess.heldAt]
  · exact False.elim (Option.some_ne_none _ (present.symm.trans missing))

/-- Each read in a checked quiet version lies inside the verified fixed-word interval
and the open gap in the original source records. These are the rank inequalities
certified by a live ordered-gap publication, including at the terminal sentinel. -/
theorem RealizedMemoryReplay.quiet_version (replay : RealizedMemoryReplay w paths)
    {r : QuietRange.Inputs F} (clipped : QuietRange.Spec r) (name : String)
    (fixed : (source.sail.memory.wordTable (2^45) name).Spec r.source)
    (gap : ∀ record ∈ (SnapshotMemoryEnsemble.inventory source.sail.memorySnapshot).records (LocalCore.sourceWitness (cpuCore w)),
      (MemoryMsg.locOf record).busAddress + 1 ≤ r.previous.toNat ∨ r.current.toNat ≤ (MemoryMsg.locOf record).busAddress + 1) :
    r.version.Serves (paths.Reads source) := by
  intro input checked same
  obtain ⟨lower,aligned,lo,hi,value⟩ := clipped.read source.sail.memory name fixed checked same
  let key := Address.toNat input.key
  let cell : RamCell := BitVec.ofNat 61 (key / 8)
  have upper : key < 2^48 := by
    rcases checked.2.1 with reg | ram
    · omega
    · exact ram.2.1
  have location : keyLocation input.key = .ram cell := keyLocation_of_guest _ lower
  have address : cell.toNat * 8 = key := by
    change key % 8 = 0 at aligned
    rw [show cell.toNat = key / 8 from (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))]
    omega
  have missing : LocalCore.memoryInitialFrontier (cpuCore w) (.ram cell) = none := by
    unfold LocalCore.memoryInitialFrontier
    apply List.head?_eq_none_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro record member found
    have loc : MemoryMsg.locOf record = .ram cell := of_decide_eq_true found
    have exclusion := gap record member
    rw [loc,MemLoc.busAddress,address] at exclusion
    change r.previous.toNat < key + 1 at lo
    change key + 1 < r.current.toNat at hi
    omega
  change paths.wordAt source (keyLocation input.key) (Address.toNat input.clock) = _
  rw [location,replay.word_of_no_frontier _ missing]
  have atBase : cell.baseAddr.toNat = key := (RamCell.baseAddr_toNat cell).trans address
  change ramWord64? source.sail.realize cell.baseAddr = _
  rw [source.sail.memory.ramWord64?_of_bytes source.sail.realize cell.baseAddr (fun i => by
    rw [atBase]
    exact (source.sail.memory.toSailMemory_get? (2^48) (key + i.val)).trans (ite_eq_left (by
      have := i.isLt
      omega))),atBase]
  exact congrArg some value.symm

end SP1Clean.Export.WriteObservationAssembly
