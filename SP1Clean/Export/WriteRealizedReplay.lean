module

public import SP1Clean.Export.WriteReplayChannels
public import SP1Clean.Export.WriteGuestLanes

/-! # Read the original CPU Memory chains from the realized Sail source -/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore WriteSourceRegistry WriteEffects
open TraceGen.MemoryHistoryAccess (heldAt ofRecords)
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}

/-- The original histories for every bus location, as ordered predecessor/successor pairs. -/
abbrev MemoryPaths := MemLoc → List (MemoryRecordChain.Pair SP1Prime)

/-- Replay a physical location from its realized initial Sail register or RAM word. -/
@[expose] def MemoryPaths.wordAt (paths : MemoryPaths) (s : ExecutionSnapshot) (loc : MemLoc) (clock : Nat) : Option (BitVec 64) :=
  (locContent s.sail.realize loc).map (fun seed => heldAt seed clock ((paths loc).map ofRecords))

/-- A receipt attests the actual word held by this one history at its own key and clock. -/
@[expose] def MemoryPaths.Reads (paths : MemoryPaths) (s : ExecutionSnapshot) (r : WriteProbe.Read SP1Field) : Prop :=
  paths.wordAt s (keyLocation r.key) (Address.toNat r.clock) = some r.value.toBitVec64

/-- Read the exact little-endian guest byte from the aligned RAM word at the given clock. -/
@[expose] def MemoryPaths.byteAt (paths : MemoryPaths) (s : ExecutionSnapshot) (clock address : Nat) : Option (BitVec 8) :=
  (paths.wordAt s (.ram (BitVec.ofNat 61 (address / 8))) clock).map (fun word => word.extractLsb' (8 * (address % 8)) 8)

/-- A complete per-location trace is either physically absent or is a strictly ordered walk
between the original frontiers, starting at the realized Sail word. -/
@[expose] def FrontierPath (path : List (MemoryRecordChain.Pair SP1Prime)) (initial final : Option (MemoryMsg SP1Field)) (content : Option (BitVec 64)) : Prop :=
  (initial = none ∧ final = none ∧ path = []) ∨ ∃ first last, initial = some first ∧ final = some last ∧
    content = some first.value.toBitVec64 ∧ Multiset.Walk.IsWalk id first last path ∧ (path.map (fun e => MemoryMsg.timeNat e.2)).Pairwise (· < ·)

/-- All selected paths exhaust the same original CPU, HINT_READ and refresh occurrences,
and serve every physical read from their shared, source-authenticated contents. -/
@[expose] def RealizedMemoryReplay (w : EnsembleWitness (assembly image source target final)) (paths : MemoryPaths) : Prop :=
  let old := supervisor (observed w)
  let core := HostObserved.coreWitness old
  let boundary := HostFinalMemory.baseWitness (HostObserved.baseWitness old)
  ∃ aligned, List.Forall₂ AlignedFacts aligned ((LocalCore.executionRows core).map (ExecutionRow.facts boundary.data)) ∧
    ∀ loc, (paths loc).Perm (MemoryRecordChain.atLocation loc (replayEntries w aligned)) ∧
      FrontierPath (paths loc) (LocalCore.memoryInitialFrontier core loc) (LocalCore.memoryFinalFrontier core loc) (locContent source.sail.realize loc) ∧
      ∀ clock value, QueryAt (WriteSourceRegistry.raw old) loc clock value → paths.wordAt source loc clock = some value.toBitVec64

private theorem select_path {entries : List (MemoryRecordChain.Pair SP1Prime)} {initial final : Option (MemoryMsg SP1Field)} {content : Option (BitVec 64)}
    {query : Nat → Word SP1Field → Prop} (history : CutHistory entries initial final content query) :
    ∃ path, path.Perm entries ∧ FrontierPath path initial final content ∧
      ∀ clock value, query clock value → content.map (fun seed => heldAt seed clock (path.map ofRecords)) = some value.toBitVec64 := by
  rcases history with ⟨start,stop,rfl,absent⟩ | ⟨first,last,path,start,stop,seed,all,walk,order,serves⟩
  · exact ⟨[],List.Perm.refl _,Or.inl ⟨start,stop,rfl⟩,fun clock value found => (absent clock value found).elim⟩
  · refine ⟨path,all,Or.inr ⟨first,last,start,stop,seed,walk,order⟩,?_⟩
    intro clock value q
    rw [seed,Option.map_some,serves clock value q]

/-- CPU and HINT replay selects a complete family of physical Memory histories once,
before any WRITE call, guest byte, or register is chosen. -/
theorem ReplayInputs.realized_memory {w : EnsembleWitness (assembly image source target final)} (evidence : ReplayInputs w) :
    ∃ paths, RealizedMemoryReplay w paths := by
  obtain ⟨aligned,paired,all⟩ := evidence.cut_histories
  choose paths spec using (fun loc => select_path (all loc))
  exact ⟨paths,aligned,paired,spec⟩

private theorem read_query {tables : WriteProbe.AccessInventory.Source → Table SP1Field} {read : WriteProbe.Read SP1Field}
    (seen : WriteProbe.ReadMeaning tables read) : QueryAt tables (keyLocation read.key) (Address.toNat read.clock) read.value := by
  obtain ⟨r,⟨id,original⟩,key,value,_,_,after,before⟩ := seen
  exact ⟨id,r,original,congrArg keyLocation key.symm,after,before,value.symm⟩

/-- Each original probe returns the value of its shared realized-source replay at its own
decoded location and exact incoming clock. This applies to both register and RAM reads. -/
theorem RealizedMemoryReplay.read {w : EnsembleWitness (assembly image source target final)} {paths : MemoryPaths}
    (replay : RealizedMemoryReplay w paths) {r : WriteProbe.Read SP1Field}
    (found : WriteProbe.ReadMeaning (rawSource ((appended image source target final).project (observed w))) r) :
    paths.wordAt source (keyLocation r.key) (Address.toNat r.clock) = some r.value.toBitVec64 := by
  obtain ⟨_,_,all⟩ := replay
  exact (all _).2.2 _ _ (read_query found)

/-- Every physically issued observer read returns the word held at its own key and clock. -/
@[expose] def ReceiptsAuthentic (w : EnsembleWitness (assembly image source target final)) (paths : MemoryPaths) : Prop :=
  ∀ r, ReadReceipt w r → paths.Reads source r

/-- The original observer funds all its reads from point versions. -/
theorem RealizedMemoryReplay.receipts {w : EnsembleWitness (assembly image source target final)} {paths : MemoryPaths}
    (replay : RealizedMemoryReplay w paths) (ok : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w) :
    ReceiptsAuthentic w paths := fun r pulled => replay.read (assembled_read_origin w ok fit raw r pulled)

/-- A guest key decodes as a RAM cell in the original Memory bus representation. -/
theorem keyLocation_of_guest (key : fields 3 SP1Field) (lower : 2^16 ≤ Address.toNat key) :
    keyLocation key = .ram (BitVec.ofNat 61 (Address.toNat key / 8)) := by
  have notReg : ¬(key[0].val < 32 ∧ key[1] = 0 ∧ key[2] = 0) := by
    rintro ⟨small,one,two⟩
    simp [Address.toNat,one,two] at lower
    omega
  exact ite_eq_right (α := MemLoc) notReg

/-- A source-backed byte from a real WRITE is exactly the byte in the replay at its
guest address and incoming CPU clock, including both ends of a partial aligned word. -/
theorem ReceiptsAuthentic.guest_byte {w : EnsembleWitness (native image source target)} {paths : MemoryPaths}
    (authentic : ReceiptsAuthentic w paths) {d : Dispatch SP1Field} (lower : 2^16 ≤ d.request.header.address.toNat)
    {i : Nat} {byte : BitVec 8} (guest : GuestByteAt w d i byte) :
    paths.byteAt source (Address.toNat d.request.header.clock) (d.request.header.address.toNat + i) = some byte := by
  obtain ⟨s,step,read,clock,lane,address,octet⟩ := guest
  have word := authentic s.read read
  unfold MemoryPaths.Reads at word
  have aligned := step.2.2.2.1
  have laneBound := lane.isLt
  have guestKey : 2^16 ≤ Address.toNat s.read.key := by omega
  rw [keyLocation_of_guest _ guestKey,clock] at word
  have cell : (d.request.header.address.toNat + i) / 8 = Address.toNat s.read.key / 8 := by omega
  have index : (d.request.header.address.toNat + i) % 8 = lane.val := by omega
  rw [MemoryPaths.byteAt,cell,index,word,Option.map_some,octet]

end SP1Clean.Export.WriteObservationAssembly
