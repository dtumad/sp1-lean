module

meta import SP1Clean.Export.NativeShardCompilation
meta import SP1Clean.Export.OrderedSnapshotCompilation
meta import SP1Clean.Proofs.Completeness.OrderedMemoryRamCount
meta import SP1Clean.Proofs.Completeness.WriteQuietByteCost
import SP1Clean.Export.NativeShardCompilation
public import SP1Clean.Export.OrderedSnapshotCompilation
import SP1Clean.Proofs.Completeness.OrderedMemoryRamCount
public import SP1Clean.Export.InstalledFixedPreset
public import SP1Clean.Proofs.Completeness.WriteQuietBatch
import SP1Clean.Proofs.Completeness.WriteQuietByteCost

/-! # A single read-only WRITE near the sparse RAM capacity boundary

The selected descriptor ignores its result after the guest buffer is read. The guest
memory contains one nonzero byte at the ECALL instruction, so both complete endpoints
remain small. The proof handles the large zero buffer pointwise.
-/

public section

open Clean

namespace SP1CleanTest.Alignment.Core.SparseWriteCapacity
open SP1Clean SP1Clean.Semantics SP1Clean.Machine LeanRV64D
open FormalModel.Shard SP1Clean.Export

def byteCount : ℕ := 8 * (2 ^ 24 + 1)
def image : ProgramImage := ⟨[(65536,0x73)],65536,[]⟩
def source : ExecutionSnapshot where
  sail := {
    registers := ((((configuredState 65536).regs.insert .x5 2).insert .x10 0).insert .x11 131072).insert .x12 (BitVec.ofNat 64 byteCount)
    memory := ⟨[(65536,0x73)]⟩ }
  host := {}
  clock := 9
private def call : HostExecution := ⟨.write,0,131072,2,⟨source.host,none⟩⟩
def target : ExecutionSnapshot := ⟨call.applySnapshot source.sail 65536,source.host,273⟩
def event := call.toEvent source.clock 65536
private def bytes := List.replicate byteCount (0 : BitVec 8)

private theorem observed : source.sail.readContext.readGuest? (policy SP1Prime image).memory 131072 byteCount = some bytes := by
  apply (HostReadContext.readGuest?_eq_some_iff ..).mpr
  refine ⟨by decide,by decide,List.length_replicate,?_⟩
  intro i inside
  have small : i < byteCount := by simpa only [bytes,List.length_replicate] using inside
  have valid : 131072 + i < 2 ^ 48 := by unfold byteCount at small; omega
  rw [show source.sail.readContext.byte (131072 + i) = some (source.sail.memory.read (131072 + i)) by
    change (if _ then _ else _) = _; rw [ite_eq_left valid]]
  apply congrArg some
  have missing (entry : ℕ × BitVec 8) (listed : entry ∈ source.sail.memory.entries) : entry.1 ≠ 131072 + i := by
    change entry ∈ [(65536,0x73)] at listed
    obtain rfl := List.mem_singleton.mp listed
    change 65536 ≠ 131072 + i
    omega
  rw [ByteMemory.read_eq_zero_of_absent _ _ missing]
  simp only [bytes,List.getElem_replicate]

private theorem ran : source.host.run (policy SP1Prime image) source.sail.readContext = some call := by
  apply (HostState.run_eq_some_iff ..).mpr
  refine ⟨rfl,by native_decide,by native_decide,by native_decide,rfl,?_⟩
  apply (HostState.execute_write_iff ..).mpr
  exact ⟨BitVec.ofNat 64 byteCount,bytes,source.host,by native_decide,observed,rfl,rfl⟩

private theorem step : ExecutionStep (policy SP1Prime image) image.program source.realize (.syscall event) target.realize := by
  apply ExecutionSnapshot.hostStep?_sound rfl
  have atPC : source.sail.registers.get? .PC = some 65536 := by native_decide
  have fetched : image.program.fetchWord 65536 = some ECALL_ENC := by native_decide
  simp only [ExecutionSnapshot.hostStep?,atPC,bind,Option.bind_some,fetched,↓reduceIte,ran]
  rfl

/-- A one-call shard reading 128 MiB plus one word obeys every current fixed-provider semantic ceiling. -/
theorem admissible : ReleaseAdmissibleExecution InstalledAssembly.fixedProviderPreset SP1Prime image source target [.syscall event] := by
  refine ⟨⟨⟨(checkExecutionSource_iff _ _).mp (by native_decide),.cons step (.nil _)⟩,?_,?_,?_,?_,by decide,by native_decide⟩,
    ExecutionPath.releaseLinks_of_no_ordinary (by simp)⟩
  · rw [ExecutionPath.encoded_cons_iff step]
    exact ⟨⟨by change 9 % 8 = 1; decide,by simp⟩,ExecutionPath.encoded_nil⟩
  · rw [executionResources_cons step,executionResources_nil,ResourceUsage.combine_zero,
      ExecutionSnapshot.resources_realize,ExecutionSnapshot.resources_realize,ExecutionSnapshot.eventResources_realize]
    intro kind
    cases kind <;> simp only [ResourceUsage.combine,HostState.eventResources,ran] <;> native_decide
  · rw [ExecutionSnapshot.resources_realize]
    intro kind
    cases kind <;> native_decide
  · rw [ExecutionSnapshot.resources_realize]
    intro kind
    cases kind <;> native_decide

open TraceGen

private def originalRows : List MixedCompiledRow := [.syscall AccessFrontier.initial source.clock event]

private theorem original_route : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial
    source.realize [.syscall event] = some originalRows := by
  simp [originalRows,routeMixedRows?,emitMixedAccessStep?,step.replay]
  rfl

private theorem no_ram_touches :
    QuietWordIntervals.touchedCells (MixedMemoryHistory.stream image source [.syscall event] originalRows) = ∅ := by
  have tape : MixedMemoryHistory.stream image source [.syscall event] originalRows =
      MixedMemoryHistory.cpu (.syscall AccessFrontier.initial source.clock event) := by
    have skip : event.rawCode ≠ SyscallKind.hintRead.code := by decide
    simp [originalRows,MixedMemoryHistory.stream,MixedMemoryHistory.batch,List.finRange_succ,HintReadTransfers.rowsAt?,skip]
  rw [tape]
  native_decide

/-- On the admitted 128 MiB WRITE, the replacement simultaneously uses zero RAM
rows in the initializer, the finalizer and the target checker. This tests the actual
physical slots 1, 4 and 95 of the same native shard used by the obstruction. -/
theorem zero_ram_rows_at_all_three_sites (commitments : CommitmentStatement)
    (data : ProverData (ZMod SP1Prime)) (hint : ProverHint (ZMod SP1Prime)) :
    let context : InstalledAssembly.Context := ⟨image,source,target,commitments,InstalledAssembly.fixedProviderPreset⟩
    let run := admissible.1.mono InstalledAssembly.fixedProviderPreset_le_native
    ∃ mixed, ∃ routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial
        source.realize [.syscall event] = some mixed,
      ∃ packets, WriteObservations.packets? (policy SP1Prime image) image.program source.realize [.syscall event] = some packets ∧
        ∀ w : Air.Flat.EnsembleWitness (NativeShard.assembly context),
          let replacement := NativeShard.OrderedGaps.withSnapshots context run routed data hint packets w
          replacement.heights[1]? = some 0 ∧ replacement.heights[4]? = some 0 ∧ replacement.heights[95]? = some 0 := by
  intro context run
  obtain ⟨packets,collected⟩ := WriteObservations.admissible_packets run
  refine ⟨originalRows,original_route,packets,collected,?_⟩
  intro w replacement
  let stream := MixedMemoryHistory.stream image source [.syscall event] originalRows
  let need := !(WriteBuffer.packetRows (p := SP1Prime) [.syscall event] packets).isEmpty
  let ts := WriteProbe.SparseBoundary.terminals source.sail.memorySnapshot stream (WriteProbe.SparseBoundary.registerRequests need) data hint
  have zero : (ts.filter (fun r => r.ram == true)).length = 0 := by
    rw [show (ts.filter (fun r => r.ram == true)).length = _ from
      WriteProbe.SparseBoundary.ram_count_eq source.sail.memorySnapshot stream need (MixedMemoryHistory.addresses_in_layout run original_route) data hint,
      no_ram_touches,Finset.card_empty]
  have heights := NativeShard.OrderedGaps.boundary_heights context run original_route data hint packets w true
  have none : Air.Flat.WitnessGeneration.demandHeight (ts.filter (fun r => r.ram == true)).length = 0 := by
    rw [zero]; decide
  have atSite (i : ℕ) (found : replacement.heights[i]? = some (Air.Flat.WitnessGeneration.demandHeight
      (ts.filter (fun r => r.ram == true)).length)) : replacement.heights[i]? = some 0 := found.trans (congrArg some none)
  exact ⟨atSite 1 heights.1,atSite 4 heights.2.1,atSite 95 heights.2.2⟩

/-- The actual mixed compiler emits only register accesses for this admitted WRITE. Its entire
guest buffer therefore uses one fixed opening in the quiet-region construction. -/
theorem one_quiet_opening :
    ∃ rows, routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize [.syscall event] = some rows ∧
      QuietWordIntervals.openings source.sail.memory (2^45)
        (QuietWordIntervals.touchedCells (MixedMemoryHistory.stream image source [.syscall event] rows))
        ⟨131072,byteCount⟩ = [⟨131072,byteCount⟩] := by
  refine ⟨originalRows,original_route,?_⟩
  rw [no_ram_touches]
  native_decide

private theorem single_write_footprint {limits : ResourceLimits} {img : ProgramImage} {a b : ExecutionSnapshot}
    {e : CoreSyscallEvent} {length : BitVec 64} {packets : List WriteObservations.Packet}
    (run : AdmissibleExecution limits SP1Prime img a b [.syscall e])
    (write : e.rawCode = SyscallKind.write.code) (x12 : a.realize.sail.get_reg? 12 = some length)
    (collected : WriteObservations.packets? (policy SP1Prime img) img.program a.realize [.syscall e] = some packets) :
    (WriteBuffer.packetRows (p := SP1Prime) [.syscall e] packets).map WriteBuffer.PacketRows.footprint =
      [⟨e.arg2.toNat / 8 * 8,WriteObservations.wordCount e.arg2.toNat length.toNat * 8⟩] := by
  have n : (WriteBuffer.packetRows (p := SP1Prime) [.syscall e] packets).length = 1 :=
    (WriteBuffer.packetRows_length collected).trans (by simp [WriteObservations.isWriteCall,write])
  obtain ⟨packet,only⟩ := List.length_eq_one_iff.mp n
  obtain ⟨current,frontier,len,words,reached,_,read,atRow⟩ := WriteBuffer.packetRows_at run collected
    (cut := 0) (call := e) rfl write
  change some (a.realize,AccessFrontier.initial) = some (current,frontier) at reached
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj reached)
  obtain ⟨_,reg,_,_,count,_⟩ := WriteObservations.read?_eq_some_iff.mp read
  obtain rfl := Option.some.inj (x12.symm.trans reg)
  rw [only] at atRow ⊢
  have same : packet = WriteBuffer.makePacketRows (0,e) (length,words) := Option.some.inj atRow
  rw [same,List.map_cons,List.map_nil,WriteBuffer.footprint_of_read read,count]

private theorem x12_of_register {state : SailState} {value : BitVec 64} (reg : state.regs.get? .x12 = some value) :
    state.get_reg? 12 = some value := reg

private theorem buffer_length_register : source.realize.sail.get_reg? 12 = some (BitVec.ofNat 64 byteCount) := by
  apply x12_of_register
  change source.sail.registers.get? .x12 = some (BitVec.ofNat 64 byteCount)
  native_decide

private theorem buffer_bounds :
    [MemorySpan.mk (event.arg2.toNat / 8 * 8) (WriteObservations.wordCount event.arg2.toNat (BitVec.ofNat 64 byteCount).toNat * 8)] =
      [⟨131072,byteCount⟩] := by decide

private theorem packet_footprint {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize [.syscall event] = some packets) :
    (WriteBuffer.packetRows (p := SP1Prime) [.syscall event] packets).map WriteBuffer.PacketRows.footprint = [⟨131072,byteCount⟩] := by
  exact (single_write_footprint (e := event) (img := image) (a := source) (b := target) (packets := packets)
    (length := BitVec.ofNat 64 byteCount) admissible.1 (by decide) buffer_length_register collected).trans buffer_bounds

/-- The real compiler issues one padded source-opening row for this execution. That single
row supplies every one of its 16,777,217 aligned reads with the exact field multiplicity. -/
theorem one_physical_opening (data : ProverData (ZMod SP1Prime)) (hint : ProverHint (ZMod SP1Prime)) :
    ∃ mixed packets, routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize [.syscall event] = some mixed ∧
      WriteObservations.packets? (policy SP1Prime image) image.program source.realize [.syscall event] = some packets ∧
      let stream := MixedMemoryHistory.stream image source [.syscall event] mixed
      let batch := WriteBuffer.packetRows (p := SP1Prime) [.syscall event] packets
      let terminals := WriteProbe.SparseBoundary.terminals source.sail.memorySnapshot stream
        (WriteProbe.SparseBoundary.registerRequests (!batch.isEmpty)) data hint
      let rows := WriteProbe.QuietOpening.inputs source.sail.memory (QuietWordIntervals.touchedCells stream)
        (terminals.map WriteProbe.SparseBoundary.Terminal.key).toArray batch
      ∃ fits : Air.Flat.WitnessGeneration.demandHeight rows.length ≤ UInt64.size,
        rows.map Prod.snd = [((2^24 + 1 : ℕ) : ZMod SP1Prime)] ∧
        let t := WriteProbe.QuietOpening.table source.sail.memory rows data fits
        t.length = 1 ∧ t.interactionsWith Channels.byteChannel.toRaw = [] ∧ t.Constraints ∧ t.Guarantees := by
  obtain ⟨mixed,route,opening⟩ := one_quiet_opening
  obtain ⟨packets,collected⟩ := WriteObservations.admissible_packets admissible.1
  refine ⟨mixed,packets,route,collected,?_⟩
  intro stream batch terminals rows
  obtain ⟨fits,_,checked,valid,height,_⟩ := WriteProbe.QuietOpening.compiled_table
    (admissible.1.mono InstalledAssembly.fixedProviderPreset_le_native) route collected data hint
  have weights := WriteProbe.QuietOpening.inputs_weights source.sail.memory (QuietWordIntervals.touchedCells stream)
    (terminals.map WriteProbe.SparseBoundary.Terminal.key).toArray batch
  rw [packet_footprint collected,List.flatMap_singleton,opening] at weights
  change rows.map Prod.snd = [((2^24 + 1 : ℕ) : ZMod SP1Prime)] at weights
  have one : rows.length = 1 := (List.length_map ..).symm.trans (congrArg List.length weights)
  have scheduled : Air.Flat.WitnessGeneration.demandHeight rows.length = 1 := by rw [one]; decide
  refine ⟨fits,weights,height.trans scheduled,?_,checked,valid⟩
  exact WriteProbe.QuietOpening.no_byte source.sail.memory _ rfl

private theorem requested_window {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize [.syscall event] = some packets) :
    ∀ i : ℕ, i < 2 ^ 24 + 1 → 8 * (16384 + i) ∈ WriteBoundaryBuild.demandKeys [.syscall event] packets := by
  have member : (⟨131072,byteCount⟩ : MemorySpan) ∈
      (WriteBuffer.packetRows (p := SP1Prime) [.syscall event] packets).map WriteBuffer.PacketRows.footprint := by
    rw [packet_footprint collected]; exact List.mem_singleton_self _
  obtain ⟨packet,inBatch,foot⟩ := List.mem_map.mp member
  intro i hi
  have cell : 16384 + i ∈ (WriteBuffer.PacketRows.footprint packet).cells := by
    rw [foot,MemorySpan.mem_cells_iff_range]
    change 16384 ≤ 16384 + i ∧ 16384 + i < 16384 + (2^24 + 1)
    omega
  have keys := List.mem_map_of_mem (f := (8*·)) cell
  rw [← WriteBuffer.footprint_keys admissible.1 collected inBatch] at keys
  obtain ⟨step,inPacket,key⟩ := List.mem_map.mp keys
  apply List.mem_map.mpr
  refine ⟨(packet.cut,step.read),List.mem_flatMap.mpr ⟨packet,inBatch,?_⟩,key⟩
  exact List.mem_map.mpr ⟨step.read,List.mem_cons_of_mem _ (List.mem_map_of_mem inPacket),rfl⟩

def context : InstalledAssembly.Context :=
  ⟨image,source,target,⟨Vector.replicate 8 0,Vector.replicate 8 0,false,false⟩,InstalledAssembly.fixedProviderPreset⟩

/-- On the same real 128 MiB plus eight byte run the original per-word boundary construction
produces checked rows, but no public header can be accepted at its generated physical heights. -/
theorem original_height_obstruction :
    ReleaseStatementExecution context.limits SP1Prime context.commitments image source target [.syscall event] ∧
      ∃ w : Air.Flat.EnsembleWitness (NativeShard.assembly context), w.publicInput = context.header ∧ w.Constraints ∧
        ∀ header, ¬(NativeShard.assembly context).Statement .logUp header w.heights := by
  have execution : ReleaseStatementExecution context.limits SP1Prime context.commitments image source target [.syscall event] := by
    refine ⟨admissible,?_,?_⟩
    · intro i
      simp [context,SP1Prime]
    · intro e present
      obtain rfl := List.mem_singleton.mp present
      exact ⟨fun code => False.elim ((by decide : event.rawCode ≠ SyscallKind.commit.code) code),
        fun code => False.elim ((by decide : event.rawCode ≠ SyscallKind.commitDeferred.code) code)⟩
  have preset := ResourceLimits.LE.refl InstalledAssembly.fixedProviderPreset
  let data := ProverData.empty (ZMod SP1Prime)
  let hint := ProverHint.empty (ZMod SP1Prime)
  obtain ⟨mixed,routed,packets,collected,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,prepared,_⟩ :=
    WriteObservationAssembly.native_observation_allocation (ctx := context) execution preset data hint
  have native := InstalledAssembly.fixedProviderPreset_le_native
  have count := WriteSparseByteCapacity.word_range_le_count source (MixedMemoryHistory.stream image source [.syscall event] mixed)
    (MixedMemoryHistory.addresses_in_layout (admissible.1.mono native) routed) (WriteBoundaryBuild.demandKeys [.syscall event] packets)
    data hint 16384 (2^24+1) (by decide) (by decide) (requested_window collected)
  let w := NativeShard.fundedWitness (ctx := context) execution native routed data hint packets prepared
  have valid := NativeShard.fundedWitness_rows (ctx := context) execution native routed data hint packets prepared
  exact ⟨execution,w,valid.1,valid.2,fun h => NativeShard.no_statement_at_funded_heights
    (ctx := context) execution native routed data hint packets prepared count h⟩

end SP1CleanTest.Alignment.Core.SparseWriteCapacity
