module

public import SP1Clean.Proofs.Completeness.MixedSnapshotChanges
import SP1Clean.Proofs.Completeness.ProgramOperandEncoding
import ToClean.Air.GuardedLedger

/-! # Signed original Memory transfers and their sparse snapshot boundaries

The physical boundary providers open each genuinely touched word at the source snapshot and
close it at the clock of its final transfer. Grouping the full transfer stream by tagged
location preserves every repeated register or RAM access and proves both multisets equal.
-/

public section

namespace SP1Clean.TraceGen.MixedMemoryHistory
open Circuit Air.Flat Semantics Machine FormalModel.Shard Channels Soundness
open WriteProbe.SparseBoundary MemoryHistoryAccess

private theorem nextEntry {a b : MemoryHistoryAccess} (linked : a.Continues b) : a.pushedEntry = b.pulledEntry := by
  obtain ⟨same,clock,word⟩ := linked
  simp [pulledEntry,pushedEntry,same,clock,word]

private theorem telescope (a : MemoryHistoryAccess) (rest : List MemoryHistoryAccess)
    (chain : List.IsChain Continues (a :: rest)) :
    a.pulledEntry :: (a :: rest).map pushedEntry =
      (a :: rest).map pulledEntry ++ [((a :: rest).getLast (by simp)).pushedEntry] := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    have linked := List.isChain_cons_cons.mp chain
    simp only [List.map_cons,List.cons_append,List.getLast_cons_cons]
    apply congrArg (a.pulledEntry :: ·)
    rw [nextEntry linked.1]
    exact ih _ linked.2

private theorem localEntries (h : MemoryLocationHistory) (valid : h.IsRecordChain) :
    h.initialEntry :: h.accesses.map pushedEntry = h.accesses.map pulledEntry ++ [h.finalEntry] := by
  have first := valid.located h.first (List.head_mem h.nonempty)
  have last := valid.located h.last (List.getLast_mem h.nonempty)
  have openEq : h.initialEntry = h.first.pulledEntry := by
    simp [MemoryLocationHistory.initialEntry,pulledEntry,first,valid.genesis]
  have closeEq : h.finalEntry = h.last.pushedEntry := by simp [MemoryLocationHistory.finalEntry,pushedEntry,last]
  rw [openEq,closeEq]
  have linked := valid.adjacent
  cases seq : h.accesses with
  | nil => exact False.elim (h.nonempty seq)
  | cons a rest =>
    obtain rfl : h.first = a := by simp [MemoryLocationHistory.first,seq]
    simpa [MemoryLocationHistory.last,seq] using telescope h.first rest (seq ▸ linked)

/-- Honest chronological Memory entries have the same full records on both sides of LogUp,
with one genesis and one final record per touched location. -/
theorem record_permutation {stream : List MemoryHistoryAccess} (chronology : MemoryRecordChronology stream) :
    (memoryInitialEntries stream ++ stream.map pushedEntry).Perm (stream.map pulledEntry ++ memoryFinalEntries stream) := by
  let hs := memoryLocationHistories stream
  have grouped (f : MemoryHistoryAccess → MemRecordEntry) : (stream.map f).Perm (hs.flatMap (fun h => h.accesses.map f)) := by
    simpa only [List.map_flatMap] using (memoryStream_perm_locationHistories stream).map f
  have put := List.map_append_flatMap_perm hs MemoryLocationHistory.initialEntry (fun h => h.accesses.map pushedEntry)
  have get := List.flatMap_append_perm hs (fun h => h.accesses.map pulledEntry) (fun h => [h.finalEntry])
  have same : (hs.flatMap (fun h => h.initialEntry :: h.accesses.map pushedEntry)) =
      hs.flatMap (fun h => h.accesses.map pulledEntry ++ [h.finalEntry]) :=
    List.flatMap_congr fun h used => localEntries h (memoryRecordChains_of_chronology chronology h used)
  refine ((grouped pushedEntry).append_left _).trans (put.trans ?_)
  rw [same]
  refine get.symm.trans ?_
  rw [← List.map_eq_flatMap]
  exact (grouped pulledEntry).symm.append_right _

private theorem genesis_entry {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (h : MemoryLocationHistory) (atHistory : h ∈ memoryLocationHistories (stream image source events rows)) :
    genesis source.sail.memorySnapshot (terminalOfEntry (p := SP1Prime) h.finalEntry) = h.initialEntry.toMemoryMsg := by
  let tape := stream image source events rows
  let s := source.sail.memorySnapshot
  let r := terminalOfEntry (p := SP1Prime) h.finalEntry
  have lay := addresses_in_layout run routed
  have mem : r ∈ terminals s tape [] (ProverData.empty SP1Field) (ProverHint.empty SP1Field) := List.mem_mergeSort.mpr
    (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem (f := MemoryLocationHistory.finalEntry) atHistory)))
  have valid := terminals_valid s tape [] lay (ProverData.empty SP1Field) (ProverHint.empty SP1Field) r mem
  have seen : h.loc ∈ touchedMemoryLocations tape := memoryLocationHistories_map_loc tape ▸ List.mem_map_of_mem (f := MemoryLocationHistory.loc) atHistory
  have canonical := canonical_of_mem_touched lay.canonical seen
  have key := MemLoc.busAddress_injective_of_canonical valid.canonical.1 canonical (valid.canonical.2.2.symm.trans valid.1)
  obtain ⟨_,_,transfers,_⟩ := records run routed
  have word : h.first.pulled = s.read h.loc := by
    obtain ⟨⟨l,used⟩,_,rfl⟩ := List.mem_map.mp atHistory
    exact Option.some.inj ((transfers.first_word l used).trans (run.1.1.memory.locContent l canonical))
  change { r.record with clk_high := 0,clk_low := 0,value := Semantics.bitVecToWord (s.read (MemoryMsg.locOf r.record)) } = _
  rw [key,← word]
  have packed : Semantics.bitVecToWord h.first.pulled = wordOfNat (p := SP1Prime) h.first.pulled.toNat :=
    (InstructionEvent.packed_word _).symm
  rw [packed]
  simp [r,terminalOfEntry,MemoryLocationHistory.initialEntry,MemoryLocationHistory.finalEntry,MemRecordEntry.toMemoryMsg]

/-- Combining the original CPU/handler transfer stream with the actual sparse genesis and
final words cancels every signed value. Auxiliary untouched keys cancel in the boundary
compiler before this permutation is applied. -/
theorem memory_balanced {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows) :
    let tape := stream image source events rows
    let finals := (memoryFinalEntries tape).map (terminalOfEntry (p := SP1Prime))
    let pushes := finals.map (genesis source.sail.memorySnapshot) ++ tape.map (fun a => a.pushedEntry.toMemoryMsg)
    let pulls := tape.map (fun a => a.pulledEntry.toMemoryMsg) ++ finals.map Terminal.record
    LogUpBalanced (pushes.map memoryChannel.pushedValue ++ pulls.map memoryChannel.pulledValue) := by
  intro tape finals pushes pulls
  apply memoryChannel.logUp_unit_of_perm
  have roots : finals.map (genesis source.sail.memorySnapshot) = (memoryInitialEntries tape).map (MemRecordEntry.toMemoryMsg (p := SP1Prime)) := by
    simp only [finals,memoryInitialEntries,memoryFinalEntries,List.map_map,Function.comp_def]
    exact List.map_congr_left fun h used => genesis_entry run routed h used
  have matched := (record_permutation (record_chronology run routed).1).map (MemRecordEntry.toMemoryMsg (p := SP1Prime))
  unfold pushes pulls
  rw [roots]
  simpa only [tape,finals,terminalOfEntry,List.map_append,List.map_map,Function.comp_def] using matched

end SP1Clean.TraceGen.MixedMemoryHistory
