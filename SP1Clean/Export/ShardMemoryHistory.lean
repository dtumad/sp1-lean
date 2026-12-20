module

public import SP1Clean.Export.ShardMemoryAllocation
public import SP1Clean.Export.ShardMemoryOrigins

/-! # MemoryLocal histories of the actual submitted shards

Recover retirements from the stock worker and refresh posts from initialized outgoing
register files. Apply the clock invariant to these inputs in physical record order.
This accounts for address occurrences before the Global curve contributions are built.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Semantics Machine TraceGen FormalModel.Shard FormalModel.StockMemoryLedger
open InstalledAssembly (Context)

private theorem retirements_of_batches {image : ProgramImage} {pieces batches}
    (made : stockBatches? image pieces = some batches) (p : Context × List ExecutionEvent) (hp : p ∈ pieces) :
    (SparseTape.retirements? image p.1.source p.2).isSome := by
  by_cases empty : p.2 = []
  · rw [empty]; rfl
  let active := pieces.filter (fun p => !p.2.isEmpty)
  have ha : p ∈ active := List.mem_filter.mpr ⟨hp,by simpa using empty⟩
  obtain ⟨j,hj⟩ := List.getElem?_of_mem ha
  have hz : (p,j) ∈ active.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hj
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hz
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp hi
  change active.zipIdx.mapM (stockBatch? image) = some batches at made
  obtain ⟨len,each⟩ := List.forall₂_iff_get.mp ((List.mapM_option_eq_some_iff ..).mp made)
  have found := each i bound (len ▸ bound)
  simp only [List.get_eq_getElem,eq] at found
  cases rows : SparseTape.retirements? image p.1.source p.2 with
  | none => simp [stockBatch?,rows] at found
  | some _ => rfl

private theorem refresh_of_execution {image : ProgramImage} {source target : ExecutionSnapshot} {events}
    (executes : Executes SP1Prime image source target events) : (registerRefresh? target).isSome := by
  have configured : Semantics.SailConfigured target.sail.skeleton := configured_with_memory executes.frame.1 ∅
  exact registerRefresh?_isSome (source := target) configured.init

attribute [local irreducible] assembly HintPeaks.assembly HostResources.assembly SpatialReads.assembly NativeShard.assembly

private theorem refresh_of_submitted {image : ProgramImage} {banks : CommitmentStatement} {source target : ExecutionSnapshot}
    {ss : List SubmittedShard} (checked : checkSubmitted image banks target source ss = true)
    (s : SubmittedShard) (member : s ∈ ss) : (registerRefresh? s.context.target).isSome := by
  induction ss generalizing source with
  | nil => cases member
  | cons head rest ih =>
    simp only [checkSubmitted,Bool.and_eq_true] at checked
    rcases List.mem_cons.mp member with rfl | tail
    · obtain ⟨fit,valid,paid,_⟩ := (checkExecution_iff s.context s.witness s.tape).mp checked.1.2
      obtain ⟨_,facts,_⟩ := soundness s.context (header := s.witness.publicInput) (heights := s.witness.heights)
        ⟨fit,s.witness,rfl,rfl,valid,paid⟩
      exact refresh_of_execution facts.executes
    · exact ih checked.2 tail

/-- The checked shards and the global worker's retirement stream determine every local
row and its incoming and outgoing clock history, including empty records. -/
theorem localMemoryHistory_of_submitted {image : ProgramImage} {banks : CommitmentStatement} {source target : ExecutionSnapshot}
    {ss : List SubmittedShard} {batches} (checked : checkSubmitted image banks target source ss = true)
    (made : stockBatches? image (ss.map SubmittedShard.piece) = some batches) :
    let pieces := ss.map SubmittedShard.piece
    ∃ inputs rows, (localMemorySchedule pieces).mapM (fun item => localMemoryInput? image item.1 item.2) = some inputs ∧
      localMemoryRows? image pieces = some rows ∧ LocalMemoryHistory inputs rows ∧ rows.length = ss.length := by
  let pieces := ss.map SubmittedShard.piece
  let schedule := localMemorySchedule pieces
  let read := fun (item : (Context × List ExecutionEvent) × Bool) => localMemoryInput? image item.1 item.2
  have ready (item) (member : item ∈ schedule) : (read item).isSome := by
    obtain ⟨⟨p,i⟩,inZip,rfl⟩ := List.mem_map.mp member
    have hp : p ∈ pieces := List.fst_mem_of_mem_zipIdx inZip
    obtain ⟨⟨groups,next⟩,retired⟩ := Option.isSome_iff_exists.mp (retirements_of_batches made p hp)
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    obtain ⟨refresh,available⟩ := Option.isSome_iff_exists.mp (refresh_of_submitted checked s hs)
    dsimp only [read,localMemoryInput?]
    simp only at retired
    rw [retired]
    split <;> simp [available]
  have got := List.mapM_option_eq_attach_map read schedule ready
  obtain ⟨rows,found,history⟩ := localMemoryRows?_of_inputs got
  exact ⟨_,rows,got,found,history,history.1.trans (by simp [schedule,localMemorySchedule,pieces])⟩

/-- Every admitted nonempty run of this ELF has complete local clock histories and
matching address multiplicities across the released cuts. This precedes Global digest
publication, so it needs no success premise about the Core record constructor. -/
theorem compileGlobalMemory?_history (ctx : Context) (events : List ExecutionEvent)
    (cuts : List Nat) (place : MemoryPlacement) {file : ByteArray}
    (loaded : Elf.supervisor? file = some ctx.image)
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (active : events ≠ []) :
    ∃ shards chunks inputs rows, compileGlobalMemory? ctx events cuts place = some (shards, chunks) ∧
      shards.flatMap SubmittedShard.tape = events ∧
      (localMemorySchedule (shards.map SubmittedShard.piece)).mapM
        (fun item => localMemoryInput? ctx.image item.1 item.2) = some inputs ∧
      localMemoryRows? ctx.image (shards.map SubmittedShard.piece) = some rows ∧
      LocalMemoryHistory inputs rows ∧ rows.length = chunks.length ∧
      (rows.flatten.map (fun p => p.1.key) ++ (chunks.flatMap (· .finalize)).map Event.key).Perm
        (ctx.image.loadedWordMap.map Prod.fst ++ rows.flatten.map (fun p => p.2.key) ++
          (chunks.flatMap (· .init)).map Event.key) := by
  obtain ⟨_, _, shards, chunks, _, _, made, size, labels, checked, inventory, lanes⟩ :=
    compileGlobalMemory?_complete ctx events cuts place run preset active
  rw [submitted_inventory] at inventory
  obtain ⟨batches, activities, rfl⟩ := Option.map_eq_some_iff.mp inventory
  obtain ⟨inputs, rows, schedule, localRows, history, count⟩ := localMemoryHistory_of_submitted checked activities
  exact ⟨shards, chunks, inputs, rows, made, labels, schedule, localRows, history, count.trans size,
    memoryAddressOccurrences loaded (collectActivity batches.flatten) history chunks lanes⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
