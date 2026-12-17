module

import SP1Clean.Export.ShardMemoryHistory
public import SP1Clean.Export.ShardCoreRecords

/-! # Aligning the supervisor's two retirement streams

The MemoryLocal records refresh each register at the end of every active shard
except the last one. The Global worker performs the refresh just before the
next active shard. Empty records insert no events on either side.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Semantics Machine TraceGen FormalModel.Shard FormalModel.StockMemoryLedger
open InstalledAssembly (Context SP1Field)

private abbrev Piece := Context × List ExecutionEvent

private def hasWork (pieces : List Piece) := pieces.any fun p => !p.2.isEmpty

/-- Local refreshes occur exactly at active records with a later active record. -/
theorem localMemorySchedule_cons (p : Context × List ExecutionEvent) (ps : List (Context × List ExecutionEvent)) :
    localMemorySchedule (p::ps) = (p,!p.2.isEmpty && ps.any fun q => !q.2.isEmpty) :: localMemorySchedule ps := by
  change localMemorySchedule (p::ps) = (p,!p.2.isEmpty && hasWork ps) :: localMemorySchedule ps
  let n := (ps.reverse.takeWhile (·.2.isEmpty)).length
  have short : n ≤ ps.length := by
    simpa [n] using (List.takeWhile_prefix (l := ps.reverse) (·.2.isEmpty)).length_le
  have work : hasWork ps = decide (n < ps.length) := by
    have idle : hasWork ps = false ↔ n = ps.length := by
      have same : n = ps.length ↔ ps.reverse.takeWhile (·.2.isEmpty) = ps.reverse :=
        ⟨fun h => (List.takeWhile_prefix (l := ps.reverse) (·.2.isEmpty)).eq_of_length_le (by simp [← h, n]),
          fun h => by simp only [n,h,List.length_reverse]⟩
      rw [same,List.takeWhile_eq_self_iff]
      simp [hasWork]
    cases h : hasWork ps <;> simp [h] at idle ⊢ <;> omega
  simp only [localMemorySchedule,List.zipIdx_cons', List.map_cons,List.map_map, List.length_cons,
    List.reverse_cons,List.takeWhile_append,List.length_reverse,show (ps.reverse.takeWhile (·.2.isEmpty)).length = n from rfl,work]
  congr 1
  · by_cases done : n = ps.length
    · cases e : p.2.isEmpty <;> simp [done,e]
    · simp [done,show (ps.reverse.takeWhile (·.2.isEmpty)).length = n from rfl,
        show n < ps.length by omega,show 1 < ps.length + 1 - n by omega]
  · apply List.map_congr_left
    rintro ⟨x,i⟩ _
    by_cases done : n = ps.length
    · cases e : p.2.isEmpty <;> simp [done,e]
    · simp [done,show (ps.reverse.takeWhile (·.2.isEmpty)).length = n from rfl,
        show i+1+1 < ps.length + 1 - n ↔ i+1 < ps.length - n by omega]

private def afterRefresh (posts : List (Nat × Nat × Nat)) : List Activity :=
  if posts.isEmpty then [] else [⟨posts.map Prod.fst,[],posts⟩]

private def activities (input : LocalMemoryInput) : List Activity :=
  input.groups.map (fun g => stockActivity g.instruction g.words) ++ afterRefresh input.refresh

private theorem registerRefresh_posts {s : ExecutionSnapshot} {a : Activity} (made : registerRefresh? s = some a) :
    afterRefresh a.posts = [a] := by
  let read (k : Nat) : Option (Nat × Nat × Nat) := do
    let w ← s.sail.locationValues (.reg (BitVec.ofNat 5 k))
    return (k,w.toNat,s.clock - 1)
  obtain ⟨posts,found,got⟩ := Option.bind_eq_some_iff.mp made
  cases Option.some.inj got
  have keys : posts.map Prod.fst = List.range 32 := by
    have paired := (List.mapM_option_eq_some_iff read (List.range 32) posts).mp found
    clear made got found
    generalize List.range 32 = regs at paired ⊢
    induction paired with
    | nil => rfl
    | @cons r p rs ps head _ ih =>
      have key : p.1 = r := by
        simp only [read] at head
        obtain ⟨v,_,eq⟩ := Option.bind_eq_some_iff.mp head
        cases Option.some.inj eq
        rfl
      exact congrArg₂ List.cons key ih
  have many : posts.isEmpty = false := by
    cases posts with
    | nil => simp at keys
    | cons => rfl
  simp [afterRefresh,many,keys]

private theorem refresh_agrees {s t : ExecutionSnapshot} (same : s.realize = t.realize) :
    registerRefresh? s = registerRefresh? t := by
  unfold registerRefresh?
  have clk : s.clock = t.clock := congrArg ExecutionState.clock same
  have read (i : BitVec 5) : s.sail.locationValues (.reg i) = t.sail.locationValues (.reg i) := by
    rw [SailSnapshot.locationValues_eq,SailSnapshot.locationValues_eq]
    exact congrArg (fun x => locContent x.sail (.reg i)) same
  simp only [clk,read]

private def pending (i : Nat) (s : ExecutionSnapshot) (pieces : List Piece) : List Activity :=
  if i = 0 ∨ hasWork pieces = false then [] else (registerRefresh? s).toList

private theorem pair_activity {image : ProgramImage} {p : Piece} {ps : List Piece} {i : Nat}
    (active : p.2.isEmpty = false) {a : List Activity} {input : LocalMemoryInput}
    (one : stockBatch? image (p,i) = some a)
    (localRead : localMemoryInput? image p (hasWork ps) = some input) :
    a ++ pending (i+1) p.1.target ps = pending i p.1.source (p::ps) ++ activities input := by
  obtain ⟨⟨gs,out⟩,retired,listed⟩ := Option.bind_eq_some_iff.mp one
  let body := gs.map fun g => stockActivity g.instruction g.words
  have prior : a = pending i p.1.source (p::ps) ++ body := by
    by_cases first : i = 0
    · simp [first] at listed
      simp [pending,first,listed,body]
    · simp only [first,↓reduceIte] at listed
      obtain ⟨r,refresh,done⟩ := Option.bind_eq_some_iff.mp listed
      cases Option.some.inj done
      simp [pending,first,hasWork,active,refresh,body]
  rw [prior,List.append_assoc]
  apply congrArg (pending i p.1.source (p::ps) ++ ·)
  simp only [localMemoryInput?,retired,Option.bind_eq_bind,Option.bind_some] at localRead
  cases e : hasWork ps with
  | false =>
    simp [e] at localRead
    subst input
    simp [activities,afterRefresh,pending,e,body]
  | true =>
    simp only [e,↓reduceIte] at localRead
    obtain ⟨posts,got,done⟩ := Option.bind_eq_some_iff.mp localRead
    obtain ⟨r,refresh,rfl⟩ := Option.map_eq_some_iff.mp got
    cases Option.some.inj done
    simp [activities,pending,e,refresh,registerRefresh_posts refresh,body]

private theorem schedule_agrees {image : ProgramImage} {banks : CommitmentStatement} {source target : ExecutionSnapshot}
    {ss : List SubmittedShard} (checked : checkSubmitted image banks target source ss = true)
    {i : Nat} {batches : List (List Activity)} {inputs : List LocalMemoryInput}
    (made : (((ss.map SubmittedShard.piece).filter fun p => !p.2.isEmpty).zipIdx i).mapM
      (stockBatch? image) = some batches)
    (read : (localMemorySchedule (ss.map SubmittedShard.piece)).mapM
      (fun item => localMemoryInput? image item.1 item.2) = some inputs) :
    batches.flatten = pending i source (ss.map SubmittedShard.piece) ++ inputs.flatMap activities := by
  induction ss generalizing source inputs batches i with
  | nil =>
    cases made
    cases read
    simp [pending,hasWork]
  | cons s ss ih =>
    simp only [checkSubmitted,Bool.and_eq_true] at checked
    have before := (ExecutionSnapshot.equivalent_iff ..).mp checked.1.1.2
    rw [List.map_cons,localMemorySchedule_cons,List.mapM_cons] at read
    obtain ⟨input,localRead,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rest,more,done⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj done
    rw [List.map_cons,List.flatMap_cons]
    cases e : s.tape.isEmpty with
    | true =>
      have quiet : s.tape = [] := by simpa using e
      have path := ((checkExecution_iff ..).mp checked.1.2).2.2.2
      rw [quiet] at path
      have same := before.trans (ExecutionPath.nil_iff.mp path).symm
      simp only [List.map_cons,List.filter_cons,SubmittedShard.piece,e,Bool.not_true,Bool.false_eq_true,↓reduceIte] at made
      have empty : input = ⟨[],[]⟩ := by
        simp only [SubmittedShard.piece,quiet] at localRead
        exact (Option.some.inj localRead).symm
      rw [ih checked.2 made more,empty]
      simp [pending,hasWork,SubmittedShard.piece,e,refresh_agrees same,activities,afterRefresh]
    | false =>
      have active : s.piece.2.isEmpty = false := e
      simp only [List.map_cons,List.filter_cons,active,Bool.not_false,↓reduceIte,List.zipIdx_cons,List.mapM_cons] at made
      obtain ⟨a,one,left⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨as,listed,built⟩ := Option.bind_eq_some_iff.mp left
      cases Option.some.inj built
      change localMemoryInput? image s.piece (!s.piece.2.isEmpty && hasWork _) = some input at localRead
      rw [active,Bool.not_false,Bool.true_and] at localRead
      rw [List.flatten_cons,ih checked.2 listed more,← List.append_assoc,pair_activity active one localRead,List.append_assoc]
      simp only [pending,refresh_agrees before]

private theorem local_fields (input : LocalMemoryInput) :
    (activities input).flatMap Activity.touched = input.addresses ∧
      (activities input).flatMap Activity.posts = input.posts := by
  simp only [activities,List.flatMap_append,List.flatMap_map,LocalMemoryInput.addresses,
    LocalMemoryInput.posts]
  cases input.refresh <;> simp [afterRefresh]

private theorem posted (input : LocalMemoryInput) (a : Activity) (member : a ∈ activities input) (k : Nat)
    (appears : k ∈ a.touched ∨ ∃ v, (k,v) ∈ a.hints) : k ∈ a.posts.map Prod.fst := by
  rcases List.mem_append.mp member with retired | refreshed
  · obtain ⟨g,_,rfl⟩ := List.mem_map.mp retired
    simp only [stockActivity,List.map_append,List.map_map,Function.comp_def,List.mem_append]
    rcases appears with read | ⟨v,hint⟩
    · exact .inl read
    · obtain ⟨w,inWords,eq⟩ := List.mem_map.mp (List.mem_of_mem_take hint)
      exact .inr (List.mem_map.mpr ⟨w,inWords,(Prod.mk.inj eq).1⟩)
  · unfold afterRefresh at refreshed
    split at refreshed
    · contradiction
    · cases List.mem_singleton.mp refreshed
      simpa using appears

/-- Every physical local edge belongs to an address selected by the worker.
The global worker sees exactly the same posts in the same order, and every
unposted key comes from the loaded image. -/
theorem localMemoryStreams_of_submitted {image : ProgramImage} {banks : CommitmentStatement}
    {source target : ExecutionSnapshot} {ss : List SubmittedShard} {batches inputs rows}
    (checked : checkSubmitted image banks target source ss = true)
    (made : stockBatches? image (ss.map SubmittedShard.piece) = some batches)
    (read : (localMemorySchedule (ss.map SubmittedShard.piece)).mapM
      (fun item => localMemoryInput? image item.1 item.2) = some inputs)
    (history : LocalMemoryHistory inputs rows) :
    let a := collectActivity batches.flatten
    a.posts = inputs.flatMap LocalMemoryInput.posts ∧
      (∀ edge ∈ rows.flatten, edge.1.key ∈ a.keys image.loadedWordAddresses) ∧
      ∀ k ∈ a.keys image.loadedWordAddresses, a.posts.reverse.lookup k = none → k ∈ image.loadedWordAddresses := by
  let a := collectActivity batches.flatten
  have eq : batches.flatten = inputs.flatMap activities := schedule_agrees checked (i := 0) made read
  have touched : a.touched = inputs.flatMap LocalMemoryInput.addresses := by
    simp only [a,collectActivity,eq,List.flatMap_assoc,(local_fields _).1]
  refine ⟨?_,?_,?_⟩
  · simp only [collectActivity,eq,List.flatMap_assoc,(local_fields _).2]
  · intro edge member
    obtain ⟨r,inRows,found⟩ := List.mem_flatten.mp member
    obtain ⟨i,hit⟩ := List.getElem?_of_mem inRows
    have hi : i < inputs.length := history.1 ▸ (List.getElem?_eq_some_iff.mp hit).1
    obtain ⟨_,_,actual,_,_,_,_,_,keys⟩ := history.2 i _ (List.getElem?_eq_getElem hi)
    cases Option.some.inj (actual.symm.trans hit)
    apply (a.mem_keys ..).mpr
    left
    rw [touched]
    exact List.mem_flatMap.mpr ⟨_,List.getElem_mem hi,(keys _).mp (List.mem_map_of_mem found)⟩
  · intro k listed absent
    have impossible (activity) (inList : activity ∈ batches.flatten)
        (used : k ∈ activity.touched ∨ ∃ v, (k,v) ∈ activity.hints) : False := by
      obtain ⟨input,_,inside⟩ := List.mem_flatMap.mp (eq ▸ inList : activity ∈ inputs.flatMap activities)
      obtain ⟨p,hp,same⟩ := List.mem_map.mp (posted input activity inside k used)
      have entry : p ∈ a.posts.reverse := List.mem_reverse.mpr (List.mem_flatMap.mpr ⟨activity,inList,hp⟩)
      simpa [same] using List.lookup_eq_none_iff.mp absent p entry
    rcases (a.mem_keys ..).mp listed with read | loaded | ⟨v,hint⟩
    · obtain ⟨b,h,mem⟩ := List.mem_flatMap.mp read
      exact (impossible b h (.inl mem)).elim
    · exact loaded
    · obtain ⟨b,h,mem⟩ := List.mem_flatMap.mp hint
      exact (impossible b h (.inr ⟨v,mem⟩)).elim

/-- The worker credits exactly the occupied hint chunks, in the same order as
their raw retirement groups. Outgoing refreshes supply no such chunks. -/
theorem localMemoryHints_of_submitted {image : ProgramImage} {banks : CommitmentStatement}
    {source target : ExecutionSnapshot} {ss : List SubmittedShard} {batches inputs}
    (checked : checkSubmitted image banks target source ss = true)
    (made : stockBatches? image (ss.map SubmittedShard.piece) = some batches)
    (read : (localMemorySchedule (ss.map SubmittedShard.piece)).mapM
      (fun item => localMemoryInput? image item.1 item.2) = some inputs) :
    (collectActivity batches.flatten).hints =
      inputs.flatMap (fun input => input.groups.flatMap fun g => (stockActivity g.instruction g.words).hints) := by
  have eq : batches.flatten = inputs.flatMap activities := schedule_agrees checked (i := 0) made read
  simp only [collectActivity,eq,List.flatMap_assoc]
  apply List.flatMap_congr
  intro input _
  simp only [activities,List.flatMap_append,List.flatMap_map,afterRefresh]
  split <;> simp

/-- Inspect raw retirement operations before constructing any MemoryLocal pair
or Global curve point. Each CPU read and register refresh must consume the
current word and advance its clock. Each padded HINT_READ post must agree with
the zero-clock initialization credited by the worker. -/
@[expose] def checkRetirementHistory (image : ProgramImage) (activity : Activity)
    (inputs : List LocalMemoryInput) : Bool :=
  let accesses := inputs.flatMap LocalMemoryInput.touches
  (activity.keys image.loadedWordAddresses).all fun k =>
    (accesses.foldlM MemoryTouch.step? (memoryOrigin image activity k)).isSome

/-- On the actual submitted arrays, consistent retirement inputs imply a
chronological chain at each key. The worker supplies all initial values and
the final event is determined by its own last-post lookup. -/
theorem localMemoryHandoffs_of_submitted {image : ProgramImage} {banks : CommitmentStatement}
    {source target : ExecutionSnapshot} {ss : List SubmittedShard} {batches inputs rows}
    (checked : checkSubmitted image banks target source ss = true)
    (made : stockBatches? image (ss.map SubmittedShard.piece) = some batches)
    (read : (localMemorySchedule (ss.map SubmittedShard.piece)).mapM
      (fun item => localMemoryInput? image item.1 item.2) = some inputs)
    (built : localMemoryRows? image (ss.map SubmittedShard.piece) = some rows)
    (history : LocalMemoryHistory inputs rows)
    (ok : checkRetirementHistory image (collectActivity batches.flatten) inputs = true) :
    let a := collectActivity batches.flatten
    (∀ edge ∈ rows.flatten, edge.1.key ∈ a.keys image.loadedWordAddresses) ∧
      ∀ k ∈ a.keys image.loadedWordAddresses, LookupAccessList.IsHandoffChain
        (memoryOrigin image a k) (rows.flatten.filter fun e => decide (e.1.key = k)) (memoryEnd image a k) := by
  let a := collectActivity batches.flatten
  obtain ⟨posts,covered,loaded⟩ := localMemoryStreams_of_submitted checked made read history
  refine ⟨covered,?_⟩
  intro k hk
  obtain ⟨last,flow⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ok k hk)
  have next := localMemoryRows?_handoff read built rfl flow
  have eq := LocalMemoryInput.last_post flow
  rw [← posts] at eq
  have final : last = memoryEnd image a k := by
    rw [eq]
    unfold a
    cases hit : (collectActivity batches.flatten).posts.reverse.lookup k with
    | some p => simp only [memoryEnd, memoryOrigin, hit,Option.getD_some]
    | none => simp [memoryEnd,memoryOrigin,hit,loaded k hk hit]
  rw [final] at next
  exact next

/-- Before the Core constructor attempts a curve lift, any bounded nonempty
ELF execution emits a local and global history at arbitrary cuts. When its
retirements respect stock initialization and chronology, the raw Global
messages already pair with the loaded image, independently of the placement. -/
theorem compileGlobalMemory?_messages (ctx : Context) (events : List ExecutionEvent)
    (cuts : List Nat) (place : MemoryPlacement) {file : ByteArray}
    (loaded : Elf.supervisor? file = some ctx.image)
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (active : events ≠ []) :
    ∃ shards chunks batches inputs traffic, compileGlobalMemory? ctx events cuts place = some (shards,chunks) ∧
      stockBatches? ctx.image (shards.map SubmittedShard.piece) = some batches ∧
      (localMemorySchedule (shards.map SubmittedShard.piece)).mapM
        (fun item => localMemoryInput? ctx.image item.1 item.2) = some inputs ∧
      shardInteractions? ctx.image (shards.map SubmittedShard.piece) chunks = some traffic ∧
      (checkRetirementHistory ctx.image (collectActivity batches.flatten) inputs = true →
        (traffic.flatMap FormalModel.StockGlobalInteraction.Interactions.received).Perm
          (FormalModel.StockProgramSetup.messages ctx.image none ++
            traffic.flatMap FormalModel.StockGlobalInteraction.Interactions.sent)) := by
  obtain ⟨_,_,ss,chunks,_,_,made,size,_,checked,inventory,lanes⟩ :=
    compileGlobalMemory?_complete ctx events cuts place run preset active
  rw [submitted_inventory] at inventory
  obtain ⟨batches,acts,rfl⟩ := Option.map_eq_some_iff.mp inventory
  obtain ⟨inputs,rows,read,built,history,len⟩ := localMemoryHistory_of_submitted checked acts
  have same := len.trans size
  refine ⟨ss,chunks,batches,inputs,List.zipWith FormalModel.StockGlobalInteraction.ofMemory rows chunks,
    made,acts,read,by simp [shardInteractions?,built,same],?_⟩
  intro ok
  obtain ⟨covered,flows⟩ := localMemoryHandoffs_of_submitted checked acts read built history ok
  exact (supervisor_message_balance_iff loaded _ same lanes).mpr
    (memoryEndpointsBalance_of_handoffs _ _ _ covered flows)

open FormalModel in
/-- On actual constructor output, coherent uncompressed retirements discharge
the signed message equality. The record bound and definedness of the ordered
curve scan remain separate obligations. -/
theorem compileElfCore?_global_sum_of_retirements {claim : ElfBootClaim} {hints : List Bytes}
    (run : claim.Executes hints) (budget : claim.limits.LE InstalledAssembly.fixedProviderPreset)
    {layout : SP1PublicValuesLayout} {cuts : List Nat} {place : MemoryPlacement} {nonce : Vector SP1Field 4}
    {w : ElfCoreWitness} (built : compileElfCore? claim layout hints cuts place nonce = some w)
    {key : SupervisorKey} (setup : elfMachineKey? claim.file layout = some key) :
    let pieces := w.shards.map SubmittedShard.piece
    ∃ image batches inputs fields, Elf.supervisor? claim.file = some image ∧
      stockBatches? image pieces = some batches ∧
      (localMemorySchedule pieces).mapM (fun item => localMemoryInput? image item.1 item.2) = some inputs ∧
      w.records.mapM (SP1PublicValues.decode? layout) = some fields ∧
      (checkRetirementHistory image (collectActivity batches.flatten) inputs = true →
        (StockGlobalSum.check key fields = true ↔ fields.length < 2^24 ∧
          (StockGlobalSum.scan (StockGlobalSum.coords key.initial_global_cumulative_sum) fields).isSome)) := by
  obtain ⟨image,batches,rows,traffic,elf,acts,got,found,paired⟩ :=
    compileElfCore?_memory_balance run budget built
  obtain ⟨boot,_,_,resolved,_,_,checked,_⟩ := compileElfCore?_native run budget built
  have imageEq : boot.image = image := by
    simp only [ElfBootClaim.resolve?,elf,Option.map_some,Option.some.injEq] at resolved
    exact congrArg BootClaim.image resolved.symm
  rw [imageEq] at checked
  obtain ⟨inputs,_,read,builtRows,hist,_⟩ := localMemoryHistory_of_submitted checked acts
  cases Option.some.inj (builtRows.symm.trans got)
  obtain ⟨image',fields,traffic',elf',decoded,found',close⟩ := compileElfCore?_global_sum built setup
  cases Option.some.inj (elf'.symm.trans elf)
  cases Option.some.inj (found'.symm.trans found)
  refine ⟨_,_,_,_,elf,acts,read,decoded,?_⟩
  intro ok
  obtain ⟨covered,chains⟩ := localMemoryHandoffs_of_submitted checked acts read got hist ok
  have messages := paired.mpr (memoryEndpointsBalance_of_handoffs _ _ _ covered chains)
  simpa only [StockGlobalInteraction.liftedSum?_perm messages,eq_self,and_true] using close

end SP1Clean.Export.NativeShard.SpatialReads.Payload
