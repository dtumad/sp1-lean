module

public import SP1Clean.Export.ShardMemoryInitialization

/-! # Fresh HINT_READ destinations suffice for the supervisor Global check

The published guest allocation discipline reserves a fresh word for every
padded destination. Check only addresses, starting with the complete ELF image.
The occupied chunks come from the native hint queue. Unoccupied padding posts
zero, exactly the credit for an unallocated word.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Semantics Machine TraceGen FormalModel.Shard FormalModel.StockMemoryLedger
open InstalledAssembly (Context SP1Field)

private def reserve (seen : Std.TreeSet Nat) (op : MemoryTouch) : Option (Std.TreeSet Nat) :=
  if op.pulled.isNone && seen.contains op.posted.key then none else some (seen.insert op.posted.key)

/-- Check in a single pass that each destination of HINT_READ, including padding,
is outside program setup and has had no earlier CPU or hint access. Only the
address and the distinction between a pull and an initializer matter. -/
def freshHintDestinations (image : ProgramImage) (inputs : List LocalMemoryInput) : Bool :=
  ((inputs.flatMap LocalMemoryInput.touches).foldlM reserve (Std.TreeSet.ofList image.loadedWordAddresses)).isSome

private theorem no_reset {seen finish : Std.TreeSet Nat} {ops : List MemoryTouch}
    (ok : ops.foldlM reserve seen = some finish) {k : Nat} (present : k ∈ seen) :
    ∀ op ∈ ops, op.posted.key = k → op.pulled.isSome := by
  induction ops generalizing seen with
  | nil => simp
  | cons op ops ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    unfold reserve at step
    split at step
    · contradiction
    · next fresh =>
      cases Option.some.inj step
      rw [List.forall_mem_cons]
      refine ⟨?_,ih rest (by simp [present])⟩
      intro key
      cases h : op.pulled <;> simp_all

private def Credits (hints : List (Nat × Nat)) (ops : List MemoryTouch) : Prop :=
  (∀ k v, (k,v) ∈ hints → (⟨⟨k,v,0⟩,none⟩ : MemoryTouch) ∈ ops) ∧
    ∀ op ∈ ops, op.pulled = none → op.posted.clock = 0 ∧ 32 ≤ op.posted.key ∧
      (op.posted.value = 0 ∨ (op.posted.key,op.posted.value) ∈ hints)

private theorem credits_flatMap {α : Type} {xs : List α}
    {f : α → List (Nat × Nat)} {g : α → List MemoryTouch}
    (all : ∀ x ∈ xs, Credits (f x) (g x)) : Credits (xs.flatMap f) (xs.flatMap g) := by
  constructor
  · intro k v listed
    obtain ⟨x,mem,inside⟩ := List.mem_flatMap.mp listed
    exact List.mem_flatMap.mpr ⟨x,mem,(all x mem).1 k v inside⟩
  · intro op listed init
    obtain ⟨x,mem,inside⟩ := List.mem_flatMap.mp listed
    obtain ⟨zero,high,h⟩ := (all x mem).2 op inside init
    exact ⟨zero,high,h.imp_right (fun hv => List.mem_flatMap.mpr ⟨x,mem,hv⟩)⟩

private theorem padding_zero (bytes : Bytes) (i : Nat) (beyond : (bytes.length + 7) / 8 ≤ i) :
    (HintQueue.wordValue bytes i).toNat = 0 := by
  have empty : HintQueue.wordBytes bytes i = Vector.replicate 8 0 := by
    apply Vector.ext
    intro j hj
    simp only [HintQueue.wordBytes,Vector.getElem_ofFn,Vector.getElem_replicate,
      List.getElem?_eq_none (by omega : bytes.length ≤ i * 8 + j)]
    rfl
  rw [HintQueue.wordValue,empty]
  rfl

private theorem word_credit {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    {i event g} (present : events[i]? = some event) (atRow : SparseTape.Retirement.At image source events rows i event g)
    (w : Bool × HintReadWordChip.RowInput SP1Field) (mem : w ∈ g.words) :
    32 ≤ Address.toNat w.2.1.address ∧
      ((Word.toBitVec64 w.2.1.ram.new_value).toNat = 0 ∨
       (Address.toNat w.2.1.address,(Word.toBitVec64 w.2.1.ram.new_value).toNat) ∈
         (stockActivity g.instruction g.words).hints) := by
  have words := atRow.words
  obtain ⟨current,frontier,_,recovered,_,emitted⟩ := routeMixedRows?_at routed present
  cases event with
  | ordinary =>
    simp [HintReadTransfers.rowsAt?,present] at words
    grind
  | syscall call =>
    by_cases read : call.rawCode = SyscallKind.hintRead.code
    · obtain ⟨_,_,_,cursor,_,bytes,_,_,reached,_,stored,_,node,_,_,_,size,_,span,_⟩ :=
        HintReadTransfers.of_admissibleExecution run present read
      cases Option.some.inj (recovered.symm.trans reached)
      let req : HintReadTransfers.Request := ⟨call.clock,cursor.2,call.arg1.toNat,bytes⟩
      have found : HintReadTransfers.rowsAt? image source events i = some (req.rows frontier current.sail) := by
        simp [HintReadTransfers.rowsAt?,present,read,reached,stored,node,req]
      have same := Option.some.inj (words.symm.trans found)
      have inst := Option.some.inj (atRow.instruction.symm.trans emitted)
      rw [same] at mem
      have posted : (Address.toNat w.2.1.address,Word.toBitVec64 w.2.1.ram.new_value) ∈
          (req.rows frontier current.sail).map (fun entry =>
            (Address.toNat entry.2.1.address,Word.toBitVec64 entry.2.1.ram.new_value)) :=
        List.mem_map_of_mem mem
      rw [req.writes frontier current.sail span] at posted
      obtain ⟨j,_,pair⟩ := List.mem_map.mp posted
      obtain ⟨key,value⟩ := Prod.mk.inj pair
      have high : 2^16 ≤ req.address := span.1
      rw [← key,← value,inst,same,stockActivity_hint_chunks req frontier current.sail _ call read size.symm span]
      refine ⟨by omega,?_⟩
      by_cases inside : j < (req.bytes.length + 7) / 8
      · exact .inr (List.mem_map.mpr ⟨j,List.mem_range.mpr inside,rfl⟩)
      · exact .inl (padding_zero _ _ (by omega))
    · simp [HintReadTransfers.rowsAt?,present,read] at words
      grind

private theorem group_credits {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {groups out} (found : SparseTape.retirements? image source events = some (groups,out)) :
    Credits (groups.flatMap fun g => (stockActivity g.instruction g.words).hints) (groups.flatMap retirementTouches) := by
  obtain ⟨_,routed,_⟩ := admissibleExecution_routeMixedRows run
  obtain ⟨_,_,got,_,count,entries⟩ := SparseTape.retirements?_of_admissible run routed
  cases Option.some.inj (found.symm.trans got)
  apply credits_flatMap
  intro g occurs
  constructor
  · intro k v credited
    obtain ⟨w,mem,eq⟩ := List.mem_map.mp (List.mem_of_mem_take credited)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact List.mem_append_right _ (List.mem_map.mpr ⟨w,mem,rfl⟩)
  · intro op listed init
    rcases List.mem_append.mp listed with cpu | hint
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp cpu
      contradiction
    obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hint
    obtain ⟨i,inside,rfl⟩ := List.mem_iff_getElem.mp occurs
    have present := List.getElem?_eq_getElem (l := events) (inside.trans_eq count)
    obtain ⟨_,hit,atCut⟩ := entries i _ present
    cases Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans hit)
    exact ⟨rfl,word_credit run routed present atCut w mem⟩

private theorem local_retirements {image : ProgramImage} {ss : List SubmittedShard} {inputs}
    (read : (localMemorySchedule (ss.map SubmittedShard.piece)).mapM
      (fun p => localMemoryInput? image p.1 p.2) = some inputs)
    {input : LocalMemoryInput} (occurs : input ∈ inputs) :
    ∃ s ∈ ss, ∃ out, SparseTape.retirements? image s.context.source s.tape = some (input.groups,out) := by
  obtain ⟨i,bound,atInput⟩ := List.getElem_of_mem occurs
  obtain ⟨len,pairs⟩ := List.forall₂_iff_get.mp ((List.mapM_option_eq_some_iff ..).mp read)
  have one := pairs i (len ▸ bound) bound
  rw [List.get_eq_getElem, List.get_eq_getElem,atInput] at one
  have item := List.getElem_mem (len ▸ bound : i < (localMemorySchedule (ss.map SubmittedShard.piece)).length)
  generalize (localMemorySchedule (ss.map SubmittedShard.piece))[i] = entry at item one
  obtain ⟨⟨p,_⟩,occurs,rfl⟩ := List.mem_map.mp item
  obtain ⟨s,member,rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx occurs)
  obtain ⟨⟨groups,out⟩,found,produced⟩ := Option.bind_eq_some_iff.mp one
  have same : input.groups = groups := by
    simp only [Option.bind_eq_bind,Option.bind_some] at produced
    split at produced
    · obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp produced
      cases Option.some.inj done
      rfl
    · cases Option.some.inj produced
      rfl
  exact ⟨s,member,out,by rwa [same]⟩

private theorem input_credits {image : ProgramImage} {ss : List SubmittedShard} {inputs}
    (admitted : ∀ s ∈ ss, AdmissibleExecution (.native SP1Prime) SP1Prime image s.context.source s.context.target s.tape)
    (read : (localMemorySchedule (ss.map SubmittedShard.piece)).mapM
      (fun p => localMemoryInput? image p.1 p.2) = some inputs) :
    Credits (inputs.flatMap (fun input => input.groups.flatMap fun g => (stockActivity g.instruction g.words).hints))
      (inputs.flatMap LocalMemoryInput.touches) := by
  apply credits_flatMap
  intro input occurs
  obtain ⟨s,member,_,found⟩ := local_retirements read occurs
  have given := group_credits (admitted s member) found
  rw [LocalMemoryInput.touches]
  refine ⟨fun k v h => List.mem_append_left _ (given.1 k v h),?_⟩
  intro op h init
  rcases List.mem_append.mp h with a | b
  · exact given.2 op a init
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
    contradiction

/-- A tape with no HINT_READ trivially satisfies the address discipline, even
if it contains arbitrary other syscalls, CPU accesses, and register refreshes. -/
theorem freshHintDestinations_of_no_hintRead {image : ProgramImage} {ss : List SubmittedShard} {inputs}
    (admitted : ∀ s ∈ ss, AdmissibleExecution (.native SP1Prime) SP1Prime image s.context.source s.context.target s.tape)
    (read : (localMemorySchedule (ss.map SubmittedShard.piece)).mapM
      (fun p => localMemoryInput? image p.1 p.2) = some inputs)
    (quiet : ∀ call, ExecutionEvent.syscall call ∈ ss.flatMap SubmittedShard.tape →
      call.rawCode ≠ SyscallKind.hintRead.code) :
    freshHintDestinations image inputs = true := by
  have regular (op) (member : op ∈ inputs.flatMap LocalMemoryInput.touches) : op.pulled.isSome := by
    obtain ⟨input,occurs,inRow⟩ := List.mem_flatMap.mp member
    rcases List.mem_append.mp inRow with access | refresh
    · obtain ⟨g,atGroup,entry⟩ := List.mem_flatMap.mp access
      rcases List.mem_append.mp entry with cpu | hint
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp cpu
        rfl
      obtain ⟨_,inWords,rfl⟩ := List.mem_map.mp hint
      obtain ⟨s,inShards,_,found⟩ := local_retirements read occurs
      have run := admitted s inShards
      obtain ⟨_,routed,_⟩ := admissibleExecution_routeMixedRows run
      obtain ⟨_,_,got,_,count,entries⟩ := SparseTape.retirements?_of_admissible run routed
      cases Option.some.inj (found.symm.trans got)
      obtain ⟨i,inside,rfl⟩ := List.mem_iff_getElem.mp atGroup
      have present := List.getElem?_eq_getElem (l := s.tape) (inside.trans_eq count)
      generalize s.tape[i] = event at present
      obtain ⟨_,hit,atCut⟩ := entries i _ present
      cases Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans hit)
      have impossible : HintReadTransfers.rowsAt? image s.context.source s.tape i = some [] := by
        cases event with
        | ordinary => simp [HintReadTransfers.rowsAt?,present]
        | syscall call =>
          have skip := quiet call (List.mem_flatMap.mpr ⟨s,inShards,List.mem_of_getElem? present⟩)
          simp [HintReadTransfers.rowsAt?,present,skip]
      rw [Option.some.inj (atCut.words.symm.trans impossible)] at inWords
      contradiction
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp refresh
      rfl
  unfold freshHintDestinations
  generalize inputs.flatMap LocalMemoryInput.touches = ops at regular ⊢
  generalize Std.TreeSet.ofList image.loadedWordAddresses = seen
  induction ops generalizing seen with
  | nil => rfl
  | cons op ops ih =>
    have pull := regular op List.mem_cons_self
    rw [List.foldlM_cons,show reserve seen op = Option.some (seen.insert op.posted.key) by
      cases h : op.pulled <;> simp_all [reserve]]
    exact ih (fun t h => regular t (List.mem_cons_of_mem op h)) _

private theorem unallocated_word {file : ByteArray} {image : ProgramImage}
    (loaded : Elf.supervisor? file = some image) {k : Nat}
    (canonical : (location k).busAddress = k) (absent : k ∉ image.loadedWordAddresses) :
    (image.initialMemory.readWord k).toNat = 0 := by
  rw [Elf.supervisor_memory_word loaded]
  have bytes : image.loadedBytes.wordBytes k = Vector.replicate 8 0 := by
    apply Vector.ext
    intro i hi
    simp only [ByteMemory.wordBytes,Vector.getElem_ofFn,Vector.getElem_replicate]
    apply ByteMemory.read_eq_zero_of_absent
    intro e he eq
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp he
    change b.1.toNat = k + i at eq
    by_cases small : k < 32
    · obtain ⟨p,parsed,_,same⟩ := (Elf.supervisor?_eq_some_iff ..).mp loaded
      obtain ⟨_,_,_,_,_,_,valid,_⟩ := (Elf.load?_eq_some_iff ..).mp parsed
      rw [same] at valid
      have low : 2^16 ≤ b.1.toNat := (valid.2.2.2.2.1 b mem).1
      omega
    · simp only [location,small,↓reduceIte,MemLoc.busAddress] at canonical
      apply absent
      refine List.mem_map.mpr ⟨b,mem,?_⟩
      change b.1.toNat / 8 * 8 = k
      omega
  rw [ByteMemory.readWord,bytes]
  rfl

private theorem credited_zero {k : Nat} {a : Activity} (none : ∀ v, (k,v) ∉ a.hints) :
    a.hints.reverse.lookup k = Option.none := by
  apply List.lookup_eq_none_iff.mpr
  rintro ⟨j,v⟩ member
  simp only [bne_iff_ne]
  intro same
  subst j
  exact none v (List.mem_reverse.mp member)

private theorem firstUse_fresh {file : ByteArray} {image : ProgramImage}
    (loaded : Elf.supervisor? file = some image) {k : Nat} (canonical : (location k).busAddress = k)
    {a : Activity} {ops : List MemoryTouch}
    (recorded : ∀ v, (k,v) ∈ a.hints → (⟨⟨k,v,0⟩,none⟩ : MemoryTouch) ∈ ops)
    (credit : ∀ op ∈ ops, op.pulled = none → op.posted.clock = 0 ∧ 32 ≤ op.posted.key ∧
      (op.posted.value = 0 ∨ (op.posted.key,op.posted.value) ∈ a.hints))
    {seen finish : Std.TreeSet Nat} (guarded : k ∈ image.loadedWordAddresses → k ∈ seen)
    (ok : ops.foldlM reserve seen = some finish) :
    firstUseMatchesOrigin (memoryOrigin image a k) (some (image.initialMemory.readWord k).toNat) ops = true := by
  induction ops generalizing seen with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    have fresh : op.pulled = none → op.posted.key ∉ seen := by
      intro init present
      simp [reserve,init,present] at step
    unfold reserve at step
    split at step
    · contradiction
    cases Option.some.inj step
    by_cases same : op.posted.key = k
    · have tail := no_reset rest (show k ∈ seen.insert op.posted.key by simp [same])
      have unique (v : Nat) (h : (k,v) ∈ a.hints) : op = ⟨⟨k,v,0⟩,none⟩ := by
        rcases List.mem_cons.mp (recorded v h) with one | later
        · exact one.symm
        · cases tail _ later rfl
      have hit : op.posted.key = (memoryOrigin image a k).key := same
      simp only [firstUseMatchesOrigin,hit,↓reduceIte,Bool.and_eq_true]
      constructor
      · cases pull : op.pulled with
        | some v =>
          have empty := credited_zero (k := k) (a := a) (fun v hv => by rw [unique v hv] at pull; contradiction)
          by_cases known : k ∈ image.loadedWordAddresses
          · simp [memoryOrigin,known]
          · simp [memoryOrigin,known,empty,unallocated_word loaded canonical known]
        | none =>
          obtain ⟨stamp,high,occupied⟩ := credit op List.mem_cons_self pull
          rw [same] at high occupied
          have missing : k ∉ image.loadedWordAddresses := fun h => fresh pull (same.symm ▸ guarded h)
          have val : (a.hints.reverse.lookup k).getD 0 = op.posted.value := by
            cases found : a.hints.reverse.lookup k with
            | some v =>
              obtain ⟨_,_,split,_⟩ := List.lookup_eq_some_iff.mp found
              have inside : (k,v) ∈ a.hints := List.mem_reverse.mp (by rw [split]; simp)
              rw [unique v inside]
              rfl
            | none =>
              rcases occupied with zero | listed
              · exact zero.symm
              · have := List.lookup_eq_none_iff.mp found (k,op.posted.value) (List.mem_reverse.mpr listed)
                simp at this
          have eq : memoryOrigin image a k = op.posted := by
            simp only [memoryOrigin,missing,show ¬ k < 32 by omega,false_and,↓reduceIte,val]
            exact congrArg₂ (fun k t => Event.mk k op.posted.value t) same.symm stamp.symm
          simp [eq]
      · apply List.all_eq_true.mpr
        intro later hl
        by_cases eq : later.posted.key = k
        · simp [tail later hl eq]
        · simp [memoryOrigin,eq]
    · have miss : op.posted.key ≠ (memoryOrigin image a k).key := same
      simp only [firstUseMatchesOrigin,miss,↓reduceIte]
      apply ih _ (fun t mem => credit t (List.mem_cons_of_mem op mem))
        (fun h => by simp [guarded h]) rest
      intro v hv
      rcases List.mem_cons.mp (recorded v hv) with eq | mem
      · subst op; contradiction
      · exact mem

/-- Address freshness alone determines all first credits. Every occupied
initializer occurs in the worker inventory and the mandatory empty padding
word is zero whenever the worker omits it. -/
theorem checkInitializers_of_fresh {ctx : Context} {events : List ExecutionEvent} {file : ByteArray}
    (loaded : Elf.supervisor? file = some ctx.image)
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
    (input : HostInputs) (boot : ctx.source = bootSource ctx.image input)
    {cuts : List Nat} {place : MemoryPlacement} {ss chunks batches inputs}
    (made : compileGlobalMemory? ctx events cuts place = some (ss,chunks)) (active : events ≠ [])
    (acts : stockBatches? ctx.image (ss.map SubmittedShard.piece) = some batches)
    (read : (localMemorySchedule (ss.map SubmittedShard.piece)).mapM
      (fun p => localMemoryInput? ctx.image p.1 p.2) = some inputs)
    (fresh : freshHintDestinations ctx.image inputs = true) :
    checkInitializers ctx.image (collectActivity batches.flatten) inputs = true := by
  have admitted := compileGlobalMemory?_admitted run preset made
  obtain ⟨checked,opens⟩ := compileGlobalMemory?_worker run preset input boot made active acts
  have credits := input_credits admitted read
  rw [← localMemoryHints_of_submitted checked acts read] at credits
  obtain ⟨finish,ok⟩ := Option.isSome_iff_exists.mp fresh
  apply List.all_eq_true.mpr
  intro k hk
  have key := (workerKey_canonical opens hk).1
  exact firstUse_fresh loaded key (credits.1 k) credits.2 (fun h => by simpa using h) ok

/-- Before any curve lift or wire publication, arbitrary cuts of a nonempty
boot execution with fresh hint destinations pair every received message with
a setup or sent message. Empty and deferred records retain their positions. -/
theorem compileGlobalMemory?_messages_of_fresh (ctx : Context) (events : List ExecutionEvent)
    (cuts : List Nat) (place : MemoryPlacement) {file : ByteArray}
    (loaded : Elf.supervisor? file = some ctx.image)
    (input : HostInputs) (boot : ctx.source = bootSource ctx.image input)
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (active : events ≠ []) :
    ∃ shards chunks inputs traffic, compileGlobalMemory? ctx events cuts place = some (shards,chunks) ∧
      (localMemorySchedule (shards.map SubmittedShard.piece)).mapM
        (fun item => localMemoryInput? ctx.image item.1 item.2) = some inputs ∧
      shardInteractions? ctx.image (shards.map SubmittedShard.piece) chunks = some traffic ∧
      (freshHintDestinations ctx.image inputs = true →
        (traffic.flatMap FormalModel.StockGlobalInteraction.Interactions.received).Perm
          (FormalModel.StockProgramSetup.messages ctx.image none ++
            traffic.flatMap FormalModel.StockGlobalInteraction.Interactions.sent)) := by
  obtain ⟨ss,chunks,_,inputs,traffic,made,acts,read,found,messages⟩ :=
    compileGlobalMemory?_messages ctx events cuts place loaded run preset active
  refine ⟨ss,chunks,inputs,traffic,made,read,found,fun fresh => messages ?_⟩
  exact checkRetirementHistory_of_initializers run preset input boot made active acts read
    (checkInitializers_of_fresh loaded run preset input boot made active acts read fresh)

open FormalModel in
/-- Address freshness suffices to remove the signed message obligation from
the actual Global scan on supervisor ELF constructor output. -/
theorem compileElfCore?_global_sum_of_fresh {claim : ElfBootClaim} {hints : List Bytes}
    (run : claim.Executes hints) (budget : claim.limits.LE InstalledAssembly.fixedProviderPreset)
    {layout : SP1PublicValuesLayout} {cuts : List Nat} {place : MemoryPlacement} {nonce : Vector SP1Field 4}
    {w : ElfCoreWitness} (built : compileElfCore? claim layout hints cuts place nonce = some w)
    {key : SupervisorKey} (setup : elfMachineKey? claim.file layout = some key) :
    let pieces := w.shards.map SubmittedShard.piece
    ∃ image inputs fields, Elf.supervisor? claim.file = some image ∧
      (localMemorySchedule pieces).mapM (fun item => localMemoryInput? image item.1 item.2) = some inputs ∧
      w.records.mapM (SP1PublicValues.decode? layout) = some fields ∧
      (freshHintDestinations image inputs = true →
        (StockGlobalSum.check key fields = true ↔ fields.length < 2^24 ∧
          (StockGlobalSum.scan (StockGlobalSum.coords key.initial_global_cumulative_sum) fields).isSome)) := by
  obtain ⟨image,_,inputs,fields,elf,acts,read,decoded,close⟩ :=
    compileElfCore?_global_sum_of_initializers run budget built setup
  refine ⟨image,inputs,fields,elf,read,decoded,fun fresh => close ?_⟩
  obtain ⟨ctx,_,host,loaded,admitted,limits,source,made,active⟩ := compileElfCore?_memory_run run budget built
  cases Option.some.inj (loaded.symm.trans elf)
  exact checkInitializers_of_fresh loaded admitted limits host source made active acts read fresh

open FormalModel in
/-- For a boot with no HINT_READ the Global criterion requires no memory
hypotheses at all. All other syscalls and arbitrary CPU cuts remain available. -/
theorem compileElfCore?_global_sum_of_no_hintRead {claim : ElfBootClaim} {hints : List Bytes}
    (run : claim.Executes hints) (budget : claim.limits.LE InstalledAssembly.fixedProviderPreset)
    {layout : SP1PublicValuesLayout} {cuts : List Nat} {place : MemoryPlacement} {nonce : Vector SP1Field 4}
    {w : ElfCoreWitness} (built : compileElfCore? claim layout hints cuts place nonce = some w)
    {key : SupervisorKey} (setup : elfMachineKey? claim.file layout = some key)
    (quiet : ∀ call, ExecutionEvent.syscall call ∈ w.shards.flatMap SubmittedShard.tape →
      call.rawCode ≠ SyscallKind.hintRead.code) :
    ∃ fields, w.records.mapM (SP1PublicValues.decode? layout) = some fields ∧
      (StockGlobalSum.check key fields = true ↔ fields.length < 2^24 ∧
        (StockGlobalSum.scan (StockGlobalSum.coords key.initial_global_cumulative_sum) fields).isSome) := by
  obtain ⟨_,_,fields,elf,read,decoded,close⟩ := compileElfCore?_global_sum_of_fresh run budget built setup
  obtain ⟨ctx,_,_,loaded,admitted,limits,_,made,_⟩ := compileElfCore?_memory_run run budget built
  cases Option.some.inj (loaded.symm.trans elf)
  exact ⟨fields,decoded,close (freshHintDestinations_of_no_hintRead
    (compileGlobalMemory?_admitted admitted limits made) read quiet)⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
