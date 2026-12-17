module

public import SP1Clean.Export.ShardMemoryHandoffs

/-! # The first use of a stock supervisor address

The native transfer proof already authenticates every CPU pull and clock.
At an active cut the final CPU access is strictly earlier than the register
refresh. This leaves just the first-use convention for RAM initializers.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Semantics Machine TraceGen FormalModel.Shard FormalModel.StockMemoryLedger
open InstalledAssembly (Context SP1Field)

/-- At the first access, check the credited origin against either the boot word or
the initializer. Later CPU values and clocks are derived from native execution. -/
@[expose] def firstUseMatchesOrigin (origin : Event) (source : Option Nat) : List MemoryTouch → Bool
  | [] => true
  | op :: rest =>
    if op.posted.key = origin.key then
      (if op.pulled.isSome then some origin.value == source else op.posted == origin) &&
        rest.all fun later => later.posted.key != origin.key || later.pulled.isSome
    else firstUseMatchesOrigin origin source rest

/-- At a CPU-first address the worker must credit the boot word. A hint may
supply the first word, including padding, only if that entire post agrees with
the worker's credited initialization. No later initializer may reset the address.
This check does not inspect CPU pulls, their clocks or the local endpoint rows. -/
@[expose] def checkInitializers (image : ProgramImage) (activity : Activity) (inputs : List LocalMemoryInput) : Bool :=
  let ops := inputs.flatMap LocalMemoryInput.touches
  (activity.keys image.loadedWordAddresses).all fun k =>
    firstUseMatchesOrigin (memoryOrigin image activity k) (some (image.initialMemory.readWord k).toNat) ops

private theorem firstUse_after {held : Event} {ops : List MemoryTouch}
    (noInit : ∀ op ∈ ops, op.posted.key = held.key → op.pulled.isSome) :
    firstUseMatchesOrigin held (some held.value) ops = true := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.forall_mem_cons] at noInit
    by_cases same : op.posted.key = held.key
    · simp [firstUseMatchesOrigin,same,noInit.1 same,List.all_eq_true]
      exact fun op mem => or_iff_not_imp_left.mpr (fun h => noInit.2 _ mem (not_not.mp h))
    · simp [firstUseMatchesOrigin,same,ih noInit.2]

private theorem firstUse_step {op : MemoryTouch} {ops : List MemoryTouch}
    {held : Event} {source : Option Nat}
    (compatible : firstUseMatchesOrigin held source (op :: ops) = true)
    (key : op.posted.key = held.key)
    (read : ∀ v, op.pulled = some v → source = some v ∧ held.clock < op.posted.clock) :
    MemoryTouch.step? held op = some op.posted ∧ firstUseMatchesOrigin op.posted (some op.posted.value) ops = true := by
  simp only [firstUseMatchesOrigin,key,↓reduceIte,Bool.and_eq_true] at compatible
  constructor
  · cases h : op.pulled with
    | none =>
      have eq : op.posted = held := by simpa [h] using compatible.1
      simp [MemoryTouch.step?,h,eq]
    | some v =>
      obtain ⟨val,time⟩ := read _ h
      have eq : held.value = v := by simpa [h,val] using compatible.1
      simp [MemoryTouch.step?,h,key,eq,time]
  · apply firstUse_after
    intro later mem same
    simpa [same,key] using List.all_eq_true.mp compatible.2 later mem

private theorem cpu_window {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (row : MixedCompiledRow) (occurs : row ∈ rows)
    (r : MemoryHistoryAccess) (member : r ∈ MixedMemoryHistory.cpu row) :
    source.clock < r.current ∧ r.current + 2 ≤ target.clock := by
  obtain ⟨_,same,len⟩ := admissibleExecution_routeMixedRows run
  cases Option.some.inj (routed.symm.trans same)
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp occurs
  have present := List.getElem?_eq_getElem (l := events) (hi.trans_eq len)
  generalize events[i] = event at present
  obtain ⟨before,f,path,atCut,_⟩ := admissibleExecution_mixedAccessPrefix run i
  obtain ⟨_,_,_,found,_,emitted⟩ := routeMixedRows?_at routed present
  cases Option.some.inj (atCut.symm.trans found)
  have start : source.clock ≤ before.clock := by
    rw [replayEvents?_clock (events := events.take i) path]
    exact Nat.le_add_right _ _
  have ending := run.1.2.clock_at present path
  cases event with
  | ordinary =>
    obtain ⟨view,out,_,compiled,record⟩ := emitted
    rw [← eq,(List.getElem?_eq_some_iff.mp record).2,MixedMemoryHistory.cpu,
      (compileInstructionEvent?_coordinates compiled).1,compileInstructionEvent?_schedule compiled] at member
    obtain ⟨lo,hi⟩ := MemoryHistoryAccess.current_in_window _ _ _ member
    change before.clock + 8 ≤ target.clock at ending
    omega
  | syscall call =>
    rw [← eq,(List.getElem?_eq_some_iff.mp emitted).2,MixedMemoryHistory.cpu] at member
    obtain ⟨lo,hi⟩ := MemoryHistoryAccess.current_in_window _ _ _ member
    change before.clock + 264 ≤ target.clock at ending
    omega

private def projects (source target : Nat) (op : MemoryTouch) (r : MemoryHistoryAccess) : Prop :=
  op.posted.key = r.loc.busAddress ∧ op.posted.value = r.pushed.toNat ∧
    (op.pulled = none ∧ op.posted.clock = 0 ∨
      op.pulled = some r.pulled.toNat ∧ op.posted.clock = r.current ∧ source < r.current ∧ r.current + 2 ≤ target)

private theorem retirement_projects {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    {groups out} (found : SparseTape.retirements? image source events = some (groups,out)) :
    List.Forall₂ (projects source.clock target.clock) (groups.flatMap retirementTouches)
      (MixedMemoryHistory.stream image source events rows) := by
  obtain ⟨_,same,len⟩ := admissibleExecution_routeMixedRows run
  cases Option.some.inj (routed.symm.trans same)
  obtain ⟨_,_,got,_,count,entries⟩ := SparseTape.retirements?_of_admissible run routed
  cases Option.some.inj (found.symm.trans got)
  obtain ⟨instructions,_,stream⟩ := SparseTape.physical_histories count len entries
  rw [← stream,List.flatMap_def,List.flatMap_def]
  apply List.rel_flatten
  rw [List.forall₂_map_right_iff,List.forall₂_map_left_iff,List.forall₂_same]
  intro g occurs
  apply List.rel_append
  · rw [List.forall₂_map_left_iff,List.forall₂_same]
    exact fun r mem => ⟨rfl,rfl,.inr ⟨rfl,rfl,cpu_window run routed _ (instructions ▸ List.mem_map_of_mem occurs) r mem⟩⟩
  · rw [List.forall₂_map_right_iff,List.forall₂_map_left_iff,List.forall₂_same]
    intro w mem
    obtain ⟨i,inside,atRow⟩ := List.getElem_of_mem occurs
    obtain ⟨_,hit,atCut⟩ := entries i _ (List.getElem?_eq_getElem (inside.trans_eq count))
    cases Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans hit)
    have member : w ∈ ((HintReadTransfers.rowsAt? image source events i).getD []) := by
      rw [atCut.words,atRow]
      exact mem
    exact ⟨(MixedMemoryHistory.rowsAt_hint_address run member).symm,rfl,.inl ⟨rfl,rfl⟩⟩

private def transfer (r : MemoryHistoryAccess) : (Nat × Option (BitVec 64)) × (Nat × Option (BitVec 64)) :=
  ((r.previous,some r.pulled),(r.current,some r.pushed))

private theorem projected_scan {lo hi : Nat} {ops extra : List MemoryTouch} {records : List MemoryHistoryAccess}
    (pairs : List.Forall₂ (projects lo hi) ops records)
    (canonical : MemoryAddressesCanonical records) (strict : ∀ r ∈ records, r.previous < r.current)
    {loc : MemLoc} (valid : loc.CanonicalAddress) {start : Event} (key : start.key = loc.busAddress)
    {f g : Nat} {value final : Option (BitVec 64)}
    (chain : LookupAccessList.IsHandoffChain (f,value) ((memoryHistoryAt records loc).map transfer) (g,final))
    (previous : start.clock ≤ max lo f) (ok : firstUseMatchesOrigin start (value.map BitVec.toNat) (ops ++ extra) = true) :
    ∃ last, ops.foldlM MemoryTouch.step? start = some last ∧ last.key = loc.busAddress ∧
      (last.clock = start.clock ∨ last.clock + 2 ≤ hi ∨ last.clock = 0) ∧
      firstUseMatchesOrigin last (final.map BitVec.toNat) extra = true := by
  induction pairs generalizing f value start with
  | nil =>
    have same : (f,value) = (g,final) := chain
    cases same
    exact ⟨start,rfl,key,.inl rfl,ok⟩
  | @cons op r ops records proj _ ih =>
    have rest : MemoryAddressesCanonical records := fun a h => canonical a (List.mem_cons_of_mem _ h)
    have inc : ∀ a ∈ records, a.previous < a.current := fun a h => strict a (List.mem_cons_of_mem _ h)
    have left := canonical r List.mem_cons_self
    have ordered := strict r List.mem_cons_self
    rw [List.foldlM_cons,Option.bind_eq_bind]
    rw [List.cons_append] at ok
    by_cases same : r.loc = loc
    · have hit : op.posted.key = start.key := by rw [proj.1,same,key]
      simp only [memoryHistoryAt,List.filter_cons,same,decide_true,↓reduceIte,List.map_cons,
        LookupAccessList.IsHandoffChain,transfer,Prod.mk.injEq] at chain
      obtain ⟨⟨rfl,rfl⟩,tail⟩ := chain
      have step := firstUse_step ok hit (by
        intro v pulled
        rcases proj.2.2 with init | ⟨read,stamp,after,_⟩
        · simp [init.1] at pulled
        · cases Option.some.inj (read.symm.trans pulled)
          exact ⟨rfl,by omega⟩)
      rw [step.1,Option.bind_some]
      have stamp : op.posted.clock ≤ max lo r.current := by
        rcases proj.2.2 with h | h
        · rw [h.2]; exact Nat.zero_le _
        · rw [h.2.1]; exact le_max_right _ _
      have next := step.2
      rw [proj.2.1] at next
      obtain ⟨last,flow,lastKey,bound,ready⟩ := ih rest inc (hit.trans key) tail stamp next
      refine ⟨last,flow,lastKey,?_,ready⟩
      rcases bound with prior | done
      · rcases proj.2.2 with h | h
        · exact .inr (.inr (prior.trans h.2))
        · exact .inr (.inl (by rw [prior,h.2.1]; exact h.2.2.2))
      · exact .inr done
    · have miss : op.posted.key ≠ start.key := by
        intro eq
        exact same (MemLoc.busAddress_injective_of_canonical left valid (proj.1.symm.trans (eq.trans key)))
      simp only [memoryHistoryAt,List.filter_cons,same,decide_false,Bool.false_eq_true,ite_false] at chain
      simp only [firstUseMatchesOrigin,miss,↓reduceIte] at ok
      rw [show MemoryTouch.step? start op = some start by simp [MemoryTouch.step?,miss],Option.bind_some]
      exact ih rest inc key chain previous ok

private def word (s : ExecutionState) (loc : MemLoc) : Option Nat := (locContent s.sail loc).map BitVec.toNat

private def fetch (s : ExecutionSnapshot) (k : Nat) : Option (Nat × Nat × Nat) := do
  let w ← s.sail.locationValues (.reg (BitVec.ofNat 5 k))
  return (k,w.toNat,s.clock - 1)

private def refreshTouch (p : Nat × Nat × Nat) : MemoryTouch := ⟨⟨p.1,p.2.1,p.2.2⟩,some p.2.1⟩

private theorem refresh_scan {s : ExecutionSnapshot} {loc : MemLoc} (legal : loc.CanonicalAddress)
    {ks : List Nat} (small : ∀ k ∈ ks, k < 32) (unique : ks.Nodup)
    {posts} (built : ks.mapM (fetch s) = some posts)
    {start : Event} (key : start.key = loc.busAddress)
    (before : start.clock ≤ s.clock) (early : start.key ∈ ks → start.clock < s.clock - 1)
    {extra} (ok : firstUseMatchesOrigin start (word s.realize loc) (posts.map refreshTouch ++ extra) = true) :
    ∃ last, (posts.map refreshTouch).foldlM MemoryTouch.step? start = some last ∧
      last.key = loc.busAddress ∧ last.clock ≤ s.clock ∧ firstUseMatchesOrigin last (word s.realize loc) extra = true := by
  induction ks generalizing start posts with
  | nil =>
    cases built
    exact ⟨start,rfl,key,before,ok⟩
  | cons k ks ih =>
    obtain ⟨low,bounds⟩ := List.forall_mem_cons.mp small
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    rw [List.mapM_cons] at built
    obtain ⟨p,made,tail⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨ps,more,joined⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj joined
    obtain ⟨v,read,eq⟩ := Option.bind_eq_some_iff.mp made
    cases Option.some.inj eq
    rw [List.map_cons,List.cons_append] at ok
    rw [List.map_cons,List.foldlM_cons]
    let op := refreshTouch (k,v.toNat,s.clock-1)
    by_cases hit : k = start.key
    · have same : loc = .reg (BitVec.ofNat 5 k) := by
        apply MemLoc.busAddress_injective_of_canonical legal trivial
        exact key.symm.trans (hit.symm.trans (Nat.mod_eq_of_lt low).symm)
      rw [SailSnapshot.locationValues_eq] at read
      have val : word s.realize loc = some v.toNat := by
        rw [same]
        change (locContent s.sail.realize _).map _ = _
        rw [read]
        rfl
      have stamp := early (by simp [hit])
      have step := firstUse_step (op := op) ok hit (by
        intro w pulled
        cases Option.some.inj pulled
        exact ⟨val,stamp⟩)
      rw [step.1]
      have ready := step.2
      have value : some op.posted.value = word s.realize loc := val.symm
      rw [value] at ready
      exact ih bounds distinct more (hit.trans key) (Nat.sub_le _ _) (fun found => (fresh found).elim) ready
    · have different : op.posted.key ≠ start.key := hit
      have miss : MemoryTouch.step? start op = some start := by simp [MemoryTouch.step?,different]
      rw [miss]
      change firstUseMatchesOrigin start _ (op :: _) = true at ok
      simp only [firstUseMatchesOrigin,different,↓reduceIte] at ok
      exact ih bounds distinct more key before (fun h => early (List.mem_cons_of_mem k h)) ok

private theorem local_scan {image : ProgramImage} {s : SubmittedShard} {later : Bool}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image s.context.source s.context.target s.tape)
    {input : LocalMemoryInput} (localRead : localMemoryInput? image s.piece (!s.tape.isEmpty && later) = some input)
    {loc : MemLoc} (legal : loc.CanonicalAddress)
    {start : Event} (key : start.key = loc.busAddress) (before : start.clock ≤ s.context.source.clock)
    {extra} (ok : firstUseMatchesOrigin start (word s.context.source.realize loc) (input.touches ++ extra) = true) :
    ∃ last, input.touches.foldlM MemoryTouch.step? start = some last ∧
      last.key = loc.busAddress ∧ last.clock ≤ s.context.target.clock ∧
      firstUseMatchesOrigin last (word s.context.target.realize loc) extra = true := by
  obtain ⟨rows,routed,_⟩ := admissibleExecution_routeMixedRows run
  obtain ⟨groups,_,found,_⟩ := SparseTape.retirements?_of_admissible run routed
  have pairs := retirement_projects run routed found
  obtain ⟨_,_,transfer,strict⟩ := MixedMemoryHistory.records run routed
  have data : ∃ posts, input = ⟨groups,posts⟩ ∧
      (if !s.tape.isEmpty && later then (registerRefresh? s.context.target).map Activity.posts else some []) =
        some posts := by
    simp only [localMemoryInput?,found,Option.bind_eq_bind,Option.bind_some] at localRead
    split at localRead
    · next h =>
      obtain ⟨posts,refresh,built⟩ := Option.bind_eq_some_iff.mp localRead
      exact ⟨posts,(Option.some.inj built).symm,by rwa [ite_eq_left h]⟩
    · next h => exact ⟨[],(Option.some.inj localRead).symm,by rw [ite_eq_right h]⟩
  obtain ⟨posts,rfl,refresh⟩ := data
  simp only [LocalMemoryInput.touches,List.append_assoc] at ok
  obtain ⟨mid,first,midKey,time,ready⟩ := projected_scan pairs (MixedMemoryHistory.canonical run routed) strict
    legal key (transfer loc) (before.trans (le_max_left _ _)) ok
  have stamp : s.context.target.clock = s.context.source.clock + (s.tape.map ExecutionEvent.duration).sum :=
    replayEvents?_clock run.1.2.replay
  have middle : mid.clock ≤ s.context.target.clock := by omega
  rw [LocalMemoryInput.touches,List.foldlM_append,first]
  split at refresh
  · next active =>
    have low : s.context.source.clock + 2 ≤ s.context.target.clock := by
      cases h : s.tape with
      | nil => simp [h] at active
      | cons e es =>
        rw [h,List.map_cons,List.sum_cons] at stamp
        cases e <;> simp only [ExecutionEvent.duration_ordinary,ExecutionEvent.duration_syscall] at stamp <;> omega
    obtain ⟨a,made,rfl⟩ := Option.map_eq_some_iff.mp refresh
    obtain ⟨ps,computed,same⟩ := Option.bind_eq_some_iff.mp made
    cases Option.some.inj same
    exact refresh_scan legal (fun _ h => List.mem_range.mp h) List.nodup_range computed midKey middle
      (fun _ => by omega) ready
  · cases Option.some.inj refresh
    exact ⟨mid,rfl,midKey,middle,ready⟩

private theorem submitted_scan {image : ProgramImage} {banks : CommitmentStatement}
    {source target : ExecutionSnapshot} {ss : List SubmittedShard} {inputs}
    (checked : checkSubmitted image banks target source ss = true)
    (admitted : ∀ s ∈ ss, AdmissibleExecution (.native SP1Prime) SP1Prime image s.context.source s.context.target s.tape)
    (found : (localMemorySchedule (ss.map SubmittedShard.piece)).mapM
      (fun p => localMemoryInput? image p.1 p.2) = some inputs)
    {loc : MemLoc} (legal : loc.CanonicalAddress)
    {start : Event} (key : start.key = loc.busAddress) (before : start.clock ≤ source.clock)
    (ok : firstUseMatchesOrigin start (word source.realize loc) (inputs.flatMap LocalMemoryInput.touches) = true) :
    ((inputs.flatMap LocalMemoryInput.touches).foldlM MemoryTouch.step? start).isSome := by
  induction ss generalizing source start inputs with
  | nil => cases found; rfl
  | cons s ss ih =>
    simp only [checkSubmitted,Bool.and_eq_true] at checked
    have linked := (ExecutionSnapshot.equivalent_iff ..).mp checked.1.1.2
    have active := admitted s List.mem_cons_self
    rw [List.map_cons,localMemorySchedule_cons,List.mapM_cons] at found
    obtain ⟨input,localRead,tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨is,more,done⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj done
    rw [List.flatMap_cons,linked] at ok
    have timed : start.clock ≤ source.realize.clock := before
    rw [linked] at timed
    obtain ⟨last,flow,lastKey,bound,ready⟩ := local_scan active localRead legal key timed ok
    rw [List.flatMap_cons,List.foldlM_append,flow]
    exact ih checked.2 (fun row h => admitted row (List.mem_cons_of_mem s h)) more lastKey bound ready

/-- Every worker key has a canonical location if the finalizers open. -/
theorem workerKey_canonical {a : Activity} {image : ProgramImage} {target chunks}
    (opens : opensInventory target (a.inventory image.loadedWordAddresses
      (fun k => (image.initialMemory.readWord k).toNat)) chunks = true)
    {k : Nat} (hk : k ∈ a.keys image.loadedWordAddresses) :
    (location k).busAddress = k ∧ (location k).CanonicalAddress := by
  rw [← a.final_keys _ (fun k => (image.initialMemory.readWord k).toNat)] at hk
  obtain ⟨e,present,rfl⟩ := List.mem_map.mp hk
  obtain ⟨addr,fit,_⟩ := (opensInventory_iff ..).mp opens |>.2.2 e present
  refine ⟨addr,?_⟩
  by_cases low : e.key < 32
  · simp [location,low,MemLoc.CanonicalAddress]
  · simp only [location,low,↓reduceIte] at addr ⊢
    change 32 ≤ (MemLoc.ram (.ofNat 61 (e.key / 8))).busAddress ∧
      (MemLoc.ram (.ofNat 61 (e.key / 8))).busAddress < 2^48
    rw [addr]
    omega

/-- At a successful boot allocation the actual submitted shards are checked
and every final word from the stock worker opens in the outgoing snapshot. -/
theorem compileGlobalMemory?_worker {ctx : Context} {events : List ExecutionEvent}
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
    (input : HostInputs) (boot : ctx.source = bootSource ctx.image input)
    {cuts : List Nat} {place : MemoryPlacement} {ss chunks batches}
    (made : compileGlobalMemory? ctx events cuts place = some (ss,chunks))
    (active : events ≠ [])
    (acts : stockBatches? ctx.image (ss.map SubmittedShard.piece) = some batches)
    : checkSubmitted ctx.image ctx.commitments ctx.target ctx.source ss = true ∧
      opensInventory ctx.target (stockInventory ctx.image batches.flatten) chunks = true := by
  obtain ⟨_,_,_,_,partition,found,built,_,_,checked,inv,lanes⟩ :=
    compileGlobalMemory?_complete ctx events cuts place run preset active
  cases Option.some.inj (built.symm.trans made)
  have opens := partition_opensInventory input boot run preset partition found _ lanes
  rw [submitted_inventory] at inv
  simp only [piecesInventory?,acts,Option.map_some,Option.some.injEq] at inv
  rw [← inv] at opens
  exact ⟨checked,opens⟩

/-- For a boot execution, CPU pulls, strict timestamps, and refreshes are
consequences of the native proof. The only extra check is the worker's initial
credit at first use and the absence of later zero-clock resets. -/
theorem checkRetirementHistory_of_initializers {ctx : Context} {events : List ExecutionEvent}
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
    (input : HostInputs) (boot : ctx.source = bootSource ctx.image input)
    {cuts : List Nat} {place : MemoryPlacement} {ss chunks batches inputs}
    (made : compileGlobalMemory? ctx events cuts place = some (ss,chunks))
    (active : events ≠ [])
    (acts : stockBatches? ctx.image (ss.map SubmittedShard.piece) = some batches)
    (read : (localMemorySchedule (ss.map SubmittedShard.piece)).mapM
      (fun p => localMemoryInput? ctx.image p.1 p.2) = some inputs)
    (init : checkInitializers ctx.image (collectActivity batches.flatten) inputs = true) :
    checkRetirementHistory ctx.image (collectActivity batches.flatten) inputs = true := by
  have admitted := compileGlobalMemory?_admitted run preset made
  obtain ⟨checked,opens⟩ := compileGlobalMemory?_worker run preset input boot made active acts
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨key,legal⟩ := workerKey_canonical opens hk
  have start : word ctx.source.realize (location k) = some (ctx.image.initialMemory.readWord k).toNat := by
    rw [boot,word,bootSource_word _ run.1.1.1.1.1.1 _ _ legal,key]
  apply submitted_scan checked admitted read legal key.symm (Nat.zero_le _)
  rw [start]
  exact List.all_eq_true.mp init k hk

open FormalModel in
/-- Recover the very boot context and allocation that produced the public fields.
Every subsequent initialization test runs on these native shards. -/
theorem compileElfCore?_memory_run {claim : ElfBootClaim} {hints : List Bytes}
    (run : claim.Executes hints) (budget : claim.limits.LE InstalledAssembly.fixedProviderPreset)
    {layout : SP1PublicValuesLayout} {cuts : List Nat} {place : MemoryPlacement} {nonce : Vector SP1Field 4}
    {w : ElfCoreWitness} (built : compileElfCore? claim layout hints cuts place nonce = some w) :
    ∃ (ctx : Context), ∃ events host, Elf.supervisor? claim.file = some ctx.image ∧
      ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events ∧
      ctx.limits.LE InstalledAssembly.fixedProviderPreset ∧ ctx.source = bootSource ctx.image host ∧
      compileGlobalMemory? ctx events cuts place = some (w.shards,w.chunks) ∧ events ≠ [] := by
  obtain ⟨image,elf,executes⟩ := run
  let boot := claim.withImage image
  have resolved : claim.resolve? = some boot := by simp [ElfBootClaim.resolve?,elf,boot]
  obtain ⟨events,target,ran,admitted,observed⟩ := (BootExecution.executes_iff_run boot hints).mp executes
  have active : events ≠ [] := by
    rintro rfl
    obtain ⟨_,stopped,replayed⟩ := (ExecutionSnapshot.runToHalt?_eq_some_iff ..).mp ran
    have same : boot.boot hints = target := Option.some.inj replayed
    subst target
    contradiction
  simp only [compileElfCore?,resolved,Option.bind_some] at built
  obtain ⟨cfg,_,built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · contradiction
  simp only [ran,observed,Bool.not_true,Bool.false_eq_true,ite_false,Option.bind_some] at built
  obtain ⟨⟨ss,chunks⟩,made,rest⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp rest
  let host := {boot.publicInputs with hints := boot.publicInputs.hints ++ hints}
  exact ⟨BootExecution.context boot hints target,events,host,elf,admitted,budget,rfl,made,active⟩

open FormalModel in
/-- The raw signed messages of the actual supervisor Core constructor cancel
on a boot tape respecting the first-use initialization convention. The only
remaining Global check conditions are the record count and a defined curve scan. -/
theorem compileElfCore?_global_sum_of_initializers {claim : ElfBootClaim} {hints : List Bytes}
    (run : claim.Executes hints) (budget : claim.limits.LE InstalledAssembly.fixedProviderPreset)
    {layout : SP1PublicValuesLayout} {cuts : List Nat} {place : MemoryPlacement} {nonce : Vector SP1Field 4}
    {w : ElfCoreWitness} (built : compileElfCore? claim layout hints cuts place nonce = some w)
    {key : SupervisorKey} (setup : elfMachineKey? claim.file layout = some key) :
    let pieces := w.shards.map SubmittedShard.piece
    ∃ image batches inputs fields, Elf.supervisor? claim.file = some image ∧
      stockBatches? image pieces = some batches ∧
      (localMemorySchedule pieces).mapM (fun item => localMemoryInput? image item.1 item.2) = some inputs ∧
      w.records.mapM (SP1PublicValues.decode? layout) = some fields ∧
      (checkInitializers image (collectActivity batches.flatten) inputs = true →
        (StockGlobalSum.check key fields = true ↔ fields.length < 2^24 ∧
          (StockGlobalSum.scan (StockGlobalSum.coords key.initial_global_cumulative_sum) fields).isSome)) := by
  obtain ⟨image,batches,inputs,fields,elf,acts,read,decoded,close⟩ :=
    compileElfCore?_global_sum_of_retirements run budget built setup
  refine ⟨_,_,_,_,elf,acts,read,decoded,?_⟩
  intro init
  apply close
  obtain ⟨ctx,_,host,loaded,admitted,limits,source,made,active⟩ := compileElfCore?_memory_run run budget built
  cases Option.some.inj (loaded.symm.trans elf)
  exact checkRetirementHistory_of_initializers admitted limits host source made active acts read init

end SP1Clean.Export.NativeShard.SpatialReads.Payload
