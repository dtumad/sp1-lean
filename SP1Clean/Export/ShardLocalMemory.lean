module

public import SP1Clean.Export.ShardGlobalMemory
import SP1ToMathlib.ListStateTraversal

/-! # Supervisor MemoryLocal records and the clock carried between shards

The released tracer retains the minimum incoming and maximum outgoing timestamp per
address. HINT_READ writes update the carried RAM clock without adding local rows.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload

open Semantics Machine TraceGen FormalModel.Shard FormalModel.StockMemoryLedger
open InstalledAssembly (Context SP1Field)

/-- Latest timestamp posted at each register or aligned RAM address. A missing
entry has initial timestamp zero when the tracer first reads it. -/
abbrev MemoryClocks := Std.TreeMap Nat Nat

private structure TimedWord where
  value : Nat
  clock : Nat

private structure LocalMemory where
  clocks : MemoryClocks
  endpoints : Std.TreeMap Nat (TimedWord × TimedWord) := ∅

/-- Keep the earliest pull and latest post. Equal timestamps retain the first
observed value, as in the released access map. -/
private def LocalMemory.touch (m : LocalMemory) (key before after clk : Nat) : LocalMemory :=
  let first : TimedWord := ⟨before,m.clocks[key]?.getD 0⟩
  let last : TimedWord := ⟨after,clk⟩
  let pair := match m.endpoints[key]? with
    | none => (first,last)
    | some (lo,hi) => (if first.clock < lo.clock then first else lo, if hi.clock < clk then last else hi)
  ⟨m.clocks.insert key clk,m.endpoints.insert key pair⟩

private def LocalMemory.rows (m : LocalMemory) : List (Event × Event) :=
  m.endpoints.toList.map fun (k,lo,hi) => (⟨k,lo.value,lo.clock⟩,⟨k,hi.value,hi.clock⟩)

private def LocalMemory.retire (localMem : LocalMemory) (g : SparseTape.Retirement) : LocalMemory :=
  let after := (MixedMemoryHistory.cpu g.instruction).foldl (fun m h =>
    m.touch h.loc.busAddress h.pulled.toNat h.pushed.toNat h.current) localMem
  { after with clocks := g.words.foldl (fun cs w => cs.insert (Address.toNat w.2.1.address) 0) after.clocks }

/-- The native retirements in one record and the refresh posts at its outgoing cut. -/
structure LocalMemoryInput where
  /-- Each retirement contains the actual CPU row and linked HINT_READ word rows. -/
  groups : List SparseTape.Retirement
  /-- The register values at the cut, with their released timestamps. -/
  refresh : List (Nat × Nat × Nat)

/-- Compute the input at this cut from its submitted native source, tape, and target. -/
@[expose] def localMemoryInput? (image : ProgramImage) (piece : Context × List ExecutionEvent) (refresh : Bool) :
    Option LocalMemoryInput := do
  let (groups,_) ← SparseTape.retirements? image piece.1.source piece.2
  let posts ← if refresh then (registerRefresh? piece.1.target).map Activity.posts else some []
  return ⟨groups,posts⟩

/-- The actual chronological posts, including the zero-clock writes of padded hint words. -/
@[expose] def LocalMemoryInput.posts (input : LocalMemoryInput) : List (Nat × Nat × Nat) :=
  input.groups.flatMap (fun g => (stockActivity g.instruction g.words).posts) ++ input.refresh

/-- Only CPU accesses and register refreshes produce local endpoint pairs. -/
@[expose] def LocalMemoryInput.addresses (input : LocalMemoryInput) : List Nat :=
  input.groups.flatMap (fun g => (stockActivity g.instruction g.words).touched) ++ input.refresh.map Prod.fst

/-- Emit the local rows in address order and carry the outgoing clocks to the next record. -/
@[expose] def LocalMemoryInput.compile (input : LocalMemoryInput) (before : MemoryClocks) :
    List (Event × Event) × MemoryClocks :=
  let m := input.groups.foldl LocalMemory.retire ⟨before,∅⟩
  let final := input.refresh.foldl (fun mem (k,v,t) => mem.touch k v v t) m
  (final.rows,final.clocks)

/-- The terminal CPU shard and records with no CPU work have no register refresh. -/
@[expose] def localMemorySchedule (shards : List (Context × List ExecutionEvent)) :=
  let executionEnd := shards.length - (shards.reverse.takeWhile (·.2.isEmpty)).length
  shards.zipIdx.map fun (s,i) => (s, !s.2.isEmpty && i + 1 < executionEnd)

/-- Stateful traversal of the released MemoryLocal records. -/
@[expose] def localMemoryRecord? (image : ProgramImage) (item : (Context × List ExecutionEvent) × Bool) :
    StateT MemoryClocks Option (List (Event × Event)) := fun before =>
  (localMemoryInput? image item.1 item.2).map (fun input => input.compile before)

/-- The released MemoryLocal endpoint pairs for the submitted shards, in address order. -/
@[expose] def localMemoryRows? (image : ProgramImage) (shards : List (Context × List ExecutionEvent)) :
    Option (List (List (Event × Event))) :=
  ((localMemorySchedule shards).mapM (localMemoryRecord? image)).run' ∅

private theorem fold_updates_clock {α σ : Type} (step : σ → α → σ) (get : σ → MemoryClocks) (entry : α → Nat × Nat)
    (updates : ∀ m x, get (step m x) = (get m).insert (entry x).1 (entry x).2)
    (xs : List α) (m : σ) (k : Nat) :
    (get (xs.foldl step m))[k]? = ((xs.map entry).reverse.lookup k).or (get m)[k]? := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,updates]
    simp only [List.map_cons,List.reverse_cons,List.lookup_append,Std.TreeMap.getElem?_insert]
    obtain ⟨j,t⟩ := entry x
    cases (xs.map entry).reverse.lookup k <;> by_cases eq : j = k <;> simp [List.lookup_cons,eq]
    grind

/-- Actual post and zero-clock hint writes determine every clock carried out of a
retirement. Repeated addresses select the last occurrence, including aligned padding. -/
private theorem LocalMemory.retire_clock (m : LocalMemory) (g : SparseTape.Retirement) (k : Nat) :
    (m.retire g).clocks[k]? =
      (((stockActivity g.instruction g.words).posts.map (fun (key,_,t) => (key,t))).reverse.lookup k).or m.clocks[k]? := by
  let cpu := MixedMemoryHistory.cpu g.instruction
  let step := fun (s : LocalMemory) (h : MemoryHistoryAccess) => s.touch h.loc.busAddress h.pulled.toNat h.pushed.toNat h.current
  let after := cpu.foldl step m
  have current := fold_updates_clock step LocalMemory.clocks (fun (h : MemoryHistoryAccess) => (h.loc.busAddress,h.current))
    (fun _ _ => rfl) cpu m k
  have hints := fold_updates_clock (fun (cs : MemoryClocks) (w : Bool × HintReadWordChip.RowInput SP1Field) =>
    cs.insert (Address.toNat w.2.1.address) 0) id (fun w => (Address.toNat w.2.1.address,0))
    (fun _ _ => rfl) g.words after.clocks k
  rw [show (m.retire g).clocks[k]? = _ from hints]
  simp only [id_eq,stockActivity,List.map_append,List.map_map,Function.comp_def,List.reverse_append,List.lookup_append]
  rw [show after.clocks[k]? = _ from current]
  cases (g.words.map (fun w => (Address.toNat w.2.1.address,0))).reverse.lookup k <;> rfl

private def postedClock (posts : List (Nat × Nat × Nat)) (k : Nat) (start : Option Nat) :=
  ((posts.map (fun (addr,_,t) => (addr,t))).reverse.lookup k).or start

private theorem postedClock_append (xs ys : List (Nat × Nat × Nat)) (k : Nat) (start : Option Nat) :
    postedClock (xs ++ ys) k start = postedClock ys k (postedClock xs k start) := by
  simp only [postedClock,List.map_append,List.reverse_append,List.lookup_append]
  cases ((ys.map (fun (addr,_,t) => (addr,t))).reverse.lookup k) <;> rfl

private theorem LocalMemory.retirements_clock (groups : List SparseTape.Retirement) (m : LocalMemory) (k : Nat) :
    (groups.foldl LocalMemory.retire m).clocks[k]? =
      postedClock (groups.flatMap fun g => (stockActivity g.instruction g.words).posts) k m.clocks[k]? := by
  induction groups generalizing m with
  | nil => rfl
  | cons g gs ih => rw [List.foldl_cons,ih,List.flatMap_cons,postedClock_append,m.retire_clock]; rfl

private theorem LocalMemory.refresh_clock (posts : List (Nat × Nat × Nat)) (m : LocalMemory) (k : Nat) :
    (posts.foldl (fun mem (j,v,t) => mem.touch j v v t) m).clocks[k]? = postedClock posts k m.clocks[k]? := by
  exact fold_updates_clock (fun mem (j,v,t) => mem.touch j v v t) LocalMemory.clocks
    (fun (j,_,t) => (j,t)) (fun _ _ => rfl) posts m k

private theorem lookup_clock (xs : List (Nat × Nat × Nat)) (k : Nat) :
    (xs.map (fun (j,_,t) => (j,t))).lookup k = (xs.lookup k).map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨j,v,t⟩ := p
    cases h : k == j <;> simp [List.lookup_cons,h,ih]

/-- For each address, the carried clock is the timestamp of its last actual post,
or the incoming clock when this record made no post at that address. -/
theorem LocalMemoryInput.compile_clock (input : LocalMemoryInput) (before : MemoryClocks) (k : Nat) :
    (input.compile before).2[k]? = ((input.posts.reverse.lookup k).map Prod.snd).or before[k]? := by
  unfold compile
  rw [LocalMemory.refresh_clock, LocalMemory.retirements_clock, ← postedClock_append]
  unfold postedClock
  rw [← List.map_reverse,lookup_clock]
  rfl

private theorem LocalMemory.rows_aligned (m : LocalMemory) :
    ∀ e ∈ m.rows, e.1.key = e.2.key := by
  intro e mem
  obtain ⟨⟨k,lo,hi⟩,_,rfl⟩ := List.mem_map.mp mem
  rfl

private theorem LocalMemory.row_keys (m : LocalMemory) :
    m.rows.map (fun e => e.1.key) = m.endpoints.keys := by
  simpa only [rows,List.map_map,Function.comp_def] using m.endpoints.map_fst_toList_eq_keys

private theorem fold_touched {α : Type} (touch : LocalMemory → α → LocalMemory) (key : α → Nat)
    (step : ∀ m x k, k ∈ (touch m x).endpoints ↔ k = key x ∨ k ∈ m.endpoints)
    (xs : List α) (m : LocalMemory) (k : Nat) :
    k ∈ (xs.foldl touch m).endpoints ↔ k ∈ xs.map key ∨ k ∈ m.endpoints := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,step,List.map_cons,List.mem_cons]; tauto

private theorem touch_key (m : LocalMemory) (j before after clock k : Nat) :
    k ∈ (m.touch j before after clock).endpoints ↔ k = j ∨ k ∈ m.endpoints := by
  simp only [LocalMemory.touch,Std.TreeMap.mem_insert,compare_eq_iff_eq]
  tauto

private theorem retire_keys (g : SparseTape.Retirement) (m : LocalMemory) (k : Nat) :
    k ∈ (m.retire g).endpoints ↔ k ∈ (stockActivity g.instruction g.words).touched ∨ k ∈ m.endpoints :=
  fold_touched _ _ (fun mem r key => touch_key mem r.loc.busAddress r.pulled.toNat r.pushed.toNat r.current key)
    (MixedMemoryHistory.cpu g.instruction) m k

private theorem groups_keys (gs : List SparseTape.Retirement) (m : LocalMemory) (k : Nat) :
    k ∈ (gs.foldl LocalMemory.retire m).endpoints ↔
      k ∈ gs.flatMap (fun g => (stockActivity g.instruction g.words).touched) ∨ k ∈ m.endpoints := by
  induction gs generalizing m with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons,ih,retire_keys,List.flatMap_cons,List.mem_append]; tauto

/-- Each accessed address gives exactly one row. The pull and post on that row have
the same address, including when several accesses alias or HINT_READ touches RAM. -/
theorem LocalMemoryInput.compile_keys (input : LocalMemoryInput) (before : MemoryClocks) :
    let rows := (input.compile before).1
    (∀ e ∈ rows, e.1.key = e.2.key) ∧ (rows.map (fun e => e.1.key)).Nodup ∧
      ∀ k, k ∈ rows.map (fun e => e.1.key) ↔ k ∈ input.addresses := by
  unfold compile
  dsimp only
  rw [LocalMemory.row_keys]
  refine ⟨LocalMemory.rows_aligned _,Std.TreeMap.nodup_keys,?_⟩
  intro k
  rw [Std.TreeMap.mem_keys]
  have refresh := fold_touched (fun mem (j,v,t) => mem.touch j v v t) Prod.fst
    (fun mem (j,v,t) key => touch_key mem j v v t key) input.refresh
    (input.groups.foldl LocalMemory.retire ⟨before,∅⟩) k
  simp only [refresh,groups_keys,addresses,List.mem_append,Std.TreeMap.not_mem_emptyc]
  tauto

/-- A carried clock map agrees at every key with the last post in the processed
record prefix. This distinguishes a missing entry from an actual zero-clock hint. -/
@[expose] def MemoryClocks.After (clocks : MemoryClocks) (inputs : List LocalMemoryInput) : Prop :=
  ∀ k, clocks[k]? = (((inputs.flatMap LocalMemoryInput.posts).reverse.lookup k).map Prod.snd)

private theorem MemoryClocks.After.append {before : MemoryClocks} {inputs}
    (prior : before.After inputs) (input : LocalMemoryInput) :
    (input.compile before).2.After (inputs ++ [input]) := by
  intro k
  rw [LocalMemoryInput.compile_clock,prior k]
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.reverse_append,List.lookup_append]
  cases input.posts.reverse.lookup k <;> rfl

/-- For each emitted local record the incoming clocks come from the actual preceding
posts, the outgoing clocks incorporate its own posts, and the keyed rows cover exactly
the CPU and register-refresh addresses with one pair per address. -/
@[expose] def LocalMemoryHistory (inputs : List LocalMemoryInput) (rows : List (List (Event × Event))) : Prop :=
  rows.length = inputs.length ∧
  ∀ (i : Nat) (input : LocalMemoryInput), inputs[i]? = some input →
    ∃ (before : MemoryClocks) (r : List (Event × Event)), rows[i]? = some r ∧ before.After (inputs.take i) ∧
      (input.compile before).1 = r ∧ (input.compile before).2.After (inputs.take (i+1)) ∧
      (∀ e ∈ r, e.1.key = e.2.key) ∧ (r.map (fun e => e.1.key)).Nodup ∧
      ∀ k, k ∈ r.map (fun e => e.1.key) ↔ k ∈ input.addresses

/-- Reading all scheduled inputs suffices to construct the complete traced history;
no field encodings, curve lifts or precomputed local rows are needed. -/
theorem localMemoryRows?_of_inputs {image : ProgramImage} {pieces} {inputs : List LocalMemoryInput}
    (made : (localMemorySchedule pieces).mapM (fun item => localMemoryInput? image item.1 item.2) = some inputs) :
    ∃ rows, localMemoryRows? image pieces = some rows ∧ LocalMemoryHistory inputs rows := by
  let schedule := localMemorySchedule pieces
  have paired := (List.mapM_option_eq_some_iff ..).mp made
  obtain ⟨len,atInput⟩ := List.forall₂_iff_get.mp paired
  change schedule.length = inputs.length at len
  let P := fun (i : Nat) (s : MemoryClocks) => s.After (inputs.take i)
  let Q := fun i (_ : (Context × List ExecutionEvent) × Bool) (r : List (Event × Event)) =>
    ∃ input before, inputs[i]? = some input ∧ P i before ∧ (input.compile before).1 = r ∧ P (i+1) (input.compile before).2
  have emit i item before (hit : schedule[i]? = some item) (prior : P i before) :
      ∃ r next, (localMemoryRecord? image item).run before = some (r,next) ∧ Q i item r ∧ P (i+1) next := by
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    have inside : i < inputs.length := len ▸ hi
    let input := inputs[i]
    have found : localMemoryInput? image (schedule[i]).1 (schedule[i]).2 = some input := atInput i hi inside
    have more : P (i+1) (input.compile before).2 := by
      change (input.compile before).2.After (inputs.take (i+1))
      rw [List.take_succ_eq_append_getElem inside]
      exact prior.append input
    exact ⟨_,_,by simp [localMemoryRecord?,StateT.run,found],⟨input,before,List.getElem?_eq_getElem inside,prior,rfl,more⟩,more⟩
  have initial : P 0 ∅ := by intro k; rfl
  obtain ⟨rs,out,built,_,length,each⟩ := List.mapM_stateT_option_of_invariant schedule (localMemoryRecord? image) P Q emit ∅ initial
  refine ⟨rs,?_,length.trans len,?_⟩
  · change Prod.fst <$> (schedule.mapM (localMemoryRecord? image)).run ∅ = some rs
    rw [built]; rfl
  · intro i input hit
    have hi : i < schedule.length := len ▸ (List.getElem?_eq_some_iff.mp hit).1
    obtain ⟨r,atRow,other,before,found,prior,eq,next⟩ := each i _ (List.getElem?_eq_getElem hi)
    cases Option.some.inj (found.symm.trans hit)
    exact ⟨before,r,atRow,prior,eq,next,eq ▸ input.compile_keys before⟩

theorem LocalMemoryHistory.aligned {inputs rows} (history : LocalMemoryHistory inputs rows)
    (r) (hr : r ∈ rows) : ∀ p ∈ r, p.1.key = p.2.key := by
  obtain ⟨i,atRow⟩ := List.getElem?_of_mem hr
  have hi : i < inputs.length := history.1 ▸ (List.getElem?_eq_some_iff.mp atRow).1
  obtain ⟨_,_,found,_,_,_,aligned,_⟩ := history.2 i _ (List.getElem?_eq_getElem hi)
  cases Option.some.inj (found.symm.trans atRow)
  exact aligned

/-- A physical retirement or register refresh reads a word before posting its
successor. HINT_READ only posts a word, at timestamp zero. -/
structure MemoryTouch where
  /-- The actual posted address, value and released timestamp. -/
  posted : Event
  /-- The CPU predecessor value, absent for an initialization. -/
  pulled : Option Nat

/-- One retirement contributes ordered CPU accesses, then any initialized words. -/
@[expose] def retirementTouches (g : SparseTape.Retirement) : List MemoryTouch :=
  (MixedMemoryHistory.cpu g.instruction).map (fun h =>
    ⟨⟨h.loc.busAddress,h.pushed.toNat,h.current⟩,some h.pulled.toNat⟩) ++
    g.words.map (fun w => ⟨⟨Address.toNat w.2.1.address,(Word.toBitVec64 w.2.1.ram.new_value).toNat,0⟩,none⟩)

/-- Original uncompressed operations in retirement order, before any minimum
or maximum timestamp is selected. Include all padding words and final refreshes. -/
@[expose] def LocalMemoryInput.touches (input : LocalMemoryInput) : List MemoryTouch :=
  input.groups.flatMap retirementTouches ++ input.refresh.map (fun (k,v,t) => ⟨⟨k,v,t⟩,some v⟩)

/-- A CPU operation must read the value held and strictly advance its clock.
An initializer has no MemoryLocal edge, so its full posted event must already
be the event credited to this address. Other addresses leave it alone. -/
@[expose] def MemoryTouch.step? (held : Event) (op : MemoryTouch) : Option Event :=
  if op.posted.key ≠ held.key then some held else
    match op.pulled with
    | none => if op.posted = held then some held else none
    | some v => if v = held.value ∧ held.clock < op.posted.clock then some op.posted else none

private def LocalMemory.step (m : LocalMemory) (op : MemoryTouch) : LocalMemory :=
  let e := op.posted
  match op.pulled with
  | none => { m with clocks := m.clocks.insert e.key e.clock }
  | some v => m.touch e.key v e.value e.clock

private theorem LocalMemory.retire_eq (m : LocalMemory) (g : SparseTape.Retirement) :
    m.retire g = (retirementTouches g).foldl LocalMemory.step m := by
  have words (xs : List (Bool × HintReadWordChip.RowInput SP1Field)) (m : LocalMemory) :
      { m with clocks := xs.foldl (fun cs w => cs.insert (Address.toNat w.2.1.address) 0) m.clocks } =
        xs.foldl (fun mem w => mem.step ⟨⟨Address.toNat w.2.1.address,
          (Word.toBitVec64 w.2.1.ram.new_value).toNat,0⟩,none⟩) m := by
    induction xs generalizing m with
    | nil => rfl
    | cons w xs ih => rw [List.foldl_cons,List.foldl_cons,← ih]; rfl
  simp only [retirementTouches, List.foldl_append, List.foldl_map, retire, words]
  rfl

private theorem LocalMemoryInput.compile_eq (input : LocalMemoryInput) (before : MemoryClocks) :
    input.compile before =
      let m := input.touches.foldl LocalMemory.step ⟨before,∅⟩
      (m.rows,m.clocks) := by
  have runs (gs : List SparseTape.Retirement) (m : LocalMemory) :
      gs.foldl LocalMemory.retire m = (gs.flatMap retirementTouches).foldl LocalMemory.step m := by
    induction gs generalizing m with
    | nil => rfl
    | cons g gs ih => rw [List.foldl_cons,ih,LocalMemory.retire_eq,List.flatMap_cons,List.foldl_append]
  simp only [compile,runs,touches,List.foldl_append,List.foldl_map]
  rfl

/-- The local tracer either has had no CPU access at this key or has kept
precisely its original pull and its current post. -/
private structure LocalMemory.Carries (m : LocalMemory) (start held : Event) : Prop where
  key : held.key = start.key
  clock : m.clocks[start.key]?.getD 0 = held.clock
  pair : m.endpoints[start.key]? = none ∧ held = start ∨
    m.endpoints[start.key]? = some (⟨start.value,start.clock⟩,⟨held.value,held.clock⟩) ∧ start.clock < held.clock

private theorem LocalMemory.Carries.step {m : LocalMemory} {start held next : Event} {op : MemoryTouch}
    (current : m.Carries start held) (valid : MemoryTouch.step? held op = some next) :
    (m.step op).Carries start next := by
  obtain ⟨⟨k,v,t⟩,read⟩ := op
  obtain ⟨key,clock,pair⟩ := current
  by_cases same : k = start.key
  · subst k
    cases read with
    | none =>
      simp only [MemoryTouch.step?,key,ne_eq,not_true_eq_false,↓reduceIte] at valid
      split at valid
      · next h =>
        cases Option.some.inj valid
        exact ⟨key,by simpa [LocalMemory.step] using congrArg Event.clock h,pair⟩
      · contradiction
    | some prior =>
      simp only [MemoryTouch.step?,key,ne_eq,not_true_eq_false,↓reduceIte] at valid
      split at valid
      · next h =>
        cases Option.some.inj valid
        refine ⟨rfl,by simp [LocalMemory.step,LocalMemory.touch],Or.inr ?_⟩
        rcases pair with ⟨empty,rfl⟩ | ⟨found,ordered⟩
        · simp [LocalMemory.step,LocalMemory.touch,empty,clock,h.1,h.2]
        · simp [LocalMemory.step,LocalMemory.touch,found,clock,Nat.not_lt.mpr ordered.le,h.2,ordered.trans h.2]
      · contradiction
  · simp only [MemoryTouch.step?,key,ne_eq,same,not_false_eq_true,↓reduceIte] at valid
    cases Option.some.inj valid
    cases read <;> refine ⟨key,?_,?_⟩ <;>
      simp only [LocalMemory.step,LocalMemory.touch,Std.TreeMap.getElem?_insert,compare_eq_iff_eq,same,↓reduceIte] <;>
      assumption

private theorem LocalMemory.Carries.run {m : LocalMemory} {start held last : Event} {steps : List MemoryTouch}
    (current : m.Carries start held) (valid : steps.foldlM MemoryTouch.step? held = some last) :
    (steps.foldl LocalMemory.step m).Carries start last := by
  induction steps generalizing held m with
  | nil => cases valid; exact current
  | cons t ts ih =>
    rw [List.foldlM_cons] at valid
    obtain ⟨next,step,tail⟩ := Option.bind_eq_some_iff.mp valid
    exact ih (current.step step) tail

private theorem LocalMemory.Carries.handoff {m : LocalMemory} {start held : Event}
    (current : m.Carries start held) : LookupAccessList.IsHandoffChain start
      (m.rows.filter fun e => decide (e.1.key = start.key)) held := by
  rcases current.pair with ⟨empty,ident⟩ | ⟨found,_⟩
  · have noRows : m.rows.filter (fun e => decide (e.1.key = start.key)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      rintro e mem
      obtain ⟨⟨k,v⟩,inList,rfl⟩ := List.mem_map.mp mem
      intro hit
      change decide (k = start.key) = true at hit
      have same := of_decide_eq_true hit
      subst k
      cases (empty.symm.trans (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp inList))
    rw [noRows]
    exact ident.symm
  · have distinct : m.rows.Nodup :=
      List.Nodup.of_map (fun e => e.1.key) (by rw [m.row_keys]; exact Std.TreeMap.nodup_keys)
    have restore := congrArg (fun n => (start, Event.mk n held.value held.clock)) current.key.symm
    have one : m.rows.filter (fun e => decide (e.1.key = start.key)) = [(start,held)] := by
      apply List.perm_singleton.mp
      apply (List.perm_ext_iff_of_nodup (distinct.filter _) (List.nodup_singleton _)).mpr
      intro e
      rw [List.mem_filter,List.mem_singleton]
      constructor
      · rintro ⟨mem,hit⟩
        obtain ⟨⟨k,v⟩,inList,rfl⟩ := List.mem_map.mp mem
        change decide (k = start.key) = true at hit
        have eq := of_decide_eq_true hit
        subst k
        cases Option.some.inj ((Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp inList).symm.trans found)
        exact restore
      · rintro rfl
        exact ⟨List.mem_map.mpr ⟨_,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, restore⟩,by simp⟩
    rw [one]
    exact ⟨rfl,rfl⟩

/-- Compression into one physical pair per address retains both chronological
endpoints and the timestamp carried to the next shard. -/
theorem LocalMemoryInput.compile_handoff {input : LocalMemoryInput} {before : MemoryClocks}
    {start last : Event} (clock : before[start.key]?.getD 0 = start.clock)
    (flow : input.touches.foldlM MemoryTouch.step? start = some last) :
    last.key = start.key ∧ (input.compile before).2[last.key]?.getD 0 = last.clock ∧
      LookupAccessList.IsHandoffChain start
        ((input.compile before).1.filter fun e => decide (e.1.key = start.key)) last := by
  have initial : LocalMemory.Carries ⟨before,∅⟩ start start := ⟨rfl,clock,.inl ⟨rfl,rfl⟩⟩
  have done := initial.run flow
  rw [compile_eq]
  exact ⟨done.key,by rw [done.key]; exact done.clock,done.handoff⟩

/-- A successful retirement-level scan gives genuine handoffs across the
original local rows, including empty records and cuts through repeated CPU accesses. -/
theorem localMemoryRows?_handoff {image : ProgramImage} {pieces} {inputs : List LocalMemoryInput}
    {rows : List (List (Event × Event))} {start last : Event}
    (made : (localMemorySchedule pieces).mapM (fun item => localMemoryInput? image item.1 item.2) = some inputs)
    (built : localMemoryRows? image pieces = some rows)
    (zero : start.clock = 0)
    (flow : (inputs.flatMap LocalMemoryInput.touches).foldlM MemoryTouch.step? start = some last) :
    LookupAccessList.IsHandoffChain start (rows.flatten.filter fun e => decide (e.1.key = start.key)) last := by
  have visit (schedule : List ((Context × List ExecutionEvent) × Bool)) {before after : MemoryClocks}
      (clock : before[start.key]?.getD 0 = start.clock)
      (got : schedule.mapM (fun item => localMemoryInput? image item.1 item.2) = some inputs)
      (emit : (schedule.mapM (localMemoryRecord? image)).run before = some (rows,after))
      (valid : (inputs.flatMap LocalMemoryInput.touches).foldlM MemoryTouch.step? start = some last) :
      LookupAccessList.IsHandoffChain start (rows.flatten.filter fun e => decide (e.1.key = start.key)) last := by
    clear made built zero flow
    induction schedule generalizing inputs rows start before with
    | nil =>
      cases got
      cases emit
      exact Option.some.inj valid
    | cons item rest ih =>
      rw [List.mapM_cons] at got emit
      obtain ⟨input,read,tail⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨later,more,h⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj h
      rw [List.flatMap_cons,List.foldlM_append] at valid
      obtain ⟨mid,first,final⟩ := Option.bind_eq_some_iff.mp valid
      obtain ⟨key,next,pair⟩ := input.compile_handoff clock first
      change ((localMemoryRecord? image item).run before).bind (fun p =>
        ((rest.mapM (localMemoryRecord? image)).run p.2).bind fun q => some (p.1 :: q.1,q.2)) = _ at emit
      have one : (localMemoryRecord? image item).run before = some (input.compile before) := by
        simp [StateT.run,localMemoryRecord?,read]
      rw [one, Option.bind_some] at emit
      obtain ⟨⟨rs,out⟩,run,joined⟩ := Option.bind_eq_some_iff.mp emit
      cases Option.some.inj joined
      have following := ih next more run final
      rw [key] at following
      rw [List.flatten_cons,List.filter_append]
      exact pair.append following
  obtain ⟨⟨rs,out⟩,run,h⟩ := Option.map_eq_some_iff.mp built
  cases h
  exact visit _ (before := ∅) zero.symm made run flow

private def MemoryTouch.post (op : MemoryTouch) : Nat × Nat × Nat :=
  (op.posted.key,op.posted.value,op.posted.clock)

private theorem LocalMemoryInput.post_eq (input : LocalMemoryInput) :
    input.touches.map MemoryTouch.post = input.posts := by
  simp only [touches,posts,List.map_append,List.map_flatMap,retirementTouches,List.map_map,
    stockActivity,MemoryTouch.post,Function.comp_def]
  congr 1
  exact List.map_id input.refresh

private theorem MemoryTouch.last {steps : List MemoryTouch} {start last : Event}
    (flow : steps.foldlM MemoryTouch.step? start = some last) :
    last = let p := ((steps.map MemoryTouch.post).reverse.lookup start.key).getD (start.value,start.clock)
           (⟨start.key,p.1,p.2⟩ : Event) := by
  induction steps generalizing start with
  | nil => cases flow; rfl
  | cons t ts ih =>
    rw [List.foldlM_cons] at flow
    obtain ⟨mid,first,more⟩ := Option.bind_eq_some_iff.mp flow
    rw [ih more]
    simp only [List.map_cons,List.reverse_cons,List.lookup_append]
    by_cases same : t.posted.key = start.key
    · have eq : mid = t.posted := by
        simp only [MemoryTouch.step?,same,ne_eq,not_true_eq_false,↓reduceIte] at first
        split at first <;> split at first <;> grind
      rw [eq,same]
      simp [MemoryTouch.post,same]
    · have eq : mid = start := by simpa [MemoryTouch.step?,same,eq_comm] using first.symm
      rw [eq]
      simp [MemoryTouch.post,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm same)]

/-- The last value and clock come from the actual worker posts, even when
the most recent operation is a zero-clock initialization. -/
theorem LocalMemoryInput.last_post {inputs : List LocalMemoryInput} {start last : Event}
    (flow : (inputs.flatMap LocalMemoryInput.touches).foldlM MemoryTouch.step? start = some last) :
    last = let p := ((inputs.flatMap LocalMemoryInput.posts).reverse.lookup start.key).getD (start.value,start.clock)
           (⟨start.key,p.1,p.2⟩ : Event) := by
  simpa only [List.map_flatMap,LocalMemoryInput.post_eq] using MemoryTouch.last flow

end SP1Clean.Export.NativeShard.SpatialReads.Payload
