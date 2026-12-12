import SP1Clean.Export.ShardGlobalMemory

/-! # Supervisor MemoryLocal records and the clock carried between shards

The released tracer retains the minimum incoming and maximum outgoing timestamp per
address. HINT_READ writes update the carried RAM clock without adding local rows.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload

open Semantics Machine TraceGen FormalModel.Shard FormalModel.StockMemoryLedger
open InstalledAssembly (Context Fp)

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
def localMemoryInput? (image : ProgramImage) (piece : Context × List ExecutionEvent) (refresh : Bool) :
    Option LocalMemoryInput := do
  let (groups,_) ← SparseTape.retirements? image piece.1.source piece.2
  let posts ← if refresh then (registerRefresh? piece.1.target).map Activity.posts else some []
  return ⟨groups,posts⟩

/-- The actual chronological posts, including the zero-clock writes of padded hint words. -/
def LocalMemoryInput.posts (input : LocalMemoryInput) : List (Nat × Nat × Nat) :=
  input.groups.flatMap (fun g => (stockActivity g.instruction g.words).posts) ++ input.refresh

/-- Only CPU accesses and register refreshes produce local endpoint pairs. -/
def LocalMemoryInput.addresses (input : LocalMemoryInput) : List Nat :=
  input.groups.flatMap (fun g => (stockActivity g.instruction g.words).touched) ++ input.refresh.map Prod.fst

/-- Emit the local rows in address order and carry the outgoing clocks to the next record. -/
def LocalMemoryInput.compile (input : LocalMemoryInput) (before : MemoryClocks) :
    List (Event × Event) × MemoryClocks :=
  let m := input.groups.foldl LocalMemory.retire ⟨before,∅⟩
  let final := input.refresh.foldl (fun mem (k,v,t) => mem.touch k v v t) m
  (final.rows,final.clocks)

/-- The terminal CPU shard and records with no CPU work have no register refresh. -/
def localMemorySchedule (shards : List (Context × List ExecutionEvent)) :=
  let executionEnd := shards.length - (shards.reverse.takeWhile (·.2.isEmpty)).length
  shards.zipIdx.map fun (s,i) => (s, !s.2.isEmpty && i + 1 < executionEnd)

/-- Stateful traversal of the released MemoryLocal records. -/
def localMemoryRecord? (image : ProgramImage) (item : (Context × List ExecutionEvent) × Bool) :
    StateT MemoryClocks Option (List (Event × Event)) := fun before =>
  (localMemoryInput? image item.1 item.2).map (fun input => input.compile before)

/-- The released MemoryLocal endpoint pairs for the submitted shards, in address order. -/
def localMemoryRows? (image : ProgramImage) (shards : List (Context × List ExecutionEvent)) :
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
  have hints := fold_updates_clock (fun (cs : MemoryClocks) (w : Bool × HintReadWordChip.RowInput Fp) =>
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
def MemoryClocks.After (clocks : MemoryClocks) (inputs : List LocalMemoryInput) : Prop :=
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
def LocalMemoryHistory (inputs : List LocalMemoryInput) (rows : List (List (Event × Event))) : Prop :=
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

end SP1Clean.Export.NativeShard.SpatialReads.Payload
