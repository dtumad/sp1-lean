module

public import SP1Clean.Export.ShardGlobalMemory
public import Mathlib.Data.List.TakeWhile
import SP1Clean.Proofs.Completeness.ShardCut

/-! # Native witnesses and supervisor global memory allocation

Compiled execution shards determine the register refreshes, initialization bitmap and
final word history. The supervisor splitter places that inventory at the last CPU cut or
in deferred records. Each extra record reuses an identity witness at the final snapshot.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload

open Semantics Machine FormalModel.Shard FormalModel.StockMemoryLedger TraceGen
open InstalledAssembly (Context)

/-- Place the globally sorted streams on the final execution shard or after it.
Requested empty records at either end retain their positions relative to execution. -/
@[expose] def memoryAtCuts? (inv : Inventory) (pieces : List (Context × List ExecutionEvent)) (placement : MemoryPlacement) :
    Option (List Rows) := do
  let trailing := (pieces.reverse.takeWhile (·.2.isEmpty)).length
  let activeEnd := pieces.length - trailing
  guard (0 < activeEnd)
  return inv.allocate placement (activeEnd-1) ++ List.replicate trailing (fun _ => [])

private theorem memoryAtCuts?_complete (inv : Inventory) (pieces : List (Context × List ExecutionEvent))
    (active : pieces.flatMap Prod.snd ≠ []) (place : MemoryPlacement) :
    ∃ chunks, memoryAtCuts? inv pieces place = some chunks ∧ pieces.length ≤ chunks.length ∧
      ∀ lane, chunks.flatMap (· lane) = inv.rows lane := by
  let trailing := (pieces.reverse.takeWhile (·.2.isEmpty)).length
  have short : trailing < pieces.length := by
    by_contra! le
    have all := (List.takeWhile_prefix (l := pieces.reverse) (·.2.isEmpty)).eq_of_length_le (by simpa using le)
    apply active
    exact List.flatMap_eq_nil_iff.mpr (by simpa using List.takeWhile_eq_self_iff.mp all)
  let chunks := inv.allocate place (pieces.length - trailing - 1) ++ List.replicate trailing (fun _ => [])
  have guardOk : (guard (0 < pieces.length - trailing) : Option Unit) = some () := by simp [short]
  refine ⟨chunks,?_,?_,?_⟩
  · change (guard (0 < pieces.length - trailing) : Option Unit).bind _ = some chunks
    rw [guardOk]
    rfl
  · cases place <;> simp [chunks,Inventory.allocate] <;> omega
  · intro lane
    dsimp only [chunks]
    rw [List.flatMap_append, Inventory.allocate_stream]
    suffices ∀ n, (List.replicate n (fun _ : Lane => ([] : List Event))).flatMap (· lane) = [] by simp [this]
    intro n
    induction n <;> simp_all [List.replicate_succ]

private def addDeferred? (ctx : Context) (ss : List SubmittedShard) : Nat → Option (List SubmittedShard)
  | 0 => some ss
  | n+1 => (compileSubmitted? ({ctx with source := ctx.target}, [])).map fun idle =>
      ss ++ List.replicate (n+1) idle

/-- Construct native witnesses and the physical supervisor memory tables from one tape.
A single native identity witness serves every extra deferred record at the final snapshot. -/
@[expose] def compileGlobalMemory? (ctx : Context) (events : List ExecutionEvent) (cuts : List Nat) (placement : MemoryPlacement) :
    Option (List SubmittedShard × List Rows) :=
  (partition? ctx events cuts).bind fun pieces =>
  (piecesInventory? ctx.image pieces).bind fun inv =>
  (memoryAtCuts? inv pieces placement).bind fun chunks =>
  (pieces.mapM compileSubmitted?).bind fun ss =>
  (addDeferred? ctx ss (chunks.length - ss.length)).map fun all => (all,chunks)

/-- Execution context and retirement tape carried by one submitted native shard. -/
abbrev SubmittedShard.piece (s : SubmittedShard) : Context × List ExecutionEvent := (s.context,s.tape)

private theorem compiled_piece {p : Context × List ExecutionEvent} {s : SubmittedShard}
    (built : compileSubmitted? p = some s) : s.piece = p := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp built
  rfl

private theorem compiled_pieces {pieces : List (Context × List ExecutionEvent)} {ss : List SubmittedShard}
    (built : pieces.mapM compileSubmitted? = some ss) : ss.map SubmittedShard.piece = pieces := by
  have pairs := (List.mapM_option_eq_some_iff ..).mp built
  clear built
  induction pairs with
  | nil => rfl
  | cons head _ ih => simp [compiled_piece head,ih]

/-- Opening submitted statements and tapes recovers the inventory of their original pieces. -/
theorem submitted_inventory (image : ProgramImage) (ss : List SubmittedShard) :
    shardedInventory? image (ss.map SubmittedShard.statement) (ss.map SubmittedShard.tape) =
      piecesInventory? image (ss.map SubmittedShard.piece) := by
  have zipped : (((ss.map SubmittedShard.statement).zip (ss.map SubmittedShard.tape)).map
      (fun (s,tape) => (s.context,tape))) = ss.map SubmittedShard.piece := by
    induction ss with
    | nil => rfl
    | cons s tail ih => simp only [List.map_cons,List.zip_cons_cons,ih]; rfl
  simp [shardedInventory?,zipped]

private theorem deferred_inventory {ctx : Context} {ss all : List SubmittedShard} {n : Nat}
    (formed : addDeferred? ctx ss n = some all) :
    shardedInventory? ctx.image (all.map SubmittedShard.statement) (all.map SubmittedShard.tape) =
      piecesInventory? ctx.image (ss.map SubmittedShard.piece) := by
  rw [submitted_inventory]
  cases n with
  | zero => cases Option.some.inj formed; rfl
  | succ n =>
    obtain ⟨idle,built,rfl⟩ := Option.map_eq_some_iff.mp formed
    have quiet : idle.tape = [] := congrArg Prod.snd (compiled_piece built)
    simp [piecesInventory?,stockBatches?,List.filter_append,quiet]

private theorem admitted_local {image : ProgramImage} {banks : CommitmentStatement} {source target : ExecutionSnapshot}
    {pieces : List (Context × List ExecutionEvent)} (chain : AdmittedChain image banks source pieces target)
    (budget : ∀ p ∈ pieces, p.1.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∀ p ∈ pieces, AdmissibleExecution (.native SP1Prime) SP1Prime image p.1.source p.1.target p.2 := by
  induction pieces generalizing source with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨same,_,_,head,rest⟩ := chain
    rw [List.forall_mem_cons]
    refine ⟨?_,ih rest (fun q h => budget q (List.mem_cons_of_mem _ h))⟩
    rw [← same]
    exact head.1.1.mono ((budget p (by simp)).trans InstalledAssembly.fixedProviderPreset_le_native)

private theorem checkSubmitted_append {image : ProgramImage} {banks : CommitmentStatement} {source middle target : ExecutionSnapshot}
    {xs ys : List SubmittedShard}
    (left : checkSubmitted image banks middle source xs = true) (right : checkSubmitted image banks target middle ys = true) :
    checkSubmitted image banks target source (xs ++ ys) = true := by
  induction xs generalizing source with
  | nil =>
    have same := (ExecutionSnapshot.equivalent_iff ..).mp left
    cases ys with
    | nil => exact (ExecutionSnapshot.equivalent_iff ..).mpr (same.trans ((ExecutionSnapshot.equivalent_iff ..).mp right))
    | cons y ys =>
      simp only [List.nil_append, checkSubmitted, Bool.and_eq_true] at right ⊢
      exact ⟨⟨⟨⟨right.1.1.1.1,right.1.1.1.2⟩,(ExecutionSnapshot.equivalent_iff ..).mpr
        (same.trans ((ExecutionSnapshot.equivalent_iff ..).mp right.1.1.2))⟩,right.1.2⟩,right.2⟩
  | cons s ss ih =>
    simp only [List.cons_append, checkSubmitted, Bool.and_eq_true] at left ⊢
    exact ⟨left.1,ih left.2⟩

private theorem addDeferred?_complete (ctx : Context) (events : List ExecutionEvent)
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (ss : List SubmittedShard)
    (accepted : checkSubmitted ctx.image ctx.commitments ctx.target ctx.source ss = true) (n : Nat) :
    ∃ all, addDeferred? ctx ss n = some all ∧ all.length = ss.length + n ∧
      all.flatMap SubmittedShard.tape = ss.flatMap SubmittedShard.tape ∧
      checkSubmitted ctx.image ctx.commitments ctx.target ctx.source all = true := by
  cases n with
  | zero => exact ⟨ss,rfl,rfl,rfl,accepted⟩
  | succ n =>
    let finalCtx := {ctx with source := ctx.target}
    obtain ⟨w,built,_,checked⟩ := complete finalCtx (SparseTape.identity_after run) preset
    let idle : SubmittedShard := ⟨finalCtx,[],w⟩
    have compiled : compileSubmitted? (finalCtx,[]) = some idle := by simp [compileSubmitted?,built,idle]
    have identical := (ExecutionSnapshot.equivalent_iff ctx.target ctx.target).mpr rfl
    have tail (k : Nat) : checkSubmitted ctx.image ctx.commitments ctx.target ctx.target (List.replicate k idle) = true ∧
        (List.replicate k idle).flatMap SubmittedShard.tape = [] := by
      induction k with
      | zero => exact ⟨identical,rfl⟩
      | succ k ih =>
        simp only [List.replicate_succ,List.flatMap_cons,checkSubmitted,Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨beq_self_eq_true _,beq_self_eq_true _⟩,identical⟩,checked⟩,ih.1⟩,ih.2⟩
    obtain ⟨ok,tape⟩ := tail (n+1)
    have generated : addDeferred? ctx ss (n+1) = some (ss ++ List.replicate (n+1) idle) := by
      change (compileSubmitted? (finalCtx,[])).map _ = _
      rw [compiled]
      rfl
    exact ⟨_,generated,by simp,
      by rw [List.flatMap_append,tape,List.append_nil],checkSubmitted_append accepted ok⟩

/-- Every nonempty bounded release execution compiles at arbitrary CPU cuts and either
memory placement. Its native witnesses pass, preserve the exact execution tape and
provide one complete four-lane memory opening per record. -/
theorem compileGlobalMemory?_complete (ctx : Context) (events : List ExecutionEvent) (cuts : List Nat) (place : MemoryPlacement)
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (active : events ≠ []) :
    ∃ pieces inv shards chunks, partition? ctx events cuts = some pieces ∧ piecesInventory? ctx.image pieces = some inv ∧
      compileGlobalMemory? ctx events cuts place = some (shards,chunks) ∧
      shards.length = chunks.length ∧ shards.flatMap SubmittedShard.tape = events ∧
      checkSubmitted ctx.image ctx.commitments ctx.target ctx.source shards = true ∧
      shardedInventory? ctx.image (shards.map SubmittedShard.statement) (shards.map SubmittedShard.tape) = some inv ∧
      ∀ lane, chunks.flatMap (· lane) = inv.rows lane := by
  obtain ⟨pieces,partition,tape,_,limits,chain⟩ := partition_admitted ctx events cuts run
  have budget (p) (hp : p ∈ pieces) := (limits p hp).symm ▸ preset
  obtain ⟨inv,found⟩ := Option.isSome_iff_exists.mp (piecesInventory?_isSome _ _ (admitted_local chain budget))
  obtain ⟨chunks,placed,length,lanes⟩ := memoryAtCuts?_complete inv pieces (tape ▸ active) place
  obtain ⟨_,built,accepted,_⟩ := chain.complete budget
  obtain ⟨ss,compiled,_,tapes,ok⟩ := built.submitted accepted
  have count : ss.length = pieces.length := by simpa using congrArg List.length tapes
  have labels : ss.flatMap SubmittedShard.tape = events := by simpa only [List.flatMap_def] using (congrArg List.flatten tapes).trans tape
  obtain ⟨all,extended,size,emitted,checked⟩ := addDeferred?_complete ctx events run preset ss ok (chunks.length - ss.length)
  exact ⟨pieces,inv,all,chunks,partition,found,by simp [compileGlobalMemory?,partition,found,placed,compiled,extended],
    by omega,emitted.trans labels,checked,(deferred_inventory extended).trans (by rw [compiled_pieces compiled,found]),lanes⟩

/-- Every submitted retirement schedule is generated from an admitted local execution,
including each identity witness added after the last active CPU shard. -/
theorem compileGlobalMemory?_admitted {ctx : Context} {events : List ExecutionEvent}
    {cuts : List Nat} {place : MemoryPlacement} {shards chunks}
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
    (made : compileGlobalMemory? ctx events cuts place = some (shards,chunks)) :
    ∀ s ∈ shards, AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image s.context.source s.context.target s.tape := by
  obtain ⟨pieces,partition,_,_,limits,chain⟩ := partition_admitted ctx events cuts run
  have admitted := admitted_local chain (fun p hp => (limits p hp).symm ▸ preset)
  simp only [compileGlobalMemory?,partition,Option.bind_some] at made
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨ss,submitted,added⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨_,deferred,h⟩ := Option.map_eq_some_iff.mp added
  cases h
  have actual (s) (hs : s ∈ ss) := admitted s.piece (by rw [← compiled_pieces submitted]; exact List.mem_map_of_mem hs)
  generalize _ - ss.length = n at deferred
  cases n with
  | zero =>
    cases Option.some.inj deferred
    exact actual
  | succ n =>
    obtain ⟨idle,built,rfl⟩ := Option.map_eq_some_iff.mp deferred
    intro s member
    rcases List.mem_append.mp member with original | extra
    · exact actual s original
    · cases (List.mem_replicate.mp extra).2
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp built
      exact (SparseTape.identity_after run).1.1.mono (InstalledAssembly.nativeBounds preset)

end SP1Clean.Export.NativeShard.SpatialReads.Payload
