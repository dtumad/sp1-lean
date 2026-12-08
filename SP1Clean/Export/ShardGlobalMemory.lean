import SP1Clean.Export.ShardExecutionChain
import SP1Clean.FormalModel.Contracts.StockMemoryLedger

/-! # Released global finalizers at the native execution boundary

Global records can follow HALT. The retirement compiler supplies one final value and
last-access time per touched address across the original tape. Remaining zero-clock
finalizers open the outgoing Sail snapshot. Loader and HINT_READ initialization provenance
are separate obligations.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload

open Circuit Air.Flat Semantics Machine FormalModel.Shard FormalModel.StockMemoryLedger TraceGen
open InstalledAssembly (Context LocalStatement Fp)

/-- Reindex a native memory finalizer by its released byte address. -/
def ofEntry (e : MemRecordEntry) : Event := ⟨e.addr, e.value, e.clk⟩

/-- Released SP1 seeds HINT_READ words at clock zero. An ordinary access later on the
same word supplies its own timestamp. Keep transfers in retirement order so the last
writer determines both the value and the stock timestamp. -/
def stockTransfers (instruction : MixedCompiledRow) (words : List (Bool × HintReadWordChip.RowInput Fp)) :
    List MemoryHistoryAccess :=
  MixedMemoryHistory.cpu instruction ++ words.map fun w => {MixedMemoryHistory.hint w.2 with current := 0}

/-- Extract positive-clock last accesses. The stock prover also emits zero-clock image and
hint words, whose inclusion depends on the loader and hint initialization inventories. -/
def positiveFinals (stream : List MemoryHistoryAccess) : List Event :=
  ((memoryFinalEntries stream).filter (fun e => e.clk != 0)).map ofEntry

/-- Reuse the native retirement compiler to open released final clocks across arbitrary cuts. -/
def nativeFinals? (image : ProgramImage) (source : ExecutionSnapshot) (events : List ExecutionEvent) : Option (List Event) :=
  (SparseTape.retirements? image source events).map fun (groups, _) =>
    positiveFinals (groups.flatMap fun g => stockTransfers g.instruction g.words)

/-- Every admitted native tape produces the stock finalizer projection of the very same
routed instructions, refreshes and event-local HINT_READ transfers. -/
theorem nativeFinals?_of_admissible {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) :
    ∃ rows, routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows ∧
      nativeFinals? image source events = some (positiveFinals ((List.finRange rows.length).flatMap fun i =>
        stockTransfers rows[i] ((HintReadTransfers.rowsAt? image source events i.val).getD []))) := by
  obtain ⟨rows, routed, len⟩ := admissibleExecution_routeMixedRows run
  obtain ⟨groups, out, found, _, count, entries⟩ := SparseTape.retirements?_of_admissible run routed
  have batches : groups.map (fun g => stockTransfers g.instruction g.words) =
      (List.finRange rows.length).map (fun i => stockTransfers rows[i] ((HintReadTransfers.rowsAt? image source events i.val).getD [])) := by
    apply List.ext_getElem (by simp [count,len])
    intro i left right
    have inside : i < groups.length := by simpa using left
    have inRows : i < rows.length := by omega
    obtain ⟨g, hit, atRow⟩ := entries i _ (List.getElem?_eq_getElem (l := events) (inside.trans_eq count))
    have eq := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans hit)
    have inst := Option.some.inj (atRow.instruction.symm.trans (List.getElem?_eq_getElem inRows))
    simp only [List.getElem_map,List.getElem_finRange]
    change stockTransfers groups[i].instruction groups[i].words = stockTransfers rows[i] ((HintReadTransfers.rowsAt? image source events i).getD [])
    rw [eq,inst,atRow.words]
    rfl
  exact ⟨rows,routed,by simp only [nativeFinals?,found,Option.map_some,List.flatMap_def, batches]⟩

/-- Register alias or aligned RAM word selected by a global byte address. -/
def location (key : Nat) : MemLoc :=
  if key < 32 then .reg (.ofNat 5 key) else .ram (.ofNat 61 (key / 8))

private def agrees (target : ExecutionSnapshot) (e : Event) : Bool :=
  let loc := location e.key
  loc.busAddress == e.key && decide (e.key < 2^48) &&
    ((target.sail.locationValues loc).map BitVec.toNat == some e.value)

/-- Check the full multiset of positive-clock finalizers against the supplied native
history, and read every submitted final value from the finite target snapshot. -/
def opensFinals (target : ExecutionSnapshot) (expected : List Event) (chunks : List Rows) : Bool :=
  let final := chunks.flatMap (· .finalize)
  decide ((final.filter (fun e => e.clock != 0)).Perm expected) && final.all (agrees target)

/-- Every submitted finalizer identifies a real Sail location with its exact natural
word. Every touched address carries the last native value and micro-access clock with the
same multiplicity, independent of the global-table order. -/
theorem opensFinals_iff (target : ExecutionSnapshot) (expected : List Event) (chunks : List Rows) :
    opensFinals target expected chunks = true ↔
      ((chunks.flatMap (· .finalize)).filter (fun e => e.clock != 0)).Perm expected ∧
      ∀ e ∈ chunks.flatMap (· .finalize), (location e.key).busAddress = e.key ∧ e.key < 2^48 ∧
        (locContent target.realize.sail (location e.key)).map BitVec.toNat = some e.value := by
  simp only [opensFinals, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, agrees, beq_iff_eq,
    SailSnapshot.locationValues_eq, and_assoc, ExecutionSnapshot.realize]

/-- Open the submitted global rows, rolling commitments and execution coordinates on one
decoding of the released records. Use the native history of the entire tape even for a
split with multiple non-execution records after HALT. Native witness acceptance is checked
by the local assembly. -/
def checkGlobalOpenings (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig Fp) (experimental : Bool)
    (ctx : Context) (shards : List LocalStatement) (tapes : List (List ExecutionEvent)) (chunks : List Rows)
    (raw : List (Array Fp)) : Bool :=
  (raw.mapM (SP1PublicValues.decode? layout)).any fun records =>
    opensCoordinates shards records && FormalModel.StockExecutionChain.check (corePc ctx.image.entry) experimental records &&
      FormalModel.StockCommitmentChain.check ctx.commitments tapes records && FormalModel.StockMemoryLedger.check layout config chunks records &&
      (nativeFinals? ctx.image ctx.source tapes.flatten).any fun entries => opensFinals ctx.target entries chunks

/-- A successful opening uses precisely the same records for all verifier loops. -/
theorem checkGlobalOpenings_iff (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig Fp) (experimental : Bool)
    (ctx : Context) (shards : List LocalStatement) (tapes : List (List ExecutionEvent)) (chunks : List Rows)
    (raw : List (Array Fp)) :
    checkGlobalOpenings layout config experimental ctx shards tapes chunks raw = true ↔
      checkCoreOpenings layout (corePc ctx.image.entry) experimental ctx.commitments shards tapes raw = true ∧
      ∃ records entries, raw.mapM (SP1PublicValues.decode? layout) = some records ∧
        FormalModel.StockMemoryLedger.check layout config chunks records = true ∧
        nativeFinals? ctx.image ctx.source tapes.flatten = some entries ∧ opensFinals ctx.target entries chunks = true := by
  unfold checkGlobalOpenings checkCoreOpenings
  cases raw.mapM (SP1PublicValues.decode? layout) <;> simp [Option.any_eq_true, and_assoc]

attribute [local irreducible] assembly HintPeaks.assembly HostResources.assembly SpatialReads.assembly NativeShard.assembly

/-- A submitted shard includes its own physical arrays, public context and exact event tape. -/
structure SubmittedShard where
  /-- Complete native endpoints and the local resource limits. -/
  context : Context
  /-- Ordinary and host events verified against this witness. -/
  tape : List ExecutionEvent
  /-- The 130-table assignment at its submitted heights. -/
  witness : EnsembleWitness (assembly context)

/-- Read the local public statement directly from the submitted witness. -/
def SubmittedShard.statement (s : SubmittedShard) : LocalStatement :=
  ⟨s.context, s.witness.publicInput, s.witness.heights⟩

/-- Validate arbitrary submitted witnesses against one image and one commitment statement,
join their complete states and authenticate the exact event tape of each. -/
def checkSubmitted (image : ProgramImage) (banks : CommitmentStatement) (target : ExecutionSnapshot) :
    ExecutionSnapshot → List SubmittedShard → Bool
  | source, [] => source.equivalent target
  | source, s :: rest => s.context.image == image && s.context.commitments == banks &&
      source.equivalent s.context.source && checkExecution s.context s.witness s.tape &&
      checkSubmitted image banks target s.context.target rest

/-- Successful witness checks recover one native accepted chain and a PolyFun trace on
the very tapes used for declaration and memory finalization checks. -/
theorem checkSubmitted_sound {image : ProgramImage} {banks : CommitmentStatement} {source target : ExecutionSnapshot}
    {ss : List SubmittedShard} (ok : checkSubmitted image banks target source ss = true) :
    AcceptedChain image banks source (ss.map SubmittedShard.statement) target ∧
      (sp1Machine SP1Prime image).Trace source.realize (ss.flatMap SubmittedShard.tape) target.realize := by
  induction ss generalizing source with
  | nil =>
    exact ⟨ok,trace_iff_executionPath.mpr (ExecutionPath.nil_iff.mpr ((ExecutionSnapshot.equivalent_iff ..).mp ok).symm)⟩
  | cons s rest ih =>
    simp only [checkSubmitted, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨imageEq,banksEq⟩,join⟩,localOk⟩,suffix⟩ := ok
    obtain ⟨fit,checked,balanced,path⟩ := (checkExecution_iff s.context s.witness s.tape).mp localOk
    obtain ⟨accepted,trace⟩ := ih suffix
    rw [imageEq, ← (ExecutionSnapshot.equivalent_iff ..).mp join] at path
    exact ⟨⟨imageEq,banksEq,join,⟨fit,s.witness,rfl,rfl,checked,balanced⟩,accepted⟩,
      trace_iff_executionPath.mpr (path.append (trace_iff_executionPath.mp trace))⟩

/-- Preserve the actual installed arrays produced for each local event tape. -/
def compileSubmitted? (p : Context × List ExecutionEvent) : Option SubmittedShard :=
  (SparseTape.compileBoundary? p.1 p.2).map fun w => ⟨p.1, p.2, w⟩

/-- The compiler's witnesses pass the same checker used for arbitrary submitted witnesses.
Their public statements and exact tapes are the ones from the partition theorem. -/
theorem Compiles.submitted {image : ProgramImage} {banks : CommitmentStatement} {source target : ExecutionSnapshot}
    {pieces : List (Context × List ExecutionEvent)} {shards : List LocalStatement}
    (built : Compiles pieces shards) (accepted : AcceptedChain image banks source shards target) :
    ∃ ss, pieces.mapM compileSubmitted? = some ss ∧ ss.map SubmittedShard.statement = shards ∧
      ss.map SubmittedShard.tape = pieces.map Prod.snd ∧ checkSubmitted image banks target source ss = true := by
  obtain ⟨computed, cert⟩ := built
  clear computed
  induction cert generalizing source with
  | nil => exact ⟨[],rfl,rfl,rfl,accepted⟩
  | @cons p s ps tail first _ ih =>
    obtain ⟨ctxEq,w,compiled,header,heights,checked⟩ := first
    obtain ⟨imageEq,banksEq,join,_,rest⟩ := accepted
    obtain ⟨ss,found,statements,tapes,ok⟩ := ih rest
    let sub : SubmittedShard := ⟨p.1,p.2,w⟩
    have stmt : sub.statement = s := by
      cases s with | mk ctx h hs => simp_all [sub,SubmittedShard.statement]
    have made : compileSubmitted? p = some sub := by simp [compileSubmitted?,compiled,sub]
    refine ⟨sub :: ss,by simp [List.mapM_cons,made,found],by simp [stmt,statements],by simp [sub,tapes],?_⟩
    rw [ctxEq] at imageEq banksEq join ok
    simp [checkSubmitted,sub,imageEq,banksEq,join,checked,ok]

/-- Joint verification of native arrays, ordered global events and the serialized Core
records, for the submitted image, banks and complete execution endpoints. -/
def checkSubmittedCore (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig Fp) (experimental : Bool)
    (ctx : Context) (ss : List SubmittedShard) (chunks : List Rows) (raw : List (Array Fp)) : Bool :=
  checkSubmitted ctx.image ctx.commitments ctx.target ctx.source ss &&
    checkGlobalOpenings layout config experimental ctx (ss.map SubmittedShard.statement) (ss.map SubmittedShard.tape) chunks raw

/-- Joint verification yields both the original PolyFun execution and the exact positive-clock
memory inventory opened by the submitted records. No compiler-origin premise on witnesses. -/
theorem checkSubmittedCore_sound {layout : SP1PublicValuesLayout} {config : SP1UntrustedConfig Fp} {experimental : Bool}
    {ctx : Context} {ss : List SubmittedShard} {chunks : List Rows} {raw : List (Array Fp)}
    (ok : checkSubmittedCore layout config experimental ctx ss chunks raw = true) :
    AcceptedChain ctx.image ctx.commitments ctx.source (ss.map SubmittedShard.statement) ctx.target ∧
      (sp1Machine SP1Prime ctx.image).Trace ctx.source.realize (ss.flatMap SubmittedShard.tape) ctx.target.realize ∧
      checkCoreOpenings layout (corePc ctx.image.entry) experimental ctx.commitments
        (ss.map SubmittedShard.statement) (ss.map SubmittedShard.tape) raw = true ∧
      ∃ records entries, raw.mapM (SP1PublicValues.decode? layout) = some records ∧
        FormalModel.StockMemoryLedger.check layout config chunks records = true ∧
        nativeFinals? ctx.image ctx.source (ss.flatMap SubmittedShard.tape) = some entries ∧
        opensFinals ctx.target entries chunks = true := by
  obtain ⟨submitted, opened⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨chain, trace⟩ := checkSubmitted_sound submitted
  exact ⟨chain,trace,by simpa only [List.flatMap_def] using (checkGlobalOpenings_iff ..).mp opened⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
