module

public import SP1Clean.Export.ShardExecutionChain
public import SP1Clean.Semantics.Execution.LoadedWords
public import SP1Clean.FormalModel.Contracts.StockMemoryInventory

/-! # Released global finalizers at the native execution boundary

Global records can follow HALT. The opened loaded image, native instruction accesses
and immutable hint contents determine which initializers and finalizers must appear.
Each submitted final value also opens the outgoing Sail snapshot.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload

open Circuit Air.Flat Semantics Machine FormalModel.Shard FormalModel.StockMemoryLedger TraceGen
open InstalledAssembly (Context LocalStatement)

/-- Read the stock global inputs from a native retirement. The final padded write of an
empty or eight-byte-aligned hint changes RAM but contributes no occupied hint chunk. -/
@[expose] def stockActivity (instruction : MixedCompiledRow) (words : List (Bool × HintReadWordChip.RowInput SP1Field)) : Activity :=
  let cpu := MixedMemoryHistory.cpu instruction
  let writes := words.map fun w => (Address.toNat w.2.1.address, (Word.toBitVec64 w.2.1.ram.new_value).toNat)
  let length := match instruction with
    | .ordinary _ => 0
    | .syscall _ _ e => if e.rawCode = SyscallKind.hintRead.code then e.arg2.toNat else 0
  { touched := cpu.map (fun h => h.loc.busAddress)
    hints := writes.take ((length + 7) / 8)
    posts := cpu.map (fun h => (h.loc.busAddress,h.pushed.toNat,h.current)) ++ writes.map (fun (k,v) => (k,v,0)) }

/-- The occupied initializer chunks come directly from the bytes of the popped hint.
This includes the partial final word exactly when it contains a payload byte. -/
theorem stockActivity_hint_chunks (request : HintReadTransfers.Request) (frontier : AccessFrontier)
    (sail : SailState) (base : Nat) (call : CoreSyscallEvent)
    (read : call.rawCode = SyscallKind.hintRead.code) (size : call.arg2.toNat = request.bytes.length)
    (span : HintReadSpan.Domain request.address request.bytes.length) :
    (stockActivity (.syscall frontier base call) (request.rows frontier sail)).hints =
      (List.range ((request.bytes.length + 7) / 8)).map fun i =>
        (request.destination i, (HintQueue.wordValue request.bytes i).toNat) := by
  have raw := congrArg (List.map (fun (p : Nat × BitVec 64) => (p.1,p.2.toNat))) (request.writes frontier sail span)
  simp only [List.map_map, Function.comp_def, HintQueue.wordWrites] at raw
  simp only [stockActivity,read,size,ite_true,raw,← List.map_take,List.take_range]
  have bound : (request.bytes.length + 7) / 8 ≤ HintQueue.wordCount request.bytes := by unfold HintQueue.wordCount; omega
  rw [Nat.min_eq_left bound]
  rfl

/-- Preserve retirement order in each of the global worker's three input streams. -/
@[expose] def collectActivity (batches : List Activity) : Activity :=
  ⟨batches.flatMap Activity.touched, batches.flatMap Activity.hints, batches.flatMap Activity.posts⟩

/-- Construct one global inventory after concatenating the original event-local inputs.
The address map persists across all native and released record cuts. -/
@[expose] def stockInventory (image : ProgramImage) (batches : List Activity) : Inventory :=
  (collectActivity batches).inventory image.loadedWordAddresses (fun k => (image.initialMemory.readWord k).toNat)

/-- Compute the complete two global streams from the native compiler's sparse traversal. -/
@[expose] def nativeInventory? (image : ProgramImage) (source : ExecutionSnapshot) (events : List ExecutionEvent) : Option Inventory :=
  (SparseTape.retirements? image source events).map fun (groups, _) =>
    stockInventory image (groups.map fun g => stockActivity g.instruction g.words)

/-- The executable pass and the routed semantic history preserve the same retirement
order, CPU accesses and padded hint words. -/
theorem stockActivities_of_retirements {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    {groups out} (found : SparseTape.retirements? image source events = some (groups,out)) :
    groups.map (fun g => stockActivity g.instruction g.words) = (List.finRange rows.length).map fun i =>
      stockActivity rows[i] ((HintReadTransfers.rowsAt? image source events i.val).getD []) := by
  obtain ⟨_,same,len⟩ := admissibleExecution_routeMixedRows run
  cases Option.some.inj (routed.symm.trans same)
  obtain ⟨_,_,computed,_,count,entries⟩ := SparseTape.retirements?_of_admissible run routed
  cases Option.some.inj (found.symm.trans computed)
  apply List.ext_getElem (by simp [count,len])
  intro i left right
  have inside : i < groups.length := by simpa using left
  have inRows : i < rows.length := by omega
  obtain ⟨g, hit, atRow⟩ := entries i _ (List.getElem?_eq_getElem (l := events) (inside.trans_eq count))
  have eq := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans hit)
  have inst := Option.some.inj (atRow.instruction.symm.trans (List.getElem?_eq_getElem inRows))
  simp only [List.getElem_map,List.getElem_finRange]
  change stockActivity groups[i].instruction groups[i].words = stockActivity rows[i] ((HintReadTransfers.rowsAt? image source events i).getD [])
  rw [eq,inst,atRow.words]
  rfl

/-- Every admitted native tape produces exactly the inventory of its routed instructions
and physical hint words at the same positions in the semantic history. -/
theorem nativeInventory?_of_admissible {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) :
    ∃ rows, routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows ∧
      nativeInventory? image source events = some (stockInventory image ((List.finRange rows.length).map fun i =>
        stockActivity rows[i] ((HintReadTransfers.rowsAt? image source events i.val).getD []))) := by
  obtain ⟨rows,routed,_⟩ := admissibleExecution_routeMixedRows run
  obtain ⟨_,_,found,_⟩ := SparseTape.retirements?_of_admissible run routed
  exact ⟨rows,routed,by simp [nativeInventory?, found, stockActivities_of_retirements run routed found]⟩

/-- Register alias or aligned RAM word selected by a global byte address. -/
@[expose] def location (key : Nat) : MemLoc :=
  if key < 32 then .reg (.ofNat 5 key) else .ram (.ofNat 61 (key / 8))

private def agrees (target : ExecutionSnapshot) (e : Event) : Bool :=
  let loc := location e.key
  loc.busAddress == e.key && decide (e.key < 2^48) &&
    ((target.sail.locationValues loc).map BitVec.toNat == some e.value)

/-- Match both submitted streams at their exact keys, values and clocks after undoing
the global shard cuts. Check every final word against the complete target snapshot. -/
def opensInventory (target : ExecutionSnapshot) (expected : Inventory) (chunks : List Rows) : Bool :=
  chunks.flatMap (· .init) == expected.initial && chunks.flatMap (· .finalize) == expected.final &&
    expected.final.all (agrees target)

/-- Acceptance is equivalent to exact initial and final inventories and to the outgoing
Sail word opening at every required location, including words with clock zero. -/
theorem opensInventory_iff (target : ExecutionSnapshot) (expected : Inventory) (chunks : List Rows) :
    opensInventory target expected chunks = true ↔
      chunks.flatMap (· .init) = expected.initial ∧ chunks.flatMap (· .finalize) = expected.final ∧
      ∀ e ∈ expected.final, (location e.key).busAddress = e.key ∧ e.key < 2^48 ∧
        (locContent target.realize.sail (location e.key)).map BitVec.toNat = some e.value := by
  simp only [opensInventory, Bool.and_eq_true, List.all_eq_true, agrees, beq_iff_eq,
    decide_eq_true_eq, SailSnapshot.locationValues_eq, and_assoc, ExecutionSnapshot.realize]

/-- At an execution shard boundary the released tracer reads all 32 registers at
the last timestamp before the next shard starts. RAM and hint queues are untouched. -/
@[expose] def registerRefresh? (boundary : ExecutionSnapshot) : Option Activity := do
  let regs := List.range 32
  let posts ← regs.mapM fun k => do
    let value ← boundary.sail.locationValues (.reg (BitVec.ofNat 5 k))
    return (k, value.toNat, boundary.clock - 1)
  return ⟨regs, [], posts⟩

/-- Released activity for one execution record, with the incoming register refresh after the first record. -/
@[expose] def stockBatch? (image : ProgramImage) (item : (Context × List ExecutionEvent) × Nat) : Option (List Activity) := do
  let ((ctx,tape),i) := item
  let (groups,_) ← SparseTape.retirements? image ctx.source tape
  let rows := groups.map fun g => stockActivity g.instruction g.words
  if i = 0 then return rows
  return (← registerRefresh? ctx.source) :: rows

/-- Recover the chronological inputs to the global worker, including the register
refresh before each successive nonempty execution shard. -/
@[expose] def stockBatches? (image : ProgramImage) (pieces : List (Context × List ExecutionEvent)) : Option (List (List Activity)) :=
  let active := pieces.filter fun p => !p.2.isEmpty
  active.zipIdx.mapM (stockBatch? image)

/-- The released inventory uses each piece's actual source. Empty records add no activity. -/
@[expose] def piecesInventory? (image : ProgramImage) (pieces : List (Context × List ExecutionEvent)) : Option Inventory :=
  (stockBatches? image pieces).map fun batches => stockInventory image batches.flatten

/-- An initialized register file supplies every value read by the stock refresh. -/
theorem registerRefresh?_isSome {source : ExecutionSnapshot}
    (initialized : source.sail.skeleton.isInitialized) : (registerRefresh? source).isSome := by
  unfold registerRefresh?
  dsimp only
  apply Option.isSome_iff_exists.mpr
  have ready (k : Nat) : (source.sail.locationValues (.reg (.ofNat 5 k))).isSome := by
    rw [SailSnapshot.locationValues_eq]
    exact Option.isSome_iff_exists.mpr ⟨_, (source.sail.memorySnapshot_realizes initialized).1 _⟩
  let fetch (k : Nat) : Option (Nat × Nat × Nat) := do
    let v ← source.sail.locationValues (.reg (.ofNat 5 k))
    return (k,v.toNat,source.clock - 1)
  have all := List.mapM_option_eq_attach_map fetch (List.range 32) (by
    intro k _
    obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp (ready k)
    simp [fetch,found])
  change ∃ a, ((List.range 32).mapM fetch).bind _ = some a
  rw [all]
  exact ⟨_,rfl⟩

/-- Every list of admitted native segments has an executable inventory, even when the
list contains leading, intervening or trailing identity segments. -/
theorem piecesInventory?_isSome (image : ProgramImage) (pieces : List (Context × List ExecutionEvent))
    (admitted : ∀ p ∈ pieces, AdmissibleExecution (.native SP1Prime) SP1Prime image p.1.source p.1.target p.2) :
    (piecesInventory? image pieces).isSome := by
  let active := pieces.filter (fun p => !p.2.isEmpty)
  have ready (item) (member : item ∈ active.zipIdx) : (stockBatch? image item).isSome := by
    obtain ⟨p,i⟩ := item
    have ha : p ∈ active := List.fst_mem_of_mem_zipIdx member
    have run := admitted p (List.mem_filter.mp ha).1
    obtain ⟨_,routed,_⟩ := admissibleExecution_routeMixedRows run
    obtain ⟨_,_,found,_⟩ := SparseTape.retirements?_of_admissible run routed
    obtain ⟨_,refresh⟩ := Option.isSome_iff_exists.mp (registerRefresh?_isSome run.1.1.2.1.init)
    by_cases first : i = 0 <;> simp [stockBatch?,found,first,refresh]
  have all := List.mapM_option_eq_attach_map (stockBatch? image) active.zipIdx ready
  change ((active.zipIdx.mapM (stockBatch? image)).map _).isSome
  rw [all]
  rfl

/-- Recover the released inventory from submitted statements and their event tapes. -/
@[expose] def shardedInventory? (image : ProgramImage) (shards : List LocalStatement)
    (tapes : List (List ExecutionEvent)) : Option Inventory := do
  guard (shards.length = tapes.length)
  piecesInventory? image ((shards.zip tapes).map fun (s,tape) => (s.context,tape))

/-- Open all physical rows and execution coordinates against the same decoded records. -/
@[expose] def opensGlobalRecords (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig SP1Field) (experimental : Bool)
    (ctx : Context) (shards : List LocalStatement) (tapes : List (List ExecutionEvent)) (chunks : List Rows)
    (records : List (SP1PublicValues SP1Field)) : Bool :=
  opensCoordinates shards records && FormalModel.StockExecutionChain.checkRecords (corePc ctx.image.entry) experimental records &&
    FormalModel.StockCommitmentChain.check ctx.commitments tapes records && FormalModel.StockMemoryLedger.check layout config chunks records &&
    (shardedInventory? ctx.image shards tapes).any fun entries => opensInventory ctx.target entries chunks

/-- Open the submitted global rows, rolling commitments and execution coordinates on one
decoding of the released records. Use the native history of the entire tape even for a
split with multiple non-execution records after HALT. Native witness acceptance is checked
by the local assembly. -/
@[expose] def checkGlobalOpenings (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig SP1Field) (experimental : Bool)
    (ctx : Context) (shards : List LocalStatement) (tapes : List (List ExecutionEvent)) (chunks : List Rows)
    (raw : List (Array SP1Field)) : Bool :=
  (raw.mapM (SP1PublicValues.decode? layout)).any (opensGlobalRecords layout config experimental ctx shards tapes chunks)

/-- A successful opening uses precisely the same records for all verifier loops. -/
theorem checkGlobalOpenings_iff (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig SP1Field) (experimental : Bool)
    (ctx : Context) (shards : List LocalStatement) (tapes : List (List ExecutionEvent)) (chunks : List Rows)
    (raw : List (Array SP1Field)) :
    checkGlobalOpenings layout config experimental ctx shards tapes chunks raw = true ↔
      checkCoreOpenings layout (corePc ctx.image.entry) experimental ctx.commitments shards tapes raw = true ∧
      ∃ records entries, raw.mapM (SP1PublicValues.decode? layout) = some records ∧
        FormalModel.StockMemoryLedger.check layout config chunks records = true ∧
        shardedInventory? ctx.image shards tapes = some entries ∧ opensInventory ctx.target entries chunks = true := by
  unfold checkGlobalOpenings opensGlobalRecords checkCoreOpenings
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
@[expose] def SubmittedShard.statement (s : SubmittedShard) : LocalStatement :=
  ⟨s.context, s.witness.publicInput, s.witness.heights⟩

/-- Validate arbitrary submitted witnesses against one image and one commitment statement,
join their complete states and authenticate the exact event tape of each. -/
@[expose] def checkSubmitted (image : ProgramImage) (banks : CommitmentStatement) (target : ExecutionSnapshot) :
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
    exact ⟨ok,ExecutionPath.nil_iff.mpr ((ExecutionSnapshot.equivalent_iff ..).mp ok).symm⟩
  | cons s rest ih =>
    simp only [checkSubmitted, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨imageEq,banksEq⟩,join⟩,localOk⟩,suffix⟩ := ok
    obtain ⟨fit,checked,balanced,path⟩ := (checkExecution_iff s.context s.witness s.tape).mp localOk
    obtain ⟨accepted,trace⟩ := ih suffix
    rw [imageEq, ← (ExecutionSnapshot.equivalent_iff ..).mp join] at path
    exact ⟨⟨imageEq,banksEq,join,⟨fit,s.witness,rfl,rfl,checked,balanced⟩,accepted⟩,
      path.append trace⟩

/-- Preserve the actual installed arrays produced for each local event tape. -/
@[expose] def compileSubmitted? (p : Context × List ExecutionEvent) : Option SubmittedShard :=
  (SparseTape.compileBoundary? p.1 p.2).map fun w => ⟨p.1, p.2, w⟩

/-- The compiler's witnesses pass the same checker used for arbitrary submitted witnesses.
Their public statements and exact tapes are the ones from the partition theorem. -/
theorem Compiles.submitted {image : ProgramImage} {banks : CommitmentStatement} {source target : ExecutionSnapshot}
    {pieces : List (Context × List ExecutionEvent)} {shards : List LocalStatement}
    (built : Compiles pieces shards) (accepted : AcceptedChain image banks source shards target) :
    ∃ ss, pieces.mapM compileSubmitted? = some ss ∧ ss.map SubmittedShard.statement = shards ∧
      ss.map SubmittedShard.tape = pieces.map Prod.snd ∧ checkSubmitted image banks target source ss = true := by
  unfold Compiles at built
  induction built generalizing source with
  | nil => exact ⟨[],rfl,rfl,rfl,accepted⟩
  | @cons p s ps tail first _ ih =>
    obtain ⟨w, compiled, rfl, checked⟩ := first
    obtain ⟨imageEq, banksEq, join, _, rest⟩ := accepted
    obtain ⟨ss, found, statements, tapes, ok⟩ := ih rest
    let sub : SubmittedShard := ⟨p.1, p.2, w⟩
    have made : compileSubmitted? p = some sub := by simp [compileSubmitted?, compiled, sub]
    refine ⟨sub :: ss, by simp [List.mapM_cons, made, found],
      congrArg (sub.statement :: ·) statements, congrArg (p.2 :: ·) tapes, ?_⟩
    simp only [checkSubmitted, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨imageEq, banksEq⟩, join⟩, checked⟩, ok⟩

/-- Joint verification of native arrays, ordered global events and the serialized Core
records, for the submitted image, banks and complete execution endpoints. -/
@[expose] def checkSubmittedCore (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig SP1Field) (experimental : Bool)
    (ctx : Context) (ss : List SubmittedShard) (chunks : List Rows) (raw : List (Array SP1Field)) : Bool :=
  checkSubmitted ctx.image ctx.commitments ctx.target ctx.source ss &&
    checkGlobalOpenings layout config experimental ctx (ss.map SubmittedShard.statement) (ss.map SubmittedShard.tape) chunks raw

/-- Joint verification yields both the original PolyFun execution and the complete initial and final
memory inventory opened by the submitted records. No compiler-origin premise on witnesses. -/
theorem checkSubmittedCore_sound {layout : SP1PublicValuesLayout} {config : SP1UntrustedConfig SP1Field} {experimental : Bool}
    {ctx : Context} {ss : List SubmittedShard} {chunks : List Rows} {raw : List (Array SP1Field)}
    (ok : checkSubmittedCore layout config experimental ctx ss chunks raw = true) :
    AcceptedChain ctx.image ctx.commitments ctx.source (ss.map SubmittedShard.statement) ctx.target ∧
      (sp1Machine SP1Prime ctx.image).Trace ctx.source.realize (ss.flatMap SubmittedShard.tape) ctx.target.realize ∧
      checkCoreOpenings layout (corePc ctx.image.entry) experimental ctx.commitments
        (ss.map SubmittedShard.statement) (ss.map SubmittedShard.tape) raw = true ∧
      ∃ records entries, raw.mapM (SP1PublicValues.decode? layout) = some records ∧
        FormalModel.StockMemoryLedger.check layout config chunks records = true ∧
        shardedInventory? ctx.image (ss.map SubmittedShard.statement) (ss.map SubmittedShard.tape) = some entries ∧
        opensInventory ctx.target entries chunks = true := by
  obtain ⟨submitted, opened⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨chain, trace⟩ := checkSubmitted_sound submitted
  exact ⟨chain,trace,by simpa only [List.flatMap_def] using (checkGlobalOpenings_iff ..).mp opened⟩

/-- Finite boot state computed from the image and external host inputs. -/
@[expose] def bootSource (image : ProgramImage) (input : HostInputs) : ExecutionSnapshot :=
  { sail := SailSnapshot.capture (Semantics.configuredState image.entry) image.initialMemory,
    host := input.initialHost, clock := 1 }

private theorem capture_boot_fields (s : SailState) (bytes : ByteMemory) (mem : _) (host : HostState) :
    ExecutionSnapshot.capture ⟨{s with mem := mem}, host, 1⟩ bytes =
      ⟨SailSnapshot.capture s bytes,host,1⟩ := rfl

theorem bootSource_eq (image : ProgramImage) (input : HostInputs) :
    bootSource image input = image.executionBootSnapshot input :=
  (capture_boot_fields (Semantics.configuredState image.entry) image.initialMemory
    (image.initialMemory.toSailMemory (2^48)) input.initialHost).symm

private theorem valid_of_joined_execution {image : ProgramImage} {banks : CommitmentStatement}
    {source target : ExecutionSnapshot} {shards : List LocalStatement}
    (accepted : AcceptedChain image banks source shards target) (different : source.realize ≠ target.realize) : image.Valid := by
  cases shards with
  | nil => exact False.elim (different ((ExecutionSnapshot.equivalent_iff ..).mp accepted))
  | cons s _ =>
    obtain ⟨sameImage,_,_,localOk,_⟩ := accepted
    obtain ⟨_,facts,_⟩ := Payload.soundness s.context localOk
    exact sameImage ▸ facts.executes.1.1.1

/-- Open the source against the boot image and host inputs, and the target against the declared exit. -/
@[expose] def checkBootCore (layout : SP1PublicValuesLayout) (config : SP1UntrustedConfig SP1Field) (experimental : Bool)
    (ctx : Context) (input : HostInputs) (exit : BitVec 32) (ss : List SubmittedShard)
    (chunks : List Rows) (raw : List (Array SP1Field)) : Bool :=
  ctx.source.equivalent (bootSource ctx.image input) && ctx.target.host.exitCode == some exit &&
    checkSubmittedCore layout config experimental ctx ss chunks raw

/-- The submitted tapes run from this exact boot image and input to HALT with the requested
exit operand. Their original Core records and physical memory openings pass the joint checker. -/
theorem checkBootCore_sound {layout : SP1PublicValuesLayout} {config : SP1UntrustedConfig SP1Field} {experimental : Bool}
    {ctx : Context} {input : HostInputs} {exit : BitVec 32} {ss : List SubmittedShard} {chunks : List Rows} {raw : List (Array SP1Field)}
    (ok : checkBootCore layout config experimental ctx input exit ss chunks raw = true) :
    let events := ss.flatMap SubmittedShard.tape
    (∃ valid : ctx.image.Valid, BootToHalt (policy SP1Prime ctx.image) ctx.image valid input events.length ctx.target.realize exit) ∧
      (sp1Machine SP1Prime ctx.image).Trace (ctx.image.executionBoot input) events ctx.target.realize ∧
      (∃ beforeHalt halt, events = beforeHalt ++ [.syscall halt] ∧ halt.rawCode = 0 ∧ halt.arg1.setWidth 32 = exit) ∧
      checkSubmittedCore layout config experimental ctx ss chunks raw = true := by
  simp only [checkBootCore, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨boot,stopped⟩,checked⟩ := ok
  have begins := (ExecutionSnapshot.equivalent_iff ..).mp boot
  rw [bootSource_eq, ctx.image.executionBootSnapshot_realize] at begins
  obtain ⟨chain,trace,_⟩ := checkSubmittedCore_sound checked
  rw [begins] at trace
  obtain ⟨pre,_,halt,ending,_,_,code,operand⟩ := ExecutionPath.ends_in_halt trace (ctx.image.executionBoot_running input) stopped
  have valid := valid_of_joined_execution chain (by
    intro eq
    have host := congrArg (fun s : ExecutionState => s.host.exitCode) (eq.symm.trans begins)
    change ctx.target.host.exitCode = none at host
    rw [stopped] at host
    contradiction)
  exact ⟨⟨valid,BootToHalt.of_path valid trace stopped⟩,trace,⟨pre,halt,ending,code,operand⟩,checked⟩

/-- Compile a bounded boot-to-HALT execution at arbitrary cuts. Its native witnesses and
boot endpoints pass by construction, leaving exactly the checks on the supplied Core records. -/
theorem compile_partition_boot_core (ctx : Context) (events : List ExecutionEvent) (cuts : List Nat)
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (input : HostInputs) (exit : BitVec 32)
    (begins : ctx.source.realize = ctx.image.executionBoot input) (stopped : ctx.target.host.exitCode = some exit) :
    ∃ pieces ss, partition? ctx events cuts = some pieces ∧ pieces.mapM compileSubmitted? = some ss ∧
      ss.map SubmittedShard.tape = cuts.splitLengths events ++ [events.drop cuts.sum] ∧
      ∀ layout config experimental chunks raw,
        checkBootCore layout config experimental ctx input exit ss chunks raw =
          checkGlobalOpenings layout config experimental ctx (ss.map SubmittedShard.statement)
            (ss.map SubmittedShard.tape) chunks raw := by
  obtain ⟨pieces,shards,partitioned,_,tapes,_,built,chain,_⟩ := compile_partition ctx events cuts run preset
  obtain ⟨ss,submitted,_,split,verified⟩ := built.submitted chain
  have boot : ctx.source.equivalent (bootSource ctx.image input) = true :=
    (ExecutionSnapshot.equivalent_iff ..).mpr (begins.trans (by rw [bootSource_eq, ctx.image.executionBootSnapshot_realize]))
  refine ⟨pieces,ss,partitioned,submitted,split.trans tapes,?_⟩
  intro layout config experimental chunks raw
  simp only [checkBootCore,checkSubmittedCore,boot,stopped,verified,beq_self_eq_true,Bool.true_and]

end SP1Clean.Export.NativeShard.SpatialReads.Payload
