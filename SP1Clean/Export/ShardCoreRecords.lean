module

public import SP1Clean.Export.BootExecution
public import SP1Clean.Export.ElfMachineKey
public import SP1Clean.FormalModel.ElfBootClaim
public import SP1Clean.Export.ShardMemoryOrigins
public import SP1Clean.Export.ShardMemoryValues

/-! # Construct supervisor Core public records from a native ELF execution

The native assignment determines the execution coordinates, commitment publications,
memory cursors and Global interactions. The caller chooses the proof nonce and shard
placement. The configured Rust layout fixes the serialized width and padding.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload

open Semantics Machine FormalModel FormalModel.Shard FormalModel.StockMemoryLedger
open InstalledAssembly (SP1Field Context LocalStatement)

/-- An authenticated declaration or HALT can publish the final banks on its executing shard. -/
@[expose] def publicationEvent : ExecutionEvent → Bool
  | .ordinary => false
  | .syscall e => e.rawCode == SyscallKind.commit.code || e.rawCode == SyscallKind.commitDeferred.code ||
      e.rawCode == SyscallKind.halt.code

/-- Choose a verifier-admissible publication schedule: publish both immutable banks on
the first shard containing a declaration or HALT, then carry them through later records. -/
private def coordinateRecords (banks : CommitmentStatement) (seen : Bool) :
    List SubmittedShard → List (SP1PublicValues SP1Field)
  | [] => []
  | s :: rest =>
    let next := seen || s.tape.any publicationEvent
    let blank := SP1PublicValues.decode .base (Vector.replicate 187 (0 : SP1Field))
    let v := withExecutionBit (withCoordinates (fun _ => blank)) s.statement
    StockCommitmentChain.write (StockExecutionChain.finalizeTimestamps v) (StockCommitmentChain.state banks seen)
      (StockCommitmentChain.state banks next) :: coordinateRecords banks next rest

private theorem coordinateRecords_scan (banks : CommitmentStatement) (seen : Bool) (ss : List SubmittedShard) :
    StockCommitmentChain.scan (StockCommitmentChain.state banks seen) (coordinateRecords banks seen ss) =
      some (StockCommitmentChain.state banks (seen || ss.any fun s => s.tape.any publicationEvent)) := by
  induction ss generalizing seen with
  | nil => simp [coordinateRecords,StockCommitmentChain.scan]
  | cons s ss ih =>
    simp only [coordinateRecords,StockCommitmentChain.scan,StockCommitmentChain.previous,
      StockCommitmentChain.current,StockCommitmentChain.write,↓reduceIte,ih,List.any_cons,Bool.or_assoc]

/-- Fill every public field, including the global digest, from the submitted native shards
and their memory batches. A mismatched number of batches is rejected before pairing. -/
def coreRecordFields? (image : ProgramImage) (banks : CommitmentStatement) (config : SP1UntrustedConfig SP1Field)
    (nonce : Vector SP1Field 4) (ss : List SubmittedShard) (chunks : List Rows) : Option (List (SP1PublicValues SP1Field)) := do
  guard (ss.length = chunks.length)
  let records := StockMemoryLedger.attach config nonce (fun _ => 0) (chunks.zip (coordinateRecords banks false ss))
  publishShardInteractions? image (ss.map fun s => (s.context,s.tape)) chunks records

/-- A complete native assignment and its stock-facing memory and public record openings. -/
structure ElfCoreWitness where
  /-- Final finite state discovered by running the guest. -/
  target : ExecutionSnapshot
  /-- Native rows and retirement tape at each requested or deferred cut. -/
  shards : List SubmittedShard
  /-- Physical memory streams in the same order. -/
  chunks : List Rows
  /-- Canonically padded public field arrays. -/
  records : List (Array SP1Field)

/-- Run a supervisor ELF with the supplied private hints and construct the Core record arrays.
The claim fixes its public observations. The nonce and sharding policy are prover inputs. -/
@[expose] def compileElfCore? (claim : ElfBootClaim) (layout : SP1PublicValuesLayout) (hints : List Bytes)
    (cuts : List Nat) (placement : MemoryPlacement) (nonce : Vector SP1Field 4) : Option ElfCoreWitness :=
  claim.resolve?.bind fun boot =>
    (supervisorConfig? claim.file layout).bind fun config =>
      if !config.checkAir layout then none else
      (boot.run? hints).bind fun (events,target) =>
        if !boot.observes target.host events then none else
        (compileGlobalMemory? (BootExecution.context boot hints target) events cuts placement).bind fun (shards,chunks) =>
          (coreRecordFields? boot.image boot.commitments config nonce shards chunks).map fun fields =>
            ⟨target,shards,chunks,fields.map (·.encode.toArray)⟩

private theorem attached_config (cfg : SP1UntrustedConfig SP1Field) (nonce : Vector SP1Field 4)
    (start : Lane → Nat) (pairs : List (Rows × SP1PublicValues SP1Field)) :
    ∀ v ∈ StockMemoryLedger.attach cfg nonce start pairs, v.mprotect = cfg.mprotect ∧ v.proof_nonce = nonce := by
  induction pairs generalizing start with
  | nil => simp [StockMemoryLedger.attach]
  | cons head tail ih =>
    obtain ⟨r,v⟩ := head
    simp only [StockMemoryLedger.attach,List.forall_mem_cons]
    exact ⟨⟨rfl,rfl⟩,ih _⟩

private theorem published_config {cfg : SP1UntrustedConfig SP1Field} {nonce : Vector SP1Field 4}
    {ts rs : List (SP1PublicValues SP1Field)}
    (update : List.Forall₂ (fun v w =>
      w = { v with global_count := w.global_count, global_cumulative_sum := w.global_cumulative_sum }) ts rs)
    (templates : ∀ t ∈ ts, t.mprotect = cfg.mprotect ∧ t.proof_nonce = nonce) :
    ∀ r ∈ rs, r.mprotect = cfg.mprotect ∧ r.proof_nonce = nonce := by
  induction update with
  | nil => simp
  | cons head _ ih =>
    simp only [List.forall_mem_cons] at templates ⊢
    exact ⟨by rw [head]; exact templates.1, ih templates.2⟩

/-- The actual emitted records open the Global contributions of these exact native tapes.
Every record carries the chosen proof nonce and the configuration's optional fields. -/
theorem coreRecordFields?_sound {image : ProgramImage} {banks : CommitmentStatement}
    {cfg : SP1UntrustedConfig SP1Field} {nonce : Vector SP1Field 4} {ss : List SubmittedShard} {chunks : List Rows}
    {records : List (SP1PublicValues SP1Field)} (built : coreRecordFields? image banks cfg nonce ss chunks = some records) :
    opensShardInteractions image (ss.map fun s => (s.context,s.tape)) chunks records = true ∧
    ∀ r ∈ records, r.mprotect = cfg.mprotect ∧ r.proof_nonce = nonce := by
  by_cases count : ss.length = chunks.length
  · simp [coreRecordFields?,count] at built
    obtain ⟨opened,updated⟩ := publishShardInteractions?_sound built
    exact ⟨opened,published_config updated (attached_config cfg nonce _ _)⟩
  · simp [coreRecordFields?,count] at built

private theorem layout_of_config {layout : SP1PublicValuesLayout} {cfg : SP1UntrustedConfig SP1Field}
    {v : SP1PublicValues SP1Field} (air : cfg.checkAir layout = true) (common : v.mprotect = cfg.mprotect) :
    v.recordLayout = layout := by
  cases layout <;> cases h : cfg.mprotect <;> simp_all [SP1PublicValues.recordLayout,SP1UntrustedConfig.checkAir]

/-- The verifier decodes the generated field arrays in its own layout and recovers the Global
contributions, nonce and feature fields of the same ELF run that supplied the public observations. -/
theorem compileElfCore?_openings {claim : ElfBootClaim} {layout : SP1PublicValuesLayout} {hints : List Bytes}
    {cuts : List Nat} {placement : MemoryPlacement} {nonce : Vector SP1Field 4} {w : ElfCoreWitness}
    (built : compileElfCore? claim layout hints cuts placement nonce = some w) :
    ∃ boot cfg events fields, claim.resolve? = some boot ∧ supervisorConfig? claim.file layout = some cfg ∧
      boot.run? hints = some (events,w.target) ∧ boot.observes w.target.host events = true ∧
      w.records.mapM (SP1PublicValues.decode? layout) = some fields ∧
      opensShardInteractions boot.image (w.shards.map fun s => (s.context,s.tape)) w.chunks fields = true ∧
      ∀ r ∈ fields, r.mprotect = cfg.mprotect ∧ r.proof_nonce = nonce := by
  unfold compileElfCore? at built
  obtain ⟨boot,resolved,built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨cfg,config,built⟩ := Option.bind_eq_some_iff.mp built
  have air : cfg.checkAir layout = true := by
    by_contra failed
    simp [Bool.eq_false_iff.mpr failed] at built
  simp only [air,Bool.not_true,Bool.false_eq_true,ite_false] at built
  obtain ⟨⟨events,target⟩,ran,built⟩ := Option.bind_eq_some_iff.mp built
  have observed : boot.observes target.host events = true := by
    by_contra failed
    simp [Bool.eq_false_iff.mpr failed] at built
  simp only [observed,Bool.not_true,Bool.false_eq_true,ite_false] at built
  obtain ⟨⟨ss,chunks⟩,_,built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨fields,made,rfl⟩ := Option.map_eq_some_iff.mp built
  obtain ⟨opened,shared⟩ := coreRecordFields?_sound made
  refine ⟨boot,cfg,events,fields,resolved,config,ran,observed,
    SP1PublicValues.decode?_encode_list layout fields ?_,opened,shared⟩
  exact fun v hv => layout_of_config air (shared v hv).1

/-- An admitted ELF boot run constructs the native rows and memory streams at every requested
cut. After these allocations, the Core constructor can fail only at feature configuration or
publication of the Global contributions. -/
theorem compileElfCore?_of_execution {claim : ElfBootClaim} {hints : List Bytes} (run : claim.Executes hints)
    (budget : claim.limits.LE InstalledAssembly.fixedProviderPreset) (cuts : List Nat) (place : MemoryPlacement) :
    ∃ boot events target ss chunks inv, claim.resolve? = some boot ∧ boot.run? hints = some (events,target) ∧
      ss.flatMap SubmittedShard.tape = events ∧ ss.length = chunks.length ∧
      checkSubmitted boot.image boot.commitments target (boot.boot hints) ss = true ∧
      shardedInventory? boot.image (ss.map SubmittedShard.statement) (ss.map SubmittedShard.tape) = some inv ∧
      (∀ lane, chunks.flatMap (· lane) = inv.rows lane) ∧ opensInventory target inv chunks = true ∧
      ∀ layout nonce, compileElfCore? claim layout hints cuts place nonce =
        (supervisorConfig? claim.file layout).bind fun cfg =>
          if !cfg.checkAir layout then none else
          (coreRecordFields? boot.image boot.commitments cfg nonce ss chunks).map fun fields =>
            ⟨target,ss,chunks,fields.map (·.encode.toArray)⟩ := by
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
  obtain ⟨_,inv,ss,chunks,partition,found,allocated,size,labels,checked,inventory,lanes⟩ :=
    compileGlobalMemory?_complete (BootExecution.context boot hints target) events cuts place admitted budget active
  let input := {boot.publicInputs with hints := boot.publicInputs.hints ++ hints}
  have opened := partition_opensInventory input rfl admitted budget partition found chunks lanes
  refine ⟨boot,events,target,ss,chunks,inv,resolved,ran,labels,size,checked,inventory,lanes,opened,?_⟩
  intro layout nonce
  cases cfg : supervisorConfig? claim.file layout with
  | none => simp [compileElfCore?,resolved,cfg]
  | some config => cases air : config.checkAir layout <;> simp [compileElfCore?,resolved,cfg,air,ran,observed,allocated]

private def banksOf (v : SP1PublicValues SP1Field) :=
  (StockCommitmentChain.previous v, StockCommitmentChain.current v)

private theorem scan_eq_of_banks {xs ys : List (SP1PublicValues SP1Field)}
    (same : xs.map banksOf = ys.map banksOf) (start : StockCommitmentChain.State SP1Prime) :
    StockCommitmentChain.scan start xs = StockCommitmentChain.scan start ys := by
  induction xs generalizing ys start with
  | nil => cases ys <;> simp_all [StockCommitmentChain.scan]
  | cons v vs ih =>
    cases ys with
    | nil => simp at same
    | cons w ws =>
      simp only [List.map_cons,List.cons.injEq,banksOf,Prod.mk.injEq] at same
      simp only [StockCommitmentChain.scan,same.1.1,same.1.2,ih same.2]

private theorem coordinateRecords_length (banks : CommitmentStatement) (seen : Bool) (ss : List SubmittedShard) :
    (coordinateRecords banks seen ss).length = ss.length := by
  induction ss generalizing seen with
  | nil => rfl
  | cons s ss ih => simp [coordinateRecords,ih]

private theorem map_attached {A : Type} (cfg : SP1UntrustedConfig SP1Field) (nonce : Vector SP1Field 4)
    (f : SP1PublicValues SP1Field → A) (stable : ∀ start r v, f (StockMemoryLedger.write cfg nonce start r v) = f v)
    (start : Lane → Nat) (pairs : List (Rows × SP1PublicValues SP1Field)) :
    (StockMemoryLedger.attach cfg nonce start pairs).map f = (pairs.map Prod.snd).map f := by
  induction pairs generalizing start with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨r,v⟩ := head
    simp only [StockMemoryLedger.attach,List.map_cons,stable,ih]

private theorem map_published {A : Type} (f : SP1PublicValues SP1Field → A)
    (stable : ∀ v (w : SP1PublicValues SP1Field),
      f { v with global_count := w.global_count, global_cumulative_sum := w.global_cumulative_sum } = f v) {ts rs : List (SP1PublicValues SP1Field)}
    (update : List.Forall₂ (fun v w =>
      w = { v with global_count := w.global_count, global_cumulative_sum := w.global_cumulative_sum }) ts rs) :
    rs.map f = ts.map f := by
  induction update with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.map_cons,List.cons.injEq]
    exact ⟨(congrArg f head).trans (stable _ _),ih⟩

private theorem coreRecordFields?_map {A : Type} {image : ProgramImage} {banks : CommitmentStatement}
    {cfg : SP1UntrustedConfig SP1Field} {nonce : Vector SP1Field 4} {ss : List SubmittedShard} {chunks : List Rows}
    {records : List (SP1PublicValues SP1Field)} (built : coreRecordFields? image banks cfg nonce ss chunks = some records)
    (f : SP1PublicValues SP1Field → A) (mem : ∀ start r v, f (StockMemoryLedger.write cfg nonce start r v) = f v)
    (global : ∀ v (w : SP1PublicValues SP1Field),
      f { v with global_count := w.global_count, global_cumulative_sum := w.global_cumulative_sum } = f v) :
    records.map f = (coordinateRecords banks false ss).map f := by
  by_cases count : ss.length = chunks.length
  · simp [coreRecordFields?,count] at built
    have shared := map_published f global (publishShardInteractions?_sound built).2
    rwa [map_attached cfg nonce f mem,List.map_snd_zip (by simp [coordinateRecords_length,count])] at shared
  · simp [coreRecordFields?,count] at built

/-- Scanning the emitted public records recovers both complete banks after the first
declaration or HALT. Memory allocation and Global publication preserve all eight rolling fields. -/
theorem coreRecordFields?_commitments {image : ProgramImage} {banks : CommitmentStatement}
    {cfg : SP1UntrustedConfig SP1Field} {nonce : Vector SP1Field 4} {ss : List SubmittedShard} {chunks : List Rows}
    {records : List (SP1PublicValues SP1Field)} (built : coreRecordFields? image banks cfg nonce ss chunks = some records) :
    StockCommitmentChain.scan StockCommitmentChain.initial records =
      some (StockCommitmentChain.state banks (ss.any fun s => s.tape.any publicationEvent)) := by
  have shared := coreRecordFields?_map built banksOf (fun _ _ _ => rfl) (fun _ _ => rfl)
  rw [scan_eq_of_banks shared,show StockCommitmentChain.initial = StockCommitmentChain.state banks false from rfl,
    coordinateRecords_scan,Bool.false_or]

private theorem coordinateRecords_timestamps {image : ProgramImage} {banks : CommitmentStatement}
    {source target : ExecutionSnapshot} {ss : List SubmittedShard}
    (accepted : AcceptedChain image banks source (ss.map SubmittedShard.statement) target) (seen : Bool) :
    (coordinateRecords banks seen ss).all StockExecutionChain.timestampAir = true := by
  induction ss generalizing source seen with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨_,_,_,raw,tail⟩ := accepted
    obtain ⟨_,facts,_⟩ := Payload.soundness s.context raw
    simp only [coordinateRecords,List.all_cons,Bool.and_eq_true]
    exact ⟨timestampAir_of_execution facts _,ih tail _⟩

/-- Every record constructed from an accepted native chain satisfies the released
timestamp AIR, before and after writing the global memory rows and curve contribution. -/
theorem coreRecordFields?_timestamps {image : ProgramImage} {banks : CommitmentStatement}
    {cfg : SP1UntrustedConfig SP1Field} {nonce : Vector SP1Field 4} {ss : List SubmittedShard} {chunks : List Rows}
    {source target : ExecutionSnapshot} {records : List (SP1PublicValues SP1Field)}
    (accepted : AcceptedChain image banks source (ss.map SubmittedShard.statement) target)
    (built : coreRecordFields? image banks cfg nonce ss chunks = some records) :
    records.all StockExecutionChain.timestampAir = true := by
  have shared := coreRecordFields?_map built StockExecutionChain.timestampAir (fun _ _ _ => rfl) (fun _ _ => rfl)
  have same := congrArg (fun xs : List Bool => xs.all id) shared
  simp only [List.all_map,Function.id_comp] at same
  exact same.trans (coordinateRecords_timestamps accepted false)

/-- For a true bounded ELF claim, every returned native chain checks on the exact boot
tape. Decoding its wire records verifies the timestamp AIR, both rolling commitment banks
and the individual Global contributions on that same chain. All global finalizers open the
outgoing Sail state. -/
theorem compileElfCore?_native {claim : ElfBootClaim} {hints : List Bytes} (run : claim.Executes hints)
    (budget : claim.limits.LE InstalledAssembly.fixedProviderPreset) {layout : SP1PublicValuesLayout}
    {cuts : List Nat} {place : MemoryPlacement} {nonce : Vector SP1Field 4} {w : ElfCoreWitness}
    (built : compileElfCore? claim layout hints cuts place nonce = some w) :
    ∃ boot events fields, claim.resolve? = some boot ∧ boot.run? hints = some (events,w.target) ∧
      w.shards.flatMap SubmittedShard.tape = events ∧
      checkSubmitted boot.image boot.commitments w.target (boot.boot hints) w.shards = true ∧
      (shardedInventory? boot.image (w.shards.map SubmittedShard.statement) (w.shards.map SubmittedShard.tape)).any
        (fun inv => opensInventory w.target inv w.chunks) = true ∧
      w.records.mapM (SP1PublicValues.decode? layout) = some fields ∧ fields.all StockExecutionChain.timestampAir = true ∧
      StockCommitmentChain.scan StockCommitmentChain.initial fields =
        some (StockCommitmentChain.state boot.commitments (w.shards.any fun s => s.tape.any publicationEvent)) ∧
      opensShardInteractions boot.image (w.shards.map fun s => (s.context,s.tape)) w.chunks fields = true := by
  obtain ⟨boot,events,target,ss,chunks,_,resolved,ran,labels,_,checked,inventory,_,memory,emits⟩ :=
    compileElfCore?_of_execution run budget cuts place
  rw [emits layout nonce] at built
  obtain ⟨cfg,_,built⟩ := Option.bind_eq_some_iff.mp built
  have air : cfg.checkAir layout = true := by
    by_contra failed
    simp [Bool.eq_false_iff.mpr failed] at built
  simp only [air,Bool.not_true,Bool.false_eq_true,ite_false] at built
  obtain ⟨fields,made,rfl⟩ := Option.map_eq_some_iff.mp built
  obtain ⟨opened,shared⟩ := coreRecordFields?_sound made
  exact ⟨boot,events,fields,resolved,ran,labels,checked,by simpa only [inventory, Option.any_some] using memory,
    SP1PublicValues.decode?_encode_list layout fields (fun v hv => layout_of_config air (shared v hv).1),
    coreRecordFields?_timestamps (checkSubmitted_sound checked).1 made,coreRecordFields?_commitments made,opened⟩

open StockGlobalInteraction in
/-- The ELF-derived key and the constructor's actual wire records close at the Global
offset exactly when their lifted message totals balance and the released scan is defined
within its record bound. The loaded image fixes the setup side of the equality. -/
theorem compileElfCore?_global_sum {claim : ElfBootClaim} {layout : SP1PublicValuesLayout} {hints : List Bytes}
    {cuts : List Nat} {placement : StockMemoryLedger.MemoryPlacement} {nonce : Vector SP1Field 4} {w : ElfCoreWitness}
    (built : compileElfCore? claim layout hints cuts placement nonce = some w)
    {key : SupervisorKey} (setup : elfMachineKey? claim.file layout = some key) :
    ∃ image fields traffic, Elf.supervisor? claim.file = some image ∧ w.records.mapM (SP1PublicValues.decode? layout) = some fields ∧
      shardInteractions? image (w.shards.map fun s => (s.context,s.tape)) w.chunks = some traffic ∧
      (StockGlobalSum.check key fields = true ↔ fields.length < 2^24 ∧
        (StockGlobalSum.scan (StockGlobalSum.coords key.initial_global_cumulative_sum) fields).isSome ∧
        liftedSum? (traffic.flatMap Interactions.received) =
          liftedSum? (StockProgramSetup.messages image none ++ traffic.flatMap Interactions.sent)) := by
  obtain ⟨boot,_,_,fields,resolved,_,_,_,decoded,opened,_⟩ := compileElfCore?_openings built
  obtain ⟨image,start,elf,initial,_,coords,_,_⟩ := (elfMachineKey?_eq_some_iff ..).mp setup
  have imageEq : boot.image = image := by
    simp only [ElfBootClaim.resolve?, elf, Option.map_some, Option.some.injEq] at resolved
    exact congrArg BootClaim.image resolved.symm
  rw [imageEq] at opened
  obtain ⟨traffic,found,aligned⟩ := (opensShardInteractions_iff ..).mp opened
  exact ⟨image,fields,traffic,elf,decoded,found,
    StockProgramSetup.check_iff_message_sums key _ (coords ▸ initial) aligned⟩

open StockGlobalInteraction in
/-- For an admitted ELF run, the constructor's actual signed message lists pair exactly
when its shard-local endpoints balance with the changed address records. The worker's
retirements and the local endpoint pairs are both computed from the emitted native shards. -/
theorem compileElfCore?_memory_balance {claim : ElfBootClaim} {hints : List Bytes} (run : claim.Executes hints)
    (budget : claim.limits.LE InstalledAssembly.fixedProviderPreset) {layout : SP1PublicValuesLayout}
    {cuts : List Nat} {place : MemoryPlacement} {nonce : Vector SP1Field 4} {w : ElfCoreWitness}
    (built : compileElfCore? claim layout hints cuts place nonce = some w) :
    let pieces := w.shards.map SubmittedShard.piece
    ∃ image batches locals traffic, Elf.supervisor? claim.file = some image ∧ stockBatches? image pieces = some batches ∧
      localMemoryRows? image pieces = some locals ∧ shardInteractions? image pieces w.chunks = some traffic ∧
      ((traffic.flatMap Interactions.received).Perm (StockProgramSetup.messages image none ++ traffic.flatMap Interactions.sent) ↔
        memoryEndpointsBalance image (collectActivity batches.flatten) locals) := by
  obtain ⟨boot,events,target,ss,chunks,inv,resolved,_,_,_,_,inventory,lanes,_,emits⟩ :=
    compileElfCore?_of_execution run budget cuts place
  rw [emits] at built
  obtain ⟨cfg,_,built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · contradiction
  obtain ⟨fields,made,rfl⟩ := Option.map_eq_some_iff.mp built
  obtain ⟨image,elf,_⟩ := run
  have eq : boot.image = image := by
    simp only [ElfBootClaim.resolve?,elf,Option.map_some,Option.some.injEq] at resolved
    exact congrArg BootClaim.image resolved.symm
  subst image
  rw [submitted_inventory] at inventory
  obtain ⟨batches,activities,rfl⟩ := Option.map_eq_some_iff.mp inventory
  obtain ⟨traffic,found,_⟩ := (opensShardInteractions_iff ..).mp (coreRecordFields?_sound made).1
  obtain ⟨locals,rows,emitted⟩ := Option.bind_eq_some_iff.mp found
  change (guard (locals.length = chunks.length) : Option Unit).bind _ = _ at emitted
  obtain ⟨_,size,emitted⟩ := Option.bind_eq_some_iff.mp emitted
  have lengths : locals.length = chunks.length := by simpa using size
  cases Option.some.inj emitted
  exact ⟨_,_,_,_,elf,activities,rows,found,supervisor_message_balance_iff elf _ lengths lanes⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
