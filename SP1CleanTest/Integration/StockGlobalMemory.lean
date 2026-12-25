module

meta import SP1Clean.Export.ElfBoot
meta import SP1Clean.Export.ShardCoreRecords
meta import SP1CleanTest.Integration.StockExecutionChain
public import SP1Clean.Export.ElfBoot
public import SP1Clean.Export.ShardCoreRecords
public import SP1CleanTest.Integration.StockExecutionChain

/-! # Released global memory records for a boot-to-HALT guest

The guest writes 90 to 0x123400 and loads it into x3 before declaring its digests.
The same Rust events arrive in one packed proof record or in five separate records.
-/

public section

namespace SP1CleanTest.Integration.StockGlobalMemory
open SP1Clean SP1Clean.Semantics SP1Clean.Machine SP1Clean.Export SP1Clean.FormalModel.StockMemoryLedger
open SP1Clean.Export.NativeShard.SpatialReads
open SP1CleanTest.Integration.StockCommitmentChain (banks label)
open SP1CleanTest.Integration.StockExecutionChain (guestImage)

open SP1Clean.FormalModel.StockGlobalSum in
/-- The starting point collides in the first or third incomplete addition. Two encoded
identities take all six steps and return the encoded identity. -/
@[expose] def checkExceptional (_ : Unit) : Bool :=
  (checkedAdd start offset).isNone && (checkedAdd offset start).isNone &&
    checkedAdd offset offset == some offset

private def image : ProgramImage :=
  guestImage [0x01200093, 0x00809093, 0x03408093, 0x00809093, 0x00008093,
    0x05a00113, 0x0020b023, 0x0000b183]

private def row : List Nat → Except String Event
  | [key, value, clock] => pure ⟨key,value,clock⟩
  | _ => throw "expected one global address, value and clock"

private def fixture (json : String) (layout : SP1PublicValuesLayout) (packed : Bool) :
    Except String (List ExecutionEvent × List Rows × List (Array SP1Field)) := do
  let doc ← Lean.Json.parse json
  let labels ← doc.getObjValAs? (List (Option (List Nat))) "labels"
  let records ← doc.getObjValAs? (List Lean.Json) (if packed then "packed" else "split")
  let parts ← records.mapM fun v => do
    let init ← (← v.getObjValAs? (List (List Nat)) "init").mapM row
    let fini ← (← v.getObjValAs? (List (List Nat)) "fini").mapM row
    let groups : Rows := fun lane => match lane with | .init => init | .finalize => fini | _ => []
    let wire ← v.getObjValAs? (Array Nat) (match layout with | .base => "base" | .mprotect => "mprotect")
    return (groups, wire.map (fun (n : Nat) => (n : SP1Field)))
  return (← labels.mapM label, parts.map Prod.fst, parts.map Prod.snd)

private def sameRows (left right : List Rows) : Bool :=
  [Lane.init, .finalize, .pageInit, .pageFinalize].all fun lane => left.map (· lane) == right.map (· lane)

private def config (layout : SP1PublicValuesLayout) : SP1UntrustedConfig SP1Field :=
  ⟨0, match layout with | .base => none | .mprotect => some ⟨0,.replicate 3 #v[0,0,0],.replicate 2 #v[0,0,0]⟩⟩

/-- Recompute every cursor and count after changing the submitted rows. This isolates the
inventory test from record formatting. The forged records must pass the released ledger. -/
private def rejectsWrongInventory (layout : SP1PublicValuesLayout) (ctx : InstalledAssembly.Context)
    (events : List ExecutionEvent) (rows : Rows) (wire : Array SP1Field) : Bool := Id.run do
  let some record := SP1PublicValues.decode? layout wire | return false
  let some inventory := Payload.nativeInventory? ctx.image ctx.source events | return false
  let dropKey := fun (key : Nat) (xs : List Event) => xs.filter fun e => e.key != key
  let forgeries : List Rows := [
    fun l => if l = .finalize then dropKey 0x78001010 (rows l) else rows l,
    fun l => if l = .init ∨ l = .finalize then dropKey 0x120008 (rows l) else rows l,
    fun l => if l = .init then (rows l).map (fun e => if e.key = 0x120008 then {e with value := 0} else e) else rows l,
    fun l => if l = .init ∨ l = .finalize then
      (⟨0x120010,0,0⟩ :: rows l).mergeSort (fun a b => a.key ≤ b.key) else rows l]
  return forgeries.all fun forged =>
    let repaired := write (config layout) record.proof_nonce (fun _ => 0) forged record
    check layout (config layout) [forged] [repaired] && !Payload.opensInventory ctx.target inventory [forged]

private def digest (doc : Lean.Json) (field : String) : Except String (SP1SepticDigest SP1Field) := do
  let fields ← doc.getObjValAs? (Array Nat) field
  unless fields.size == 14 do throw "expected fourteen digest coefficients"
  return ⟨Vector.ofFn (fun (i : Fin 7) => (fields[i.val]! : SP1Field)),
    Vector.ofFn (fun (i : Fin 7) => (fields[7 + i.val]! : SP1Field))⟩

open FormalModel.StockGlobalInteraction in
/-- Exact signed-message cancellation includes the loaded words and every repeated
local endpoint. Changing one sent message must break the balance at the same length. -/
private def checkMessageBalance (image : ProgramImage) (traffic : List Interactions) : Bool :=
  let received := traffic.flatMap Interactions.received
  let setup := FormalModel.StockProgramSetup.messages image none
  match traffic.flatMap Interactions.sent with
  | [] => false
  | first :: rest =>
    decide (received.Perm (setup ++ first :: rest)) &&
      !decide (received.Perm (setup ++ first.set 0 (first[0] + 1) :: rest))

private def checkCase (image : ProgramImage) (hints : List Bytes) (json : String) (packed : Bool)
    (address : Nat) (elf : Option ByteArray := none) : Bool := Id.run do
  let .ok (events, baseChunks, baseRaw) := fixture json .base packed | return false
  let .ok doc := Lean.Json.parse json | return false
  let .ok initial := digest doc "initialDigest" | return false
  let key := fun layout => (⟨Payload.corePc image.entry,initial,(),config layout⟩ : SP1MachineVerifyingKey SP1Field Unit)
  let input : HostInputs := { hints }
  let source := Payload.bootSource image input
  let some target := source.replayNative? (FormalModel.Shard.policy SP1Prime image) image.program events | return false
  let ctx : InstalledAssembly.Context := ⟨image,source,target,banks,InstalledAssembly.fixedProviderPreset⟩
  let placement := if packed then MemoryPlacement.packed else .deferred 2 (by decide)
  let some (shards, generated) := Payload.compileGlobalMemory? ctx events [] placement | return false
  let some traffic := Payload.shardInteractions? image (shards.map fun s => (s.context,s.tape)) generated | return false
  unless sameRows generated baseChunks && checkMessageBalance image traffic do return false
  unless Payload.checkProgramBootCore .base (key .base) none false ctx input 0 shards generated baseRaw do return false
  if Payload.checkBootCore .base (config .base) false ctx input 1 shards baseChunks baseRaw then return false
  if Payload.checkBootCore .base (config .base) false ctx {hints := [] :: hints} 0 shards baseChunks baseRaw then return false
  return [SP1PublicValuesLayout.base, .mprotect].all fun layout => Id.run do
    let .ok (_, chunks, raw) := fixture json layout packed | return false
    let some fields := Payload.coreRecordFields? image banks (config layout) #v[3,5,7,11] shards generated | return false
    unless fields.map (·.encode.toArray) == raw do return false
    let ok := fun cs words => Payload.checkGlobalOpenings layout (config layout) false ctx
      (shards.map (·.statement)) (shards.map (·.tape)) cs words
    let some last := raw.getLast? | return false
    let change := fun (i : Nat) => raw.dropLast ++ [last.set! i (last[i]! + 1)]
    let forge := fun (edit : Event → Event) => chunks.map fun rows lane =>
      if lane = .finalize then (rows lane).map (fun e => if e.key = address then edit e else e) else rows lane
    if let some file := elf then
      let vk := key layout
      let checkKey := fun claim words => Payload.checkKeyedBootCore layout claim false ctx input 0 shards chunks words
      unless Payload.checkElfBootCore file layout vk false input target banks 0 shards chunks raw do return false
      if layout == .base then
        let dataOffset := file.size - 9
        let changed := file.set! dataOffset (file[dataOffset]! + 1)
        if Payload.checkElfBootCore changed layout vk false input target banks 0 shards chunks raw then return false
        let edited := image.image.map fun (k,v) => (k,if k = 0x78001000 then v + 1 else v)
        if FormalModel.StockProgramSetup.opensSetup {image with image := edited} none vk then return false
        let removed := image.image.filter fun e => e.1.toNat / 8 * 8 != 0x78001010
        if FormalModel.StockProgramSetup.opensSetup {image with image := removed} none vk then return false
        if FormalModel.StockProgramSetup.opensSetup image (some ∅) vk then return false
      if checkKey {vk with pc_start := #v[1,0,0]} raw then return false
      if checkKey {vk with initial_global_cumulative_sum := {initial with x := .replicate 7 0}} raw then return false
      if checkKey vk (change 130) || checkKey vk (change 143) then return false
      let [one] := chunks | return false
      unless rejectsWrongInventory layout ctx events one last do return false
    return ok chunks raw && !ok chunks (change 126) && !ok chunks (change 98) &&
      !ok chunks (change 151) && !ok (forge fun e => {e with value := e.value + 1}) raw &&
      !ok (forge fun e => {e with clock := e.clock + 1}) raw &&
      (packed || !ok chunks (change (match layout with | .base => 152 | .mprotect => 168))) &&
      (layout == .base || !ok chunks (change 153))

/-- Verify all native arrays and both wire layouts against packed or deferred store/load records. -/
def checkGuest (packed : Bool) : Bool :=
  checkCase image [] (include_str "../../rust/sp1-comparison/tests/fixtures/global-memory-chain.json") packed 0x123400

/-- HINT_READ seeds two words. A later LD stamps only the second. Compare the two final
clocks and the exact values against both layouts of the released proof record. -/
def checkHint (_ : Unit) : Bool :=
  let program := guestImage [0x00120537, 0x00900593, 0x0f100293, 0x73, 0x00853183]
  checkCase program [[1,2,3,4,5,6,7,8,9]] (include_str "../../rust/sp1-comparison/tests/fixtures/global-hint-chain.json") true 0x120000

/-- Compare the loaded executable words, file bytes, zero-filled BSS and hinted memory
against the actual Rust loader and global records, including untouched zero-clock words. -/
def checkElf (_ : Unit) : Bool := (do
  let json := include_str "../../rust/sp1-comparison/tests/fixtures/global-elf-inventory.json"
  let doc ← Lean.Json.parse json
  let file : ByteArray := ⟨(← doc.getObjValAs? (Array Nat) "elf").map UInt8.ofNat⟩
  let some program := Elf.supervisor? file | return false
  let hints ← doc.getObjValAs? (List (List Nat)) "hints"
  let privateHints := hints.map fun xs => xs.map (BitVec.ofNat 8)
  let claim : FormalModel.ElfBootClaim := ⟨file,{},InstalledAssembly.fixedProviderPreset,0,[],banks⟩
  let some w := ElfBoot.compile? claim privateHints | return false
  unless ElfBoot.check claim w do return false
  if (ElfBoot.compile? {claim with output := [1]} privateHints).isSome then return false
  return checkCase program privateHints json true 0x120008 (some file)
  : Except String Bool).toOption.getD false

/-- Compare both ELF classes with the released loader, including partial chunks, shared
pages, untrusted code and a note after an unrelated padded note. -/
@[expose] def checkElfLoader (_ : Unit) : Bool := (do
  let cases ← (← Lean.Json.parse (include_str "../../rust/sp1-comparison/tests/fixtures/elf-loader.json")).getArr?
  for c in cases do
    let file : ByteArray := ⟨(← c.getObjValAs? (Array Nat) "elf").map UInt8.ofNat⟩
    let some p := Elf.load? file | return false
    let entry ← c.getObjValAs? Nat "entry"
    let base ← c.getObjValAs? Nat "base"
    let code ← c.getObjValAs? (List Nat) "rom"
    let words ← c.getObjValAs? (List (List Nat)) "words"
    let pages ← c.getObjValAs? (List (List Nat)) "pages"
    let heap ← c.getObjValAs? (Option (List Nat)) "heap"
    let rom := code.zipIdx.map fun (w,i) => (BitVec.ofNat 64 (base + 4 * i), BitVec.ofNat 32 w)
    unless p.image.rom == rom && p.image.entry.toNat == entry do return false
    unless p.image.loadedWordMap.map (fun (a,w) => [a,w.toNat]) == words do return false
    unless p.pages.toList.map (fun (a,m) => [a.toNat,m.toNat]) == pages do return false
    unless p.untrusted.map (fun (lo,hi) => [lo,hi]) == heap do return false
    unless (Elf.supervisor? file).isSome == heap.isNone && p.protection.isSome == heap.isSome do return false
    if (Elf.load? (file.set! 18 3)).isSome || (Elf.load? (file.extract 0 40)).isSome then return false
  return cases.size == 2
  : Except String Bool).toOption.getD false

private def checkMemoryHandoffs (image : ProgramImage) (activity : Activity)
    (shards : List (List (Event × Event))) : Bool :=
  let keys := activity.keys image.loadedWordAddresses
  let rows := shards.flatten
  rows.all (fun edge => keys.contains edge.1.key) && keys.all fun k =>
    let edges := rows.filter fun edge => edge.1.key == k
    edges.map Prod.fst ++ [Payload.memoryEnd image activity k] ==
      Payload.memoryOrigin image activity k :: edges.map Prod.snd

-- The public layouts encode the same physical execution. Reuse an already
-- compiled native witness, recomputing the feature checks and all record fields.
private def recordsFor? (claim : FormalModel.ElfBootClaim) (w : Payload.ElfCoreWitness)
    (layout : SP1PublicValuesLayout) (nonce : Vector SP1Field 4) : Option (List (Array SP1Field)) := do
  let boot ← claim.resolve?
  let cfg ← Payload.supervisorConfig? claim.file layout
  guard (cfg.checkAir layout)
  let fields ← Payload.coreRecordFields? boot.image boot.commitments cfg nonce w.shards w.chunks
  return fields.map (·.encode.toArray)

-- Guard the optimization against changes to the public compiler. Reusing
-- the shards preserves successes and failures for every destination layout.
example {claim : FormalModel.ElfBootClaim} {fromLayout hints cuts placement nonce w}
    (built : Payload.compileElfCore? claim fromLayout hints cuts placement nonce = some w)
    (layout : SP1PublicValuesLayout) (nextNonce : Vector SP1Field 4) :
    Payload.compileElfCore? claim layout hints cuts placement nextNonce =
      (recordsFor? claim w layout nextNonce).map fun records => {w with records} := by
  unfold Payload.compileElfCore? at built ⊢
  obtain ⟨boot, resolved, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨cfg, _, built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · contradiction
  obtain ⟨⟨events, target⟩, ran, built⟩ := Option.bind_eq_some_iff.mp built
  have observed : boot.observes target.host events = true := by
    by_contra denied
    simp [Bool.eq_false_iff.mpr denied] at built
  simp only [observed, Bool.not_true, Bool.false_eq_true, ite_false] at built
  obtain ⟨⟨shards, chunks⟩, allocated, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨fields, _, rfl⟩ := Option.map_eq_some_iff.mp built
  cases config : Payload.supervisorConfig? claim.file layout with
  | none => simp [recordsFor?, resolved, config]
  | some value =>
    cases air : value.checkAir layout <;>
      simp [recordsFor?, resolved, config, air, ran, observed, allocated]
    cases Payload.coreRecordFields? boot.image boot.commitments value nextNonce shards chunks <;> rfl

private def checkPublicRun (file : ByteArray) (image : ProgramImage) (initial : SP1SepticDigest SP1Field)
    (run : Lean.Json) : Except String Bool := do
  let hint := BitVec.ofNat 8 (← run.getObjValAs? Nat "hint")
  let output := (← run.getObjValAs? (List Nat) "output").map (BitVec.ofNat 8)
  let committed ← run.getObjValAs? (Array Nat) "committed"
  unless committed.size == 8 do return false
  let statement : CommitmentStatement := ⟨Vector.ofFn (fun i => BitVec.ofNat 32 committed[i.val]!),.replicate 8 0,true,true⟩
  let claim : FormalModel.ElfBootClaim := ⟨file,{},{InstalledAssembly.fixedProviderPreset with events := 256},0,output,statement⟩
  let hints := [[hint]]
  let input : HostInputs := {hints}
  for name in ["packed","split"] do
    let records ← run.getObjValAs? (List Lean.Json) name
    let counts ← records.mapM (fun r => r.getObjValAs? Nat "events")
    unless counts == (if name == "packed" then [159] else [16,143]) do return false
    let expected ← records.mapM (fun r => r.getObjValAs? (List (List Nat)) "local")
    let expectedChunks ← records.mapM fun r => do
      let init ← (← r.getObjValAs? (List (List Nat)) "init").mapM row
      let fini ← (← r.getObjValAs? (List (List Nat)) "fini").mapM row
      let groups : Rows := fun lane => match lane with | .init => init | .finalize => fini | _ => []
      return groups
    -- Run each layout directly on one branch. Both layouts are checked
    -- against Rust on both branches and at both sets of cuts.
    let first := if hint == 0 then SP1PublicValuesLayout.base else .mprotect
    let cuts := if name == "packed" then [] else [16]
    let nonce : Vector SP1Field 4 := #v[3,5,7,11]
    let some w := Payload.compileElfCore? claim first hints cuts .packed nonce | return false
    let ⟨target,shards,chunks,_⟩ := w
    unless shards.map (·.tape.length) == counts && sameRows chunks expectedChunks do return false
    let pieces := shards.map fun s => (s.context,s.tape)
    let some localRows := Payload.localMemoryRows? image pieces | return false
    let some batches := Payload.stockBatches? image pieces | return false
    let activity := Payload.collectActivity batches.flatten
    unless checkMemoryHandoffs image activity localRows do return false
    if name == "split" && checkMemoryHandoffs image activity localRows.reverse then return false
    let actual := localRows.map (List.map fun (a,b) => [a.key, a.value, a.clock, b.value, b.clock])
    let traffic := List.zipWith FormalModel.StockGlobalInteraction.ofMemory localRows chunks
    unless actual == expected && checkMessageBalance image traffic do return false
    for layout in [SP1PublicValuesLayout.base, .mprotect] do
      let some generated := if layout == first then some w.records else recordsFor? claim w layout nonce
        | return false
      let key : SP1MachineVerifyingKey SP1Field Unit := ⟨Payload.corePc image.entry,initial,(),config layout⟩
      let wires ← records.mapM fun r => do
        let fields ← r.getObjValAs? (Array Nat) (match layout with | .base => "base" | .mprotect => "mprotect")
        return fields.map (fun v : Nat => (v : SP1Field))
      let checks := fun bytes raw => Payload.checkElfPublicCore file layout key false input target statement 0 bytes
        .success shards chunks raw
      unless generated == wires && checks output generated do return false
      if checks (output ++ [0]) wires then return false
      let some last := wires.getLast? | return false
      -- The current committed digest follows the previous 32 bytes.
      if checks output (wires.dropLast ++ [last.set! 32 (last[32]! + 1)]) then return false
      if hint == 0 && layout == .base then
        if checks output (wires.dropLast ++ [last.set! 129 (last[129]! + 1)]) then return false
        if let some [a,b] := wires.mapM (SP1PublicValues.decode? layout) then
          -- Reordering curve contributions can still close the whole chain.
          let swapped := [{a with global_cumulative_sum := b.global_cumulative_sum},
                          {b with global_cumulative_sum := a.global_cumulative_sum}]
          unless FormalModel.StockGlobalSum.check key swapped do return false
          if Payload.opensShardInteractions image pieces chunks swapped then return false
          let empty := fun v : SP1PublicValues SP1Field => {v with global_count := 0, global_cumulative_sum := ⟨.replicate 7 0,.replicate 7 0⟩}
          let some [r,t] := Payload.publishShardInteractions? image pieces chunks [empty a,empty b] | return false
          unless r.toBaseVector == a.toBaseVector && t.toBaseVector == b.toBaseVector do return false
  return true

/-- A compiled Rust guest branches on private data, writes its public byte, and commits
its SHA-256 digest. Stock and native records agree across two nonempty execution shards. -/
def checkElfPublicOutput (_ : Unit) : Bool := (do
  let doc ← Lean.Json.parse (include_str "../../rust/sp1-comparison/tests/fixtures/public-output/core.json")
  let file : ByteArray := ⟨(← doc.getObjValAs? (Array Nat) "elf").map UInt8.ofNat⟩
  let some image := Elf.supervisor? file | return false
  let initial ← digest doc "initialDigest"
  let runs ← doc.getObjValAs? (List Lean.Json) "runs"
  return runs.length == 2 && (← runs.allM (checkPublicRun file image initial))
  : Except String Bool).toOption.getD false

/-- The same program has distinct keys with its page map enabled and disabled.
Both coordinates are compared with released setup, including all high address and word limbs. -/
def checkProgramSetup (_ : Unit) : Bool := (do
  let doc ← Lean.Json.parse (include_str "../../rust/sp1-comparison/tests/fixtures/program-setup.json")
  let address ← doc.getObjValAs? Nat "address"
  let word := BitVec.ofNat 64 (← doc.getObjValAs? Nat "word")
  let page := BitVec.ofNat 36 (← doc.getObjValAs? Nat "page")
  let mask := BitVec.ofNat 8 (← doc.getObjValAs? Nat "mask")
  let bytes := (List.range 8).map fun i => (BitVec.ofNat 64 (address + i), word.extractLsb' (8 * i) 8)
  let input : ProgramImage := {image with image := bytes}
  let pages : Std.TreeMap (BitVec 36) (BitVec 8) := (∅ : Std.TreeMap _ _).insert page mask
  let key := fun flag d => (⟨Payload.corePc input.entry,d,(),{ (config .mprotect) with enable_untrusted_programs := flag }⟩ : SP1MachineVerifyingKey SP1Field Unit)
  let wk := key 0 (← digest doc "wordOnly")
  let pk := key 1 (← digest doc "withPage")
  let opens := FormalModel.StockProgramSetup.opensSetup input
  return opens none wk && opens (some pages) pk && !opens (some (pages.insert page (mask+1))) pk &&
    !opens (some ∅) pk && !opens none pk
  : Except String Bool).toOption.getD false

/-- The production controller keeps the last overlapping hint, omits the initializer
for a loaded word, and gives a touched register its prescribed zero initializer. -/
example :
    let activity : Activity := ⟨[3,128], [(128,4),(64,11),(64,22),(3,17)], [(64,22,0),(128,4,0),(3,17,9)]⟩
    activity.inventory [128,136] (fun _ => 8) =
      ⟨[⟨3,0,0⟩,⟨64,22,0⟩],[⟨3,17,9⟩,⟨64,22,0⟩,⟨128,4,0⟩,⟨136,8,0⟩]⟩ := by native_decide

/-- The high bit outside a cursor's width disappears in the public limbs.
The row check must reject it while retaining the largest encodable key. -/
example :
    Lane.init.encode (2 ^ 48) = Lane.init.encode 0 ∧
    Lane.pageInit.encode (2 ^ 36) = Lane.pageInit.encode 0 ∧
    validBatch .base 0 .init 1 [⟨2 ^ 48 - 1,0,0⟩] = true ∧
    validBatch .base 0 .init 1 [⟨2 ^ 48,0,0⟩] = false ∧
    validBatch .mprotect 1 .pageInit 1 [⟨2 ^ 36 - 1,6,0⟩] = true ∧
    validBatch .mprotect 1 .pageInit 1 [⟨2 ^ 36,6,0⟩] = false := by native_decide

/-- Open the two page-only records produced by the released splitter and page chips.
Both page indices exercise all three address limbs. -/
def checkPages (_ : Unit) : Bool := (do
  let doc ← Lean.Json.parse (include_str "../../rust/sp1-comparison/tests/fixtures/global-page-records.json")
  let [a,b] ← Lean.fromJson? (α := List Lean.Json) doc | throw "expected two page records"
  let parse := fun (j : Lean.Json) => do
    let init ← (← j.getObjValAs? (List (List Nat)) "init").mapM row
    let fini ← (← j.getObjValAs? (List (List Nat)) "fini").mapM row
    let raw ← j.getObjValAs? (Array Nat) "wire"
    let some v := SP1PublicValues.decode? .mprotect (raw.map (fun (n : Nat) => (n : SP1Field))) | throw "invalid record width"
    let groups : Rows := fun lane => match lane with | .pageInit => init | .pageFinalize => fini | _ => []
    return (groups, v)
  let (left, first) ← parse a
  let (right, last) ← parse b
  let start := fun _ : Lane => 0
  let cfg := { (config .mprotect) with enable_untrusted_programs := 1 }
  let nonce : Vector SP1Field 4 := .replicate 4 1
  let next := cursor start [left]
  let opened := opensRecord .mprotect cfg nonce
  let bad : Rows := fun lane => (left lane).map fun e => {e with value := 7}
  return opened start left first && opened next right last &&
    !opened start right last && !opened start bad first &&
    !opened next right {last with last_finalize_page_idx := Lane.finalize.encode 0x12345679b} &&
    !validBatch .base 1 .pageInit 0 (left .pageInit) &&
    !validBatch .mprotect 0 .pageFinalize 0 (right .pageFinalize)
  : Except String Bool).toOption.getD false

end SP1CleanTest.Integration.StockGlobalMemory
