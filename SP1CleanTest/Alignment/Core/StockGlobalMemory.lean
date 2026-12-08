import SP1Clean.Export.ShardGlobalMemory
import SP1CleanTest.Alignment.Core.StockExecutionChain

/-! # Released global memory records for a boot-to-HALT guest

The guest writes 90 to 0x123400 and loads it into x3 before declaring its digests.
The same Rust events arrive in one packed proof record or in five separate records.
-/

namespace SP1CleanTest.Alignment.Core.StockGlobalMemory
open SP1Clean SP1Clean.Semantics SP1Clean.Machine SP1Clean.Export SP1Clean.FormalModel.StockMemoryLedger
open SP1Clean.Export.NativeShard.SpatialReads
open SP1CleanTest.Core.StockCommitmentChain (banks label)
open SP1CleanTest.Alignment.Core.StockExecutionChain (guestImage)

private abbrev F := ZMod SP1Prime

private def image : ProgramImage :=
  guestImage [0x01200093, 0x00809093, 0x03408093, 0x00809093, 0x00008093,
    0x05a00113, 0x0020b023, 0x0000b183]

private def row : List Nat → Except String Event
  | [key, value, clock] => pure ⟨key,value,clock⟩
  | _ => throw "expected one global address, value and clock"

private def fixture (json : String) (layout : SP1PublicValuesLayout) (packed : Bool) :
    Except String (List ExecutionEvent × List Rows × List (Array F)) := do
  let doc ← Lean.Json.parse json
  let labels ← doc.getObjValAs? (List (Option (List Nat))) "labels"
  let records ← doc.getObjValAs? (List Lean.Json) (if packed then "packed" else "split")
  let parts ← records.mapM fun v => do
    let init ← (← v.getObjValAs? (List (List Nat)) "init").mapM row
    let fini ← (← v.getObjValAs? (List (List Nat)) "fini").mapM row
    let groups : Rows := fun lane => match lane with | .init => init | .finalize => fini | _ => []
    let wire ← v.getObjValAs? (Array Nat) (match layout with | .base => "base" | .mprotect => "mprotect")
    return (groups, wire.map (fun (n : Nat) => (n : F)))
  return (← labels.mapM label, parts.map Prod.fst, parts.map Prod.snd)

private def config (layout : SP1PublicValuesLayout) : SP1UntrustedConfig F :=
  ⟨0, match layout with | .base => none | .mprotect => some ⟨0,.replicate 3 #v[0,0,0],.replicate 2 #v[0,0,0]⟩⟩

private def checkCase (image : ProgramImage) (hints : List Bytes) (json : String) (packed : Bool) (address : Nat) : Bool := Id.run do
  let .ok (events, _, _) := fixture json .base packed | return false
  let source : ExecutionSnapshot := { sail := { registers := (Soundness.Target.configuredState image.entry).regs,
                                                memory := image.initialMemory }, host := {io.hints := hints}, clock := 1 }
  let some target := source.replayNative? (FormalModel.Shard.policy SP1Prime image) image.program events | return false
  let ctx : InstalledAssembly.Context := ⟨image,source,target,banks,InstalledAssembly.fixedProviderPreset⟩
  let some pieces := Payload.partition? ctx events (if packed then [] else [events.length,0,0,0]) | return false
  let some shards := pieces.mapM Payload.compileSubmitted? | return false
  unless Payload.checkSubmitted ctx.image banks target source shards do return false
  return [SP1PublicValuesLayout.base, .mprotect].all fun layout => Id.run do
    let .ok (_, chunks, raw) := fixture json layout packed | return false
    let ok := fun cs words => Payload.checkGlobalOpenings layout (config layout) false ctx
      (shards.map (·.statement)) (pieces.map Prod.snd) cs words
    let some last := raw.getLast? | return false
    let change := fun (i : Nat) => raw.dropLast ++ [last.set! i (last[i]! + 1)]
    let forge := fun (edit : Event → Event) => chunks.map fun rows lane =>
      if lane = .finalize then (rows lane).map (fun e => if e.key = address then edit e else e) else rows lane
    return ok chunks raw && !ok chunks (change 126) && !ok chunks (change 98) &&
      !ok chunks (change 151) && !ok (forge fun e => {e with value := e.value + 1}) raw &&
      !ok (forge fun e => {e with clock := e.clock + 1}) raw &&
      (packed || !ok chunks (change (match layout with | .base => 152 | .mprotect => 168))) &&
      (layout == .base || !ok chunks (change 153))

/-- Verify all native arrays and both wire layouts against packed or deferred store/load records. -/
def checkGuest (packed : Bool) : Bool :=
  checkCase image [] (include_str "../../../rust/sp1-comparison/tests/fixtures/global-memory-chain.json") packed 0x123400

/-- HINT_READ seeds two words. A later LD stamps only the second. Compare the two final
clocks and the exact values against both layouts of the released proof record. -/
def checkHint (_ : Unit) : Bool :=
  let program := guestImage [0x00120537, 0x00900593, 0x0f100293, 0x73, 0x00853183]
  checkCase program [[1,2,3,4,5,6,7,8,9]] (include_str "../../../rust/sp1-comparison/tests/fixtures/global-hint-chain.json") true 0x120000

/-- Open the two page-only records produced by the released splitter and page chips.
Both page indices exercise all three address limbs. -/
def checkPages (_ : Unit) : Bool := (do
  let doc ← Lean.Json.parse (include_str "../../../rust/sp1-comparison/tests/fixtures/global-page-records.json")
  let [a,b] ← Lean.fromJson? (α := List Lean.Json) doc | throw "expected two page records"
  let parse := fun (j : Lean.Json) => do
    let init ← (← j.getObjValAs? (List (List Nat)) "init").mapM row
    let fini ← (← j.getObjValAs? (List (List Nat)) "fini").mapM row
    let raw ← j.getObjValAs? (Array Nat) "wire"
    let some v := SP1PublicValues.decode? .mprotect (raw.map (fun (n : Nat) => (n : F))) | throw "invalid record width"
    let groups : Rows := fun lane => match lane with | .pageInit => init | .pageFinalize => fini | _ => []
    return (groups, v)
  let (left, first) ← parse a
  let (right, last) ← parse b
  let start := fun _ : Lane => 0
  let cfg := { (config .mprotect) with enable_untrusted_programs := 1 }
  let nonce : Vector F 4 := .replicate 4 1
  let next := cursor start [left]
  let opened := opensRecord .mprotect cfg nonce
  let bad : Rows := fun lane => (left lane).map fun e => {e with value := 7}
  return opened start left first && opened next right last &&
    !opened start right last && !opened start bad first &&
    !opened next right {last with last_finalize_page_idx := Lane.finalize.encode 0x12345679b} &&
    !validBatch .base 1 .pageInit 0 (left .pageInit) &&
    !validBatch .mprotect 0 .pageFinalize 0 (right .pageFinalize)
  : Except String Bool).toOption.getD false

end SP1CleanTest.Alignment.Core.StockGlobalMemory
