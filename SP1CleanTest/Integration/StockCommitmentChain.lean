module

meta import SP1Clean.FormalModel.Contracts.StockExecutionChain
public import SP1Clean.FormalModel.Contracts.StockExecutionChain
public import SP1Clean.Math.SP1Field
public import Lean.Data.Json.FromToJson.Basic

/-! # Released Core commitment streams

The shared fixture comes from the pinned Rust executor and its initial and finalized
non-execution record constructors. The Rust release suite regenerates its three padded
records in both configurations. The middle shard executes COMMIT, COMMIT_DEFERRED and HALT.
-/

public section

namespace SP1CleanTest.Integration.StockCommitmentChain
open SP1Clean SP1Clean.Semantics SP1Clean.Machine SP1Clean.FormalModel.StockCommitmentChain

/-- The two declarations made by the released guest. -/
@[expose] def banks : CommitmentStatement :=
  ⟨(Vector.replicate 8 0).set 3 0x1234abcd, (Vector.replicate 8 0).set 7 0x654321, true, true⟩

/-- Decode one released instruction or syscall observation shared by the Rust fixtures. -/
@[expose] def label : Option (List Nat) → Except String ExecutionEvent
  | none => pure .ordinary
  | some [clk,pc,next,code,a,b,result] =>
    pure (.syscall ⟨clk, .ofNat 64 pc, .ofNat 64 next, .ofNat 64 code, .ofNat 64 a, .ofNat 64 b, .ofNat 64 result⟩)
  | _ => throw "expected the seven fields of one released syscall event"

/-- The exact event labels and independently produced physical records of the released guest. -/
@[expose] def fixture : Except String (List ExecutionEvent × List (Array SP1Field)) := do
  let doc ← Lean.Json.parse (include_str "../../rust/sp1-comparison/tests/fixtures/commitment-chain.json")
  let labels ← doc.getObjValAs? (List (Option (List Nat))) "labels"
  let words ← doc.getObjValAs? (List (Array Nat)) "records"
  return (← labels.mapM label, words.map fun row => row.map Nat.cast)

private def released (layout : SP1PublicValuesLayout) : Bool := Id.run do
  let .ok (events, raw) := fixture | return false
  let [first, active, last] := raw | return false
  let tapes := [[], events, []]
  let ok := checkProofValues layout banks tapes
  return ok raw && !ok [active, first, last] && !ok [first, active, last.pop] &&
    !ok [first, active.push 0, last] && !ok [first, active, last.set! 0 1] &&
    !ok [first, active, last.set! 71 0] && !ok [first, active, last.set! 144 0] &&
    !ok [first, active, last.set! 146 0] && !ok [first, active, last.set! 145 0] &&
    !ok [first, active, last.set! 147 0] && !ok [first.set! 88 1, active, last] &&
    !checkProofValues layout banks [[], [], []] raw &&
    !checkProofValues layout {banks with deferred := banks.deferred.set 7 1} tapes raw &&
    !checkProofValues layout {banks with commit := false} tapes raw

example : released .base = true := by native_decide
example : released .mprotect = true := by native_decide

/-- The stock guest starts at 0x78000000, runs from clock one to 945 and parks at PC one.
Changing a link, moving the first marker onto an inactive shard, or dropping the cumulative
exit code after a nonzero HALT changes the Core result. -/
private def coordinates (layout : SP1PublicValuesLayout) : Bool := Id.run do
  let .ok (events, raw) := fixture | return false
  let [first, active, last] := raw | return false
  let check := fun (experimental : Bool) (rows : List (Array SP1Field)) =>
    FormalModel.StockExecutionChain.checkProofValues layout #v[0,30720,0] experimental banks [[],events,[]] rows
  let panicked := active.set! 87 9
  let carried := (last.set! 86 9).set! 87 9
  -- The high half stays constant, and the low half changes on the executing shard.
  let clocks := fun (i : Nat) => [first,active.set! i (active[i]! + 1),last]
  return check false raw && !check false [] && !check false [first,active.set! 80 4,last] &&
    !check false (clocks 121) && check false (clocks 122) && !check false (clocks 123) &&
    !check false (clocks 124) && check false (clocks 148) && !check false (clocks 149) &&
    !check false (clocks (match layout with | .base => 156 | .mprotect => 172)) && check false (clocks 186) &&
    check false [first,active,last.set! 149 77] &&
    !check false [first,active.set! 117 945,last] && !check false [first,active,last.set! 83 5] &&
    !check false [first.set! 150 1,active.set! 150 0,last] && !check false [first,active.set! 150 0,last] &&
    !check false [first,active,last.set! 150 1] && !check false [first,active,last.set! 150 2] &&
    !check false [first,panicked,carried] && check true [first,panicked,carried] &&
    !check true [first,panicked,last] && !check true [first,panicked,carried.set! 87 0] &&
    !FormalModel.StockExecutionChain.checkProofValues layout #v[0,0,30720] false banks [[],events,[]] raw

example : coordinates .base = true := by native_decide
example : coordinates .mprotect = true := by native_decide

/-- A separately published public bank followed by a deferred bank on the rest of the same
Rust tape. A reversed schedule, malformed flag or changed previously nonzero digest fails. -/
private def independent : Bool := Id.run do
  let .ok (events, raw) := fixture | return false
  let some [_, core, tail] := raw.mapM (SP1PublicValues.decode? .base) | return false
  let both := published (p := SP1Prime) banks
  let publicOnly := { both with deferredFlag := 0, deferredDigest := .replicate 8 0 }
  let first := write core initial publicOnly
  let second := write core publicOnly both
  let tapes := [events.take 10, events.drop 10, []]
  let test := check banks tapes
  let unflagged := {publicOnly with publicFlag := 0}
  let other := {unflagged with publicDigest := (initial (p := SP1Prime)).publicDigest.set 0 #v[42,0,0,0]}
  return test [first, second, tail] &&
    !check banks [events.drop 10, events.take 10, []] [first, second, tail] &&
    !test [write core initial {publicOnly with publicFlag := 2}, second, tail] &&
    !check banks [[.ordinary], events, []] [write core initial other, write core other both, tail] &&
    !check banks [[]] [write {core with is_execution_shard := 0} initial both] &&
    !check (p := SP1Prime) banks [] [] &&
    check banks [[.ordinary]] [write core initial both]

example : independent = true := by native_decide

/-- The verifier layout selects the offset of the nonce and the optional trap fields. -/
example :
    let data := Vector.ofFn (fun i : Fin 187 => i.val)
    let base := SP1PublicValues.decode .base data
    let prot := SP1PublicValues.decode .mprotect data
    base.proof_nonce = #v[152,153,154,155] ∧ prot.proof_nonce = #v[168,169,170,171] ∧
    (prot.mprotect.map (·.trap_context)) = some #v[#v[153,154,155], #v[156,157,158], #v[159,160,161]] := by native_decide

end SP1CleanTest.Integration.StockCommitmentChain
