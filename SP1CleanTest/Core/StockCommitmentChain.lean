import SP1Clean.FormalModel.Contracts.StockCommitmentChain
import SP1Clean.Math.SP1Field
import Lean.Data.Json.FromToJson.Basic

/-! # Released Core commitment streams

The shared fixture comes from the pinned Rust executor and its initial and finalized
non-execution record constructors. The Rust release suite regenerates its three padded
records in both configurations. The middle shard executes COMMIT, COMMIT_DEFERRED and HALT.
-/

namespace SP1CleanTest.Core.StockCommitmentChain
open SP1Clean SP1Clean.Semantics SP1Clean.Machine SP1Clean.FormalModel.StockCommitmentChain

private abbrev F := ZMod SP1Prime

private def banks : CommitmentStatement :=
  ⟨(Vector.replicate 8 0).set 3 0x1234abcd, (Vector.replicate 8 0).set 7 0x654321, true, true⟩

private def label : Option (List Nat) → Except String ExecutionEvent
  | none => pure .ordinary
  | some [clk,pc,next,code,a,b,result] =>
    pure (.syscall ⟨clk, .ofNat 64 pc, .ofNat 64 next, .ofNat 64 code, .ofNat 64 a, .ofNat 64 b, .ofNat 64 result⟩)
  | _ => throw "expected the seven fields of one released syscall event"

private def fixture : Except String (List ExecutionEvent × List (Array F)) := do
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

end SP1CleanTest.Core.StockCommitmentChain
