/-
Authors: Devon Tuma
-/
module

import SP1Clean.FormalModel.BootClaim
public import SP1Clean.Export.InstalledFixedPreset
public import SP1Clean.Export.InstalledHintAssembly

/-! # One guest for all eight host calls

The byte ledger test and the export comparison use the same native execution
and authenticated endpoints. No export driver participates in this replay.
-/

namespace SP1CleanTest.Core.EightCalls
open SP1Clean SP1Clean.Semantics SP1Clean.Export

-- A terminating RV64 program for comparison with independently written Rust
-- instructions. EXIT is reached only on the released unconstrained path.
private def guest : List (BitVec 32) := [
  0x00300293, 0x00000073, -- ENTER
  0x00028663,             -- beq t0, zero, +12
  0x00400293, 0x00000073, -- EXIT
  0x01b00293, 0x00000073, -- VERIFY
  0x0f000293, 0x00000073, -- HINT_LEN
  0x00028593,             -- mv a1, t0
  0x00020537,             -- lui a0, 0x20
  0x0f100293, 0x00000073, -- HINT_READ
  0x00058613,             -- mv a2, a1
  0x00050593,             -- mv a1, a0
  0x00d00513,             -- li a0, 13 (public values)
  0x00200293, 0x00000073, -- WRITE
  0x00000513, 0x02a00593, -- slot zero, value 42
  0x01000293, 0x00000073, -- COMMIT
  0x00100513, 0x00700593, -- slot one, value 7
  0x01a00293, 0x00000073, -- COMMIT_DEFERRED_PROOFS
  0x00000513, 0x00000293, 0x00000073] -- HALT 0

private def claim : FormalModel.BootClaim where
  image := ⟨guest.zipIdx.map (fun (word, i) => (BitVec.ofNat 64 (65536 + i * 4), word)), 65536, []⟩
  publicInputs := {}
  limits := {InstalledAssembly.fixedProviderPreset with events := guest.length}
  exitCode := 0
  output := [42, 7]
  commitments := ⟨(Vector.replicate 8 0).set 0 42, (Vector.replicate 8 0).set 1 7, true, true⟩

/-- Execute the fixed hint and check the observed bytes and commitments. -/
public def run (_ : Unit) : Except String (InstalledAssembly.Context × List Machine.ExecutionEvent) := do
  let hints : List Bytes := [[42, 7]]
  let some (events, target) := claim.run? hints
    | throw "eight-call guest failed to halt"
  unless claim.observes target.host events do
    throw "eight-call guest produced unexpected output, status or declarations"
  return (⟨claim.image, claim.boot hints, target, claim.commitments, claim.limits⟩, events)

end SP1CleanTest.Core.EightCalls
