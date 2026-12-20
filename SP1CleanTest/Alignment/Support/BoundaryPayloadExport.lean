module

public import SP1Clean.Export.NativeAir
public import SP1Clean.FormalModel.BootClaim
import SP1Clean.Export.BoundaryPayloadSchedule
public import SP1CleanTest.Alignment.Core.SparseObservedRows
public import SP1CleanTest.Alignment.Support.SharedAssemblyExport
import SP1CleanTest.Core.ComponentExport

/-! # Rust export of the complete signed-payload verifier

Clean lowers the original 130-table registry, its generation modes and its public verifier.
The physical row and interaction references come from Lean's data-only shard compiler.
-/

public section

open Clean

namespace SP1CleanTest.Alignment.BoundaryPayloadExport
open Lean Circuit Air.Flat SP1Clean SP1Clean.Semantics SP1Clean.TraceGen SP1Clean.Export
open SP1Clean.Export.NativeShard.SpatialReads
open SP1CleanTest.Alignment.Core.SparseQueueRows (image events)
open SP1CleanTest.Alignment.Core.SparseObservedRows (source)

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

private def writeCase (state : IO.Ref SharedAssemblyExport.State) (out : System.FilePath)
    (name : String) (ctx : InstalledAssembly.Context) (labels : List Machine.ExecutionEvent) : IO Unit := do
  let some witness := SparseTape.compileBoundary? ctx labels
    | throw (IO.userError s!"{name}: native witness construction failed")
  let program ← IO.ofExcept ((lowerNativeAir ctx 4096).mapError toString)
  SharedAssemblyExport.write state out name program
  let reference := Json.mkObj [("publicInput",toJson ((toElements ctx.header).toArray.map (·.val))),
    ("witness",SP1CleanTest.Core.ComponentExport.physicalReference witness)]
  IO.FS.writeFile (out / s!"{name}.reference.json") (reference.compress ++ "\n")

/-- Export the supplied-hook and empty cuts, then the boot guest with all eight calls. -/
def write (state : IO.Ref SharedAssemblyExport.State) (out : System.FilePath) : IO Unit := do
  for (name,labels) in [("installed_complete_payload",events),("installed_complete_payload_empty",[])] do
    let some target := source.replayNative? (FormalModel.Shard.policy SP1Prime image) image.program labels
      | throw (IO.userError s!"{name}: semantic replay failed")
    writeCase state out name ⟨image,source,target,default,InstalledAssembly.fixedProviderPreset⟩ labels
  let hints : List Bytes := [[42, 7]]
  let some (labels, target) := claim.run? hints
    | throw (IO.userError "eight-call guest failed to halt")
  unless claim.observes target.host labels do
    throw (IO.userError "eight-call guest produced unexpected output, status or declarations")
  writeCase state out "installed_complete_handlers"
    ⟨claim.image, claim.boot hints, target, claim.commitments, claim.limits⟩ labels

end SP1CleanTest.Alignment.BoundaryPayloadExport
