import SP1Clean.Export.NativeAir
import SP1Clean.Export.BoundaryPayloadSchedule
import SP1CleanTest.Alignment.Core.SparseObservedRows
import SP1CleanTest.Alignment.Support.SharedAssemblyExport
import SP1CleanTest.Core.ComponentExport

/-! # Rust export of the complete signed-payload verifier

Clean lowers the original 130-table registry, its generation modes and its public verifier.
The physical row and interaction references come from Lean's data-only shard compiler.
-/

namespace SP1CleanTest.Alignment.BoundaryPayloadExport
open Lean Circuit Air.Flat SP1Clean SP1Clean.Semantics SP1Clean.TraceGen SP1Clean.Export
open SP1Clean.Export.NativeShard.SpatialReads
open SP1CleanTest.Alignment.Core.SparseQueueRows (image events)
open SP1CleanTest.Alignment.Core.SparseObservedRows (source)

/-- Export the production verifier and its native compiler's complete witness for mixed and empty cuts. -/
def write (state : IO.Ref SharedAssemblyExport.State) (out : System.FilePath) : IO Unit := do
  for (name,labels) in [("installed_complete_payload",events),("installed_complete_payload_empty",[])] do
    let some target := source.replayNative? (FormalModel.Shard.policy SP1Prime image) image.program labels
      | throw (IO.userError s!"{name}: semantic replay failed")
    let ctx : InstalledAssembly.Context := ⟨image,source,target,default,InstalledAssembly.fixedProviderPreset⟩
    let some witness := SparseTape.compileBoundary? ctx labels
      | throw (IO.userError s!"{name}: native witness construction failed")
    let program ← IO.ofExcept ((lowerNativeAir ctx 4096).mapError toString)
    SharedAssemblyExport.write state out name program
    let reference := Json.mkObj [("publicInput",toJson ((toElements ctx.header).toArray.map (·.val))),
      ("witness",SP1CleanTest.Core.ComponentExport.physicalReference witness)]
    IO.FS.writeFile (out / s!"{name}.reference.json") (reference.compress ++ "\n")

end SP1CleanTest.Alignment.BoundaryPayloadExport
