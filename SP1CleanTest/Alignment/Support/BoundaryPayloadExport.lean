module

public import SP1Clean.Export.NativeAir
public import SP1Clean.FormalModel.BootClaim
import SP1Clean.Export.BoundaryPayloadSchedule
public import SP1CleanTest.Alignment.Core.SparseObservedRows
public import SP1CleanTest.Alignment.Support.SharedAssemblyExport
import SP1CleanTest.Core.ComponentExport
import SP1CleanTest.Alignment.Core.EightCalls

/-! # Rust export of the complete signed-payload verifier

Clean lowers the original 130-table registry, its generation modes and its public verifier.
The physical row and interaction references come from Lean's data-only shard compiler.
-/

public section

namespace SP1CleanTest.Alignment.BoundaryPayloadExport
open Lean SP1Clean SP1Clean.Semantics SP1Clean.TraceGen SP1Clean.Export
open SP1Clean.Export.NativeShard.SpatialReads
open SP1CleanTest.Alignment.Core.SparseQueueRows (image events)
open SP1CleanTest.Alignment.Core.SparseObservedRows (source)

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
  let (ctx, labels) ← IO.ofExcept (SP1CleanTest.Core.EightCalls.run ())
  writeCase state out "installed_complete_handlers" ctx labels

end SP1CleanTest.Alignment.BoundaryPayloadExport
