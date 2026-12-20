module

meta import SP1Clean.Export.SparseOriginalSupervisor
meta import SP1CleanTest.Core.SparseTape
import SP1Clean.Export.SparseOriginalSupervisor
public import SP1CleanTest.Core.SparseTape

/-! # Executing the complete original supervisor on nonempty and empty local segments -/

public section

open Clean

namespace SP1CleanTest.Alignment.Core.SparseOriginalSupervisor
open Circuit Air.Flat SP1Clean SP1Clean.Semantics SP1Clean.TraceGen SP1Clean.Export SP1CleanTest.Core.SparseTape

def physical? (events : List Machine.ExecutionEvent) : Option (Nat × Bool × Bool) := do
  let target ← source.replayNative? policy image.program events
  let ctx : InstalledAssembly.Context := ⟨image,source,target,default,.native SP1Prime⟩
  match SparseTape.original? ctx events with
  | none => none
  | some result =>
    let actual := WriteGeneratedByteClients.collect image source target result.finish (.empty _) ctx.header result.tables
    let paid := (result.tables.drop 32).take 23
    let layout := paid.map (·.component.circuit.name) ==
      (((Soundness.sp1ProviderTables (p := SP1Prime)).take 23).map (·.circuit.name))
    some (result.tables.length,layout,(Soundness.ByteProviderDemand.tally actual).isEmpty)

/-- The mixed path compiles into the complete original registry. Retallying the public
verifier and all 98 actual tables leaves zero outstanding Byte messages. -/
theorem mixed_sparse_tape : physical? tape = some (98,true,true) := by native_decide

/-- The same public and provider sites balance across an empty segment with a live hint queue. -/
theorem empty_tape : physical? [] = some (98,true,true) := by native_decide

end SP1CleanTest.Alignment.Core.SparseOriginalSupervisor
