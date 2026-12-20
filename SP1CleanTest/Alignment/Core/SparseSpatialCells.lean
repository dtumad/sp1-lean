module

meta import SP1Clean.Export.SparseSpatialCells
meta import SP1CleanTest.Alignment.Core.SparseObservedRows
import SP1Clean.Export.SparseSpatialCells
import SP1CleanTest.Alignment.Core.SparseObservedRows

/-! # Executing the allocation-bound spatial compiler on a complete host trace

Three WRITEs read the same untouched guest word. The spatial replacement generates one quiet
opening per call and a power-of-two padded height. The final paid tables are retallied at the
public verifier and all physical rows for Byte, the event count and both shared resource buses.
-/

public section

open Clean

namespace SP1CleanTest.Alignment.Core.SparseSpatialCells
open Circuit Air.Flat SP1Clean SP1Clean.Semantics SP1Clean.TraceGen SP1Clean.Export
open NativeShard.SpatialReads
open SP1CleanTest.Alignment.Core.SparseQueueRows (image events)
open SP1CleanTest.Alignment.Core.SparseObservedRows (source)

def physical? : Option (Nat × Nat × Nat × Bool × Bool) := do
  let target ← source.replayNative? (FormalModel.Shard.policy SP1Prime image) image.program events
  let ctx : InstalledAssembly.Context := ⟨image,source,target,default,InstalledAssembly.fixedProviderPreset⟩
  match SparseTape.compileAllocation? ctx events with
  | none => none
  | some witness =>
    match witness.tables[118]?, witness.tables[119]? with
    | some opening, some fixed =>
      let src := WriteProbe.QuietOpening.source (p := SP1Prime) source.sail.memory
      let pulls := opening.interactions.filter fun i => i.channel.name == src.channel.name && i.direction == .pull && i.mult != 0
      let funding := fixed.interactions.filter fun i => i.channel.name == src.channel.name && i.direction == .push && i.mult != 0
      let shared := [Channels.byteChannel (p := SP1Prime) |>.name,
        CumulativeBudget.chargeChannel (p := SP1Prime) (HostResources.names ctx) |>.name,
        CumulativeBudget.stateChannel (p := SP1Prime) (HostResources.names ctx) |>.name,
        ProgramCounterInstallation.name (assembly ctx)]
      let ledger := witness.interactions.filter (fun i => shared.contains i.channel.name)
      let active := shared.all fun name => ledger.any fun i => i.channel.name == name && i.mult != 0
      some (witness.tables.length,opening.length,pulls.length,funding.map (·.mult.val) == [3],
        active && (Soundness.ByteProviderDemand.tally ledger).isEmpty)
    | _, _ => none

/-- Three occurrences share one actual fixed word. The final registered tables discharge
all four retallied channels at the public header. -/
theorem observed_cells : physical? = some (123,4,3,true,true) := by native_decide

end SP1CleanTest.Alignment.Core.SparseSpatialCells
