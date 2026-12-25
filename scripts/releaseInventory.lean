import SP1Clean.Export.BoundaryPayloadInstallation
import SP1CleanTest.Alignment.Support.BranchEnsembleFixture

/-! Read the installed native assembly directly. This is inventory metadata, not AIR lowering.
Generated reports live under the ignored build tree; Rust supplies the independent release layout.
-/

open Clean

open SP1Clean.Export.InstalledAssembly
open Lean Circuit Air.Flat SP1Clean.Audit.BranchEnsemble

private def publicFields : SP1Clean.SP1PublicIO String where
  init_clk_0_16 := "init_clk_0_16"
  init_clk_16_24 := "init_clk_16_24"
  init_clk_24_32 := "init_clk_24_32"
  init_clk_32_48 := "init_clk_32_48"
  init_pc0 := "init_pc0"
  init_pc1 := "init_pc1"
  init_pc2 := "init_pc2"
  final_clk_0_16 := "final_clk_0_16"
  final_clk_16_24 := "final_clk_16_24"
  final_clk_24_32 := "final_clk_24_32"
  final_clk_32_48 := "final_clk_32_48"
  final_pc0 := "final_pc0"
  final_pc1 := "final_pc1"
  final_pc2 := "final_pc2"
  exit_code := "exit_code"
  is_execution_shard := "is_execution_shard"
  committed_value_digest := Vector.ofFn fun i => s!"committed_value_digest[{i.val}]"
  deferredProofsDigest := Vector.ofFn fun i => s!"deferredProofsDigest[{i.val}]"
  commitSyscall := "commitSyscall"
  commitDeferredSyscall := "commitDeferredSyscall"

private def inventory (ensemble : Ensemble (ZMod SP1Clean.SP1Prime) SP1Clean.SP1PublicIO) : Json :=
  let tables := ensemble.tables.mapIdx fun index component => Json.mkObj [
    ("slot", toJson index), ("name", toJson component.circuit.name),
    ("width", toJson component.width), ("inputWidth", toJson component.rowOffset),
    ("fixedColumns", toJson (component.generation.cells.1.toList.zipIdx.filterMap
      (fun (cell, index) => if cell.isFixed then some index else none))),
    ("lookups", toJson (component.rowOperations.lookups.map (·.table.name)))]
  Json.mkObj [
    ("channels", toJson (ensemble.channels.map RawChannel.name)),
    ("tables", toJson tables),
    ("publicWidth", toJson (size SP1Clean.SP1PublicIO))]

private def releaseInventory : IO Unit := do
  let ctx := context target
  IO.println <| (Json.mkObj [
    ("publicLayout", toJson (toElements publicFields).toList),
    ("branch", inventory (assembly ctx)),
    ("installed", inventory (SP1Clean.Export.NativeShard.SpatialReads.Payload.assembly ctx))]).compress

#eval releaseInventory
