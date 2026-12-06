import SP1CleanTest.Alignment.Core.BootExecution
import Clean.Backends.Circom.R1CS

/-! Export the same KoalaBear BEQ constraint system for the taken and untaken paths
of the private-hint guest. The fixture exposes the row cells as inputs. -/

open Lean Backends.Circom SP1Clean SP1CleanTest.Core.BootExecution

private def artifacts (r : BranchRow) (names : List String) : Except String (String × ByteArray) := do
  unless r.component.operations.lookups.isEmpty do throw "BEQ contains a raw lookup"
  let width := r.component.width
  let ops := r.program.operations width
  return (← compileR1CS SP1Prime width names [] ops 1, ← compileModule SP1Prime width names [] ops 1)

private def writeJson (path : System.FilePath) (value : Json) : IO Unit :=
  IO.FS.writeFile path (value.pretty ++ "\n")

def main (args : List String) : IO UInt32 := do
  let [output] := args | IO.eprintln "usage: exportBootBranch OUTPUT_DIRECTORY"; return 2
  let directory := System.FilePath.mk output
  let some taken := compiledBranch? 0 | throw (IO.userError "missing taken BEQ")
  let some untaken := compiledBranch? 1 | throw (IO.userError "missing untaken BEQ")
  let names := (List.range taken.component.width).map fun i => s!"cell{i}"
  let (r1cs, wasm) ← IO.ofExcept (artifacts taken names)
  let other ← IO.ofExcept (artifacts untaken names)
  unless r1cs == other.1 && wasm == other.2 && taken.cells != untaken.cells do
    throw (IO.userError "expected distinct branch witnesses and identical compiled artifacts")
  IO.FS.createDirAll (directory / "inputs")
  IO.FS.writeFile (directory / "circuit.r1cs.json") (r1cs ++ "\n")
  IO.FS.writeBinFile (directory / "circuit.wasm") wasm
  writeJson (directory / "layout.json") (Json.mkObj [("inputNames", toJson names)])
  let cases := [("taken", taken.cells, true), ("untaken", untaken.cells, true),
    ("taken-forged", taken.forged, false), ("untaken-forged", untaken.forged, false)]
  for (label, cells, _) in cases do
    let values := cells.toList.map fun x => toJson (toString x.val)
    writeJson (directory / "inputs" / s!"{label}.json") (Json.mkObj (names.zip values))
  writeJson (directory / "cases.json") (toJson (cases.map fun (label, _, accepted) =>
    Json.mkObj [("id", toJson label), ("accepted", toJson accepted)]))
  IO.println "Exported taken and untaken BEQ rows over KoalaBear"
  return 0
