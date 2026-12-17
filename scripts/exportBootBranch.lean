import SP1CleanTest.Alignment.Core.BootExecution
import Clean.Backends.Circom.R1CS

/-! Export an active BEQ with public source and target State messages and a private
physical instruction row. The interpreter supplies the public endpoints independently. -/

open Lean Clean Backends.Circom SP1Clean SP1CleanTest.Core.BootExecution

private def publicNames : List String :=
  ["source", "target"].flatMap fun endpoint =>
    ["clkHigh", "clkLow", "pc0", "pc1", "pc2"].map fun limb => endpoint ++ "_" ++ limb

private def artifacts (r : BranchRow) (names : List String) : Except String (String × ByteArray) := do
  let some program := r.transition? | throw "could not wire the BEQ State channel"
  let width := publicNames.length + r.component.width
  let ops := program.operations width
  return (← compileR1CS SP1Prime width names [] ops 1 (numPrvInputs := r.component.width),
    ← compileModule SP1Prime width names [] ops 1 (numPrvInputs := r.component.width))

private def writeJson (path : System.FilePath) (value : Json) : IO Unit :=
  IO.FS.writeFile path (value.pretty ++ "\n")

private def sample (hint : BitVec 8) : Option (BranchRow × Array (ZMod SP1Prime)) :=
  match compiledBranch? hint, branchEndpoints? hint with
  | some row, some header => some (row, header)
  | _, _ => none

def main (args : List String) : IO UInt32 := do
  let [output] := args | IO.eprintln "usage: exportBootBranch OUTPUT_DIRECTORY"; return 2
  let directory := System.FilePath.mk output
  let some (taken, jump) := sample 0 | throw (IO.userError "missing taken BEQ")
  let some (untaken, fallThrough) := sample 1 | throw (IO.userError "missing untaken BEQ")
  let some (other, otherHeader) := sample 2 | throw (IO.userError "missing second untaken BEQ")
  let names := publicNames ++ (List.range taken.component.width).map fun i => s!"cell{i}"
  let (r1cs, wasm) ← IO.ofExcept (artifacts taken names)
  for row in [untaken, other] do
    let compiled ← IO.ofExcept (artifacts row names)
    unless r1cs == compiled.1 && wasm == compiled.2 do
      throw (IO.userError "branch inputs changed the compiled artifacts")
  unless jump != fallThrough && otherHeader == fallThrough && untaken.cells != other.cells do
    throw (IO.userError "expected two distinct private rows at the same fall-through boundary")
  IO.FS.createDirAll (directory / "inputs")
  IO.FS.writeFile (directory / "circuit.r1cs.json") (r1cs ++ "\n")
  IO.FS.writeBinFile (directory / "circuit.wasm") wasm
  writeJson (directory / "layout.json") (Json.mkObj [("inputNames", toJson names), ("publicInputNames", toJson publicNames)])
  let cases := [("taken", jump, taken.cells, true), ("untaken", fallThrough, untaken.cells, true),
    ("untaken-other", otherHeader, other.cells, true), ("taken-forged", jump, taken.forged, false),
    ("untaken-forged", fallThrough, untaken.forged, false), ("wrong-target", fallThrough, taken.cells, false),
    ("wrong-source", jump.set! 1 (jump[1]! + 8), taken.cells, false)]
  for (label, header, cells, _) in cases do
    unless header.size == publicNames.length && header.size + cells.size == names.length do
      throw (IO.userError "incorrect branch signal layout")
    let values := (header ++ cells).toList.map fun x => toJson (toString x.val)
    writeJson (directory / "inputs" / s!"{label}.json") (Json.mkObj (names.zip values))
  writeJson (directory / "cases.json") (toJson (cases.map fun (label, _, _, accepted) =>
    Json.mkObj [("id", toJson label), ("accepted", toJson accepted)]))
  IO.println "Exported three BEQ witnesses with public State endpoints and private physical rows"
  return 0
