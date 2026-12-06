import SP1CleanTest.Alignment.Core.BootExecution
import ToClean.Backends.Circom.PrivateInputs

/-! Export one final-memory assertion for both branches of the boot guest.
The public image fixes the source ROM. The private input includes both complete
physical finalizer blocks with their occupancy flags and the eight change slots. -/

open Lean Backends.Circom Air.Flat SP1Clean Export SP1CleanTest.Core.BootExecution

private abbrev Fp := ZMod SP1Prime

private def cases? (regs ram : SlotEnsemble.Block Fp) (hint : BitVec 8) : Option (List MemoryCase) := do
  let some w := Export.BootExecution.compile? claim [[hint]] | none
  let some gr := w.rows.tables[3]? | none
  let some mr := w.rows.tables[4]? | none
  guard (gr.component.circuit.name == regs.component.circuit.name && mr.component.circuit.name == ram.component.circuit.name)
  guard (gr.table.length ≤ regs.capacity && mr.table.length ≤ ram.capacity)
  let cells := (SlotEnsemble.values [(gr,regs.capacity),(mr,ram.capacity)]).toArray
  let opened ← claim.image.memorySnapshot.openPatch? w.target.sail.memorySnapshot 8
  memoryCases? regs ram (opened.map FinalMemoryChange.encodeSlot) cells

private def writeJson (path : System.FilePath) (v : Json) := IO.FS.writeFile path (v.compress ++ "\n")

/-- Extend Clean's input and local-witness signals with the products introduced by
its own expression flattener. Check each product's references and destination. -/
private def assignment? (ops : List (FlatOperation Fp)) (inputs : Array Fp) : Option (Array Fp) := do
  let base := #[1] ++ FlatOperation.witgen (.empty _) (.empty _) ops inputs
  let vm := VarMap.init inputs.size 1 SP1Prime
  let start : FlattenState Fp := {nextSignal := base.size}
  let products := ops.foldl (init := start) fun st op =>
    match op with
    | .assert expr => (flattenExpr vm expr st).2
    | _ => st
  products.constraints.reverse.foldlM (init := base) fun signals (left,right,out) => do
    guard (out == [(signals.size,1)])
    let linear (terms : List (Nat × Fp)) := terms.foldlM (init := (0 : Fp)) fun acc (i,k) => do
      let x ← signals[i]?
      return acc + k * x
    return signals.push ((← linear left) * (← linear right))

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: exportBootFinalMemory OUTPUT_DIRECTORY"; return 2
  let dir := System.FilePath.mk out
  let (regs,ram) := PrivateFinalMemory.blocks 0 8 2
  let width := PrivateFinalMemory.blockEnd ram
  let input := PrivateFinalMemory.Input 8 width
  let n := size input
  let some a := PrivateFinalMemory.circuit? claim.image.memorySnapshot 8 width regs ram
    | throw (IO.userError "invalid native finalizer layout")
  let ops := (a.main (varFromOffset input 0)).operations n
  let names := (List.range n).map fun i => s!"v{i}"
  let r1cs ← IO.ofExcept (compileR1CSWithPrivateInputs SP1Prime 0 n names [] ops 1)
  let wasm ← IO.ofExcept (compileModule SP1Prime n names [] ops 1)
  IO.FS.createDirAll (dir / "inputs")
  IO.FS.createDirAll (dir / "witnesses")
  IO.FS.writeFile (dir / "circuit.r1cs.json") (r1cs ++ "\n")
  IO.FS.writeBinFile (dir / "circuit.wasm") wasm
  writeJson (dir / "layout.json") (Json.mkObj [("inputNames",toJson names),("publicInputNames",Json.arr #[])])
  let mut cases := #[]
  for (name,hint) in [("zero",(0 : BitVec 8)),("nonzero",1)] do
    let some samples := cases? regs ram hint | throw (IO.userError s!"failed to open {name} boot witness")
    for c in samples do
      let id := s!"{name}-{c.name}"
      let fields := (toElements (M := FinalMemoryChange.Opening 8) c.opening).toArray ++ c.cells
      unless fields.size == n do throw (IO.userError s!"incorrect field count in {id}")
      writeJson (dir / "inputs" / s!"{id}.json") (Json.mkObj (names.zip (fields.toList.map fun f => toJson (toString f.val))))
      let some z := assignment? ops.toFlat fields | throw (IO.userError s!"invalid intermediate in {id}")
      writeJson (dir / "witnesses" / s!"{id}.json") (toJson (z.map (fun f => toString f.val)))
      cases := cases.push (Json.mkObj [("id",toJson id),("accepted",toJson c.accepted)])
  writeJson (dir / "cases.json") (.arr cases)
  IO.println s!"Exported {cases.size} boot final-memory assignments on one {n}-input circuit."
  return 0
