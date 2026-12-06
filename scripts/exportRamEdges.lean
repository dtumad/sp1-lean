import SP1Clean.Export.PrivateRamCut
import SP1CleanTest.Alignment.Core.BootExecution
import ToClean.Backends.Circom.PrivateInputs
import ToClean.Backends.Circom.ProductWitness

/-! Export the same adjacent-byte verifier for both branches of the private-hint boot guest.
Expected change bits come from original Sail endpoint bytes. Negative cases change the
physical address, witness decomposition, change flag, or shared memory opening. -/

open Lean Backends.Circom SP1Clean Semantics Export.PrivateRamByte SP1CleanTest.Core.BootExecution

private abbrev Fp := ZMod SP1Prime
private abbrev EdgeCase := String × Bool × EdgeInput 8 Fp
private abbrev Case := String × Bool × CutInput 8 Fp

private def edgeAt (t : MemorySnapshot) (a b : Nat) : Edge Fp :=
  let query := fun k => populate t (Soundness.Target.bitVecToWord (BitVec.ofNat 64 k))
  ⟨query a,query b,if t.memory.read a = t.memory.read b then 0 else 1⟩

private def samples (hint : BitVec 8) : Option (List Case) := do
  let (_,target) ← claim.run? [[hint]]
  let t := target.sail.memorySnapshot
  let slots ← claim.image.memorySnapshot.openPatch? t 8
  let fields := slots.map FinalMemoryChange.encodeSlot
  let destination := 0x20000
  let boundary := edgeAt t (destination - 1) destination
  guard (boundary.changed == if hint == 0 then 0 else 1)
  let positive : List (String × Nat) := [("first",1),("public-code",0x10000),
    ("hint",destination),("after-hint",destination + 1),("public-output",0x30000),
    ("double-carry",2^32),("last",2^48-1)]
  let valid : List EdgeCase := positive.map fun (name,b) => (name,true,(fields,edgeAt t (b-1) b))
  let malformed : List EdgeCase := [
    ("opposite-flag",false,(fields,{boundary with changed := 1-boundary.changed})),
    ("nonboolean",false,(fields,{boundary with changed := 2})),
    ("claimed-byte",false,(fields,{boundary with after := {boundary.after with value := boundary.after.value + 1}})),
    ("unused-lane",false,(fields,{boundary with after :=
      {boundary.after with octets := boundary.after.octets.set 7 (boundary.after.octets[7]+1)}})),
    ("byte-alias",false,(fields,{boundary with after :=
      {boundary.after with octets := boundary.after.octets.set 0 256}})),
    ("address-alias",false,(fields,{boundary with after :=
      {boundary.after with address := #v[65536,1,0,0]}})),
    ("skip",false,(fields,edgeAt t (destination-2) destination)),
    ("reverse",false,(fields,edgeAt t destination (destination-1))),
    ("one-past",false,(fields,edgeAt t (2^48-1) (2^48))),
    ("wrap",false,(fields,edgeAt t (2^48-1) 0))]
  let missing : List EdgeCase := if hint == 0 then [] else
    [("erased-opening",false,(Vector.replicate 8 (FinalMemoryChange.encodeSlot none),boundary))]
  let ordinary : List Case := (valid ++ malformed ++ missing).map fun (name,ok,opening,e) =>
    (name,ok,(opening,⟨e.after.address,e.changed,e⟩))
  let start := populateCut (p := SP1Prime) t 0
  let stop := populateCut (p := SP1Prime) t (2^48)
  let ends : List Case := [
    ("zero-endpoint",true,(fields,start)),("exclusive-endpoint",true,(fields,stop)),
    ("zero-labeled-as-cut",false,(fields,{start with bit := 1})),
    ("exclusive-labeled-as-cut",false,(fields,{stop with bit := 1})),
    ("beyond-exclusive-endpoint",false,(fields,{stop with point := pointWord (2^48+1)})),
    ("unbound-candidate",false,(fields,⟨pointWord (destination+2),boundary.changed,boundary⟩))]
  return (ordinary ++ ends).map fun (name,ok,x) => (s!"hint-{hint.toNat}-{name}",ok,x)

private def writeJson (path : System.FilePath) (value : Json) := IO.FS.writeFile path (value.compress ++ "\n")

def main (args : List String) : IO UInt32 := do
  let [output] := args | IO.eprintln "usage: exportRamEdges OUTPUT_DIRECTORY"; return 2
  let dir := System.FilePath.mk output
  let idx := CutInput 8
  let n := size idx
  let ops := ((cutCircuit (p := SP1Prime) claim.image.memorySnapshot 8).main (varFromOffset idx 0)).operations n
  let names := (List.range n).map fun i => s!"v{i}"
  let r1cs ← IO.ofExcept (compileR1CSWithPrivateInputs SP1Prime 0 n names [] ops 1)
  let wasm ← IO.ofExcept (compileModule SP1Prime n names [] ops 1)
  IO.FS.createDirAll (dir / "inputs")
  IO.FS.createDirAll (dir / "witnesses")
  IO.FS.writeFile (dir / "circuit.r1cs.json") (r1cs ++ "\n")
  IO.FS.writeBinFile (dir / "circuit.wasm") wasm
  writeJson (dir / "layout.json") (Json.mkObj [("inputNames",toJson names),("publicInputNames",Json.arr #[])])
  let mut cases := #[]
  for hint in ([0,1] : List (BitVec 8)) do
    let some rows := samples hint | throw (IO.userError s!"failed to open guest RAM for hint {hint.toNat}")
    for (name,accepted,input) in rows do
      let data := (toElements (M := idx) input).toArray
      let some z := ProductWitness.assertionAssignment? SP1Prime 1 ops.toFlat data
        | throw (IO.userError s!"could not generate intermediate signals for {name}")
      writeJson (dir / "inputs" / s!"{name}.json") (Json.mkObj (names.zip (data.toList.map fun f => toJson (toString f.val))))
      writeJson (dir / "witnesses" / s!"{name}.json") (toJson (z.map fun f => toString f.val))
      cases := cases.push (Json.mkObj [("id",toJson name),("accepted",toJson accepted)])
  writeJson (dir / "cases.json") (.arr cases)
  IO.println s!"Exported {cases.size} RAM change-point assignments on one {n}-input circuit."
  return 0
