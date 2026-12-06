import SP1Clean.Native.Operations.PrivateHintSuffix
import ToClean.Backends.Circom.PrivateInputs

/-! Export a single suffix-provider circuit for private queues and their weighted receipts. -/

open Lean Circuit Air.Flat Backends.Circom SP1Clean Semantics Semantics.HintQueue HostHintQueue PrivateSource
private abbrev Fp := ZMod SP1Prime
private abbrev nodes := 3
private abbrev bytes := 4
private abbrev count := 4
private abbrev Ports := ProvableVector (ProvablePair HintNodeOccupancy.Receipt field) count
private abbrev Input := ProvablePair (Suffix.State nodes bytes) Ports

private def entry (pointer nodes bytes : Nat) (weight : Fp) : HintNodeOccupancy.Receipt Fp × Fp :=
  (⟨Address.ofNat pointer,⟨Address.ofNat nodes,Address.ofNat bytes⟩⟩,weight)

private def sample (xs : List Bytes) (ports : Ports Fp) : Input Fp :=
  ((pack nodes bytes xs,Suffix.packTotals nodes xs),ports)

private def cases : List (String × Input Fp × Bool) := Id.run do
  let root := entry 0 0 0 1
  let junk := entry 235 9 99 0
  let xs : List Bytes := [[],[7,8],[9]]
  let full := sample xs #v[entry 2 2 3 4,entry 3 3 3 1,entry 2 2 3 (-4),root]
  let oneByte := sample [[0]] #v[entry 1 1 1 1,root,junk,junk]
  let onlyEmpty := sample [[]] #v[entry 1 1 0 1,root,junk,junk]
  let vacantData := (oneByte.1.1.1,oneByte.1.1.2.set 1 (Gadgets.ByteBuffer.pack bytes [88,77]))
  let changeTotal (x : Input Fp) (i : Fin nodes) (total : Vector Fp 3) : Input Fp :=
    ((x.1.1,x.1.2.set i.val total),x.2)
  return [("root-only", sample [] #v[root,root,junk,junk], true), ("one-empty-buffer",onlyEmpty,true),
    ("one-zero-byte",oneByte,true), ("repeated-and-negative",full,true),
    ("vacant-data",((vacantData,oneByte.1.2),oneByte.2),true),
    ("vacant-data-counted",((vacantData,#v[Address.ofNat 1,Address.ofNat 3,Address.ofNat 3]),oneByte.2),false),
    ("changed-unqueried-prefix",changeTotal full 0 (Address.ofNat 0),false),
    ("changed-vacant-prefix",changeTotal oneByte 2 (Address.ofNat 0),false),
    ("out-of-range-limb",changeTotal oneByte 1 #v[65537,0,0],false),
    ("forged-root",(full.1,full.2.set 3 (entry 0 0 1 1)),false),
    ("wrong-node-count",(full.1,full.2.set 1 (entry 3 2 3 1)),false),
    ("wrong-byte-count",(full.1,full.2.set 0 (entry 2 2 2 4)),false),
    ("funded-vacant-pointer",(oneByte.1,oneByte.2.set 2 (entry 2 2 1 (-1))),false),
    ("empty-for-zero-byte",(onlyEmpty.1,oneByte.2),false)]

private def writeJson (path : System.FilePath) (v : Json) : IO Unit := IO.FS.writeFile path (v.pretty ++ "\n")

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: exportHintSuffix OUTPUT_DIRECTORY"; return 2
  let dir := System.FilePath.mk out
  let w := size Input
  let names := (List.range w).map fun i => s!"field{i}"
  let ops := ((Suffix.publications nodes bytes count).main (varFromOffset Input 0)).operations w
  let r1cs ← IO.ofExcept (compileR1CSWithPrivateInputs SP1Prime 0 w names [] ops 1)
  let wasm ← IO.ofExcept (compileModule SP1Prime w names [] ops 1)
  IO.FS.createDirAll (dir / "inputs")
  IO.FS.writeFile (dir / "circuit.r1cs.json") (r1cs ++ "\n")
  IO.FS.writeBinFile (dir / "circuit.wasm") wasm
  writeJson (dir / "layout.json") (Json.mkObj [("inputNames",toJson names),("publicInputNames",Json.arr #[])])
  for (label,x,_) in cases do
    let fields := (toElements (M := Input) x).toList.map fun f => toJson (toString f.val)
    writeJson (dir / "inputs" / s!"{label}.json") (Json.mkObj (names.zip fields))
  writeJson (dir / "cases.json") (toJson (cases.map fun (label,_,ok) => Json.mkObj [("id",toJson label),("accepted",toJson ok)]))
  IO.println s!"Exported {cases.length} suffix assignments on one {w}-input circuit."
  return 0
