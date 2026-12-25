import SP1Clean.Math.SP1Field
import SP1CleanTest.Alignment.Core.BootExecution
import Clean.Backends.Circom.R1CS
import ToClean.Backends.Circom.ProductWitness

/-! Export all three private hint providers on one circuit, including the original physical
publications from both complete executions of the branching guest. -/

open Lean Clean Circuit Air.Flat Backends.Circom SP1Clean Semantics Semantics.HintQueue HostHintQueue PrivateSource
private abbrev nodes := 3
private abbrev bytes := 8
private abbrev capacity := Export.BootExecution.hintCapacity nodes bytes 4
private abbrev Input := Providers.Opening capacity
private abbrev Ports := StaticTable.Ports HintNodeOccupancy.Receipt capacity.suffixPorts

private def entry (pointer nodes bytes : Nat) (weight : SP1Field) : HintNodeOccupancy.Receipt SP1Field × SP1Field :=
  (⟨Address.ofNat pointer,⟨Address.ofNat nodes,Address.ofNat bytes⟩⟩,weight)

private def sample (xs : List Bytes) (ports : Ports SP1Field) : Input SP1Field :=
  ⟨(pack nodes bytes xs,Suffix.packTotals nodes xs),Vector.replicate _ (0,0),Vector.replicate _ (0,0),ports⟩

private def boot (hs : List Bytes) : Option (Input SP1Field) :=
  let claim := SP1CleanTest.Core.BootExecution.claim
  match Export.BootExecution.compileOpened? claim hs with
  | none => none
  | some w => some (w.toHintOpening nodes bytes 4).source

private def cases (zero one : Input SP1Field) : List (String × Input SP1Field × Bool) := Id.run do
  let root := entry 0 0 0 1
  let junk := entry 235 9 99 0
  let full := sample [[],[7,8],[9]] #v[entry 2 2 3 4,entry 3 3 3 1,entry 2 2 3 (-4),root]
  let oneByte := sample [[0]] #v[entry 1 1 1 1,root,junk,junk]
  let onlyEmpty := sample [[]] #v[entry 1 1 0 1,root,junk,junk]
  let vacantData := (oneByte.fifo.1.1,oneByte.fifo.1.2.set 1 (Gadgets.ByteBuffer.pack bytes [88,77]))
  let changeTotal (x : Input SP1Field) (i : Fin nodes) (total : Vector SP1Field 3) : Input SP1Field :=
    {x with fifo := (x.fifo.1,x.fifo.2.set i.val total)}
  let node := zero.nodes[0]
  let funded := {zero with
    nodes := (zero.nodes.set 0 (node.1,node.2+1)).set 1 (node.1,-1)
    suffixes := (zero.suffixes.set 2 (root.1,1)).set 3 (root.1,-1)}
  return [("boot-zero",zero,true), ("boot-one",one,true), ("redistributed-boot",funded,true),
    ("other-branch-words",{zero with words := one.words},false),
    ("other-branch-fifo",{one with fifo := zero.fifo},false),
    ("empty-node-with-one-byte",{oneByte with nodes := oneByte.nodes.set 0 ({node.1 with length := 0},1)},false),
    ("root-only",sample [] #v[root,root,junk,junk],true), ("one-empty-buffer",onlyEmpty,true),
    ("one-zero-byte",oneByte,true), ("repeated-and-negative",full,true),
    ("vacant-data",{oneByte with fifo := (vacantData,oneByte.fifo.2)},true),
    ("vacant-data-counted",{oneByte with fifo := (vacantData,#v[Address.ofNat 1,Address.ofNat 3,Address.ofNat 3])},false),
    ("changed-unqueried-prefix",changeTotal full 0 (Address.ofNat 0),false),
    ("changed-vacant-prefix",changeTotal oneByte 2 (Address.ofNat 0),false),
    ("out-of-range-limb",changeTotal oneByte 1 #v[65537,0,0],false),
    ("forged-root",{full with suffixes := full.suffixes.set 3 (entry 0 0 1 1)},false),
    ("wrong-node-count",{full with suffixes := full.suffixes.set 1 (entry 3 2 3 1)},false),
    ("wrong-byte-count",{full with suffixes := full.suffixes.set 0 (entry 2 2 2 4)},false),
    ("funded-vacant-pointer",{oneByte with suffixes := oneByte.suffixes.set 2 (entry 2 2 1 (-1))},false),
    ("empty-for-zero-byte",{onlyEmpty with suffixes := oneByte.suffixes},false)]

private def writeJson (path : System.FilePath) (v : Json) : IO Unit := IO.FS.writeFile path (v.pretty ++ "\n")

private def prefixCases : List (String × Input SP1Field × Bool) := Id.run do
  let checked (xs : List Bytes) := sample xs (Vector.replicate _ (entry 0 0 0 1))
  return [("exact",checked [[0],[7,8]],true), ("unread",checked [[0],[7,8],[9]],true),
    ("unread-empty",checked [[0],[7,8],[]],true), ("missing-buffer",checked [[0]],false),
    ("wrong-order",checked [[7,8],[0]],false), ("changed-byte",checked [[0],[7,9]],false),
    ("length-before-padding",checked [[0],[7,8,0]],false), ("empty-for-zero",checked [[],[7,8]],false),
    ("public-after-private",checked [[9],[0],[7,8]],false)]

private def budgetCases : List (String × Input SP1Field × Bool) := Id.run do
  let checked (xs : List Bytes) := sample xs (Vector.replicate _ (entry 0 0 0 1))
  let one := checked [[0]]
  let unused := one.fifo.1.2.set 1 (Gadgets.ByteBuffer.pack bytes [1,2,3,4])
  return [("empty",checked [],true), ("one-empty",checked [[]],true),
    ("two-empty",checked [[],[]],true), ("one-byte",one,true),
    ("vacant-bytes",{one with fifo := ((one.fifo.1.1,unused),one.fifo.2)},true),
    ("third-empty",checked [[],[],[]],false), ("empty-plus-byte",checked [[],[0]],false),
    ("two-bytes",checked [[0,0]],false), ("forged-total",{one with fifo := (one.fifo.1,
      one.fifo.2.set 2 (Address.ofNat 0))},false)]

private def exportCases (dir : System.FilePath) (ps : List Bytes) (examples : List (String × Input SP1Field × Bool))
    (limit : Fin (2^48) := Providers.nativeBudget) : IO Unit := do
  let w := size Input
  let names := (List.range w).map fun i => s!"field{i}"
  let assertion := Providers.bootCircuit capacity ps limit
  let ops := (assertion.main (varFromOffset Input 0)).operations w
  let r1cs ← IO.ofExcept (compileR1CS SP1Prime w names [] ops 1 (numPrvInputs := w))
  let wasm ← IO.ofExcept (compileModule SP1Prime w names [] ops 1 (numPrvInputs := w))
  IO.FS.createDirAll (dir / "inputs")
  IO.FS.createDirAll (dir / "witnesses")
  IO.FS.writeFile (dir / "circuit.r1cs.json") (r1cs ++ "\n")
  IO.FS.writeBinFile (dir / "circuit.wasm") wasm
  writeJson (dir / "layout.json") (Json.mkObj [("inputNames",toJson names),("publicInputNames",Json.arr #[])])
  for (label,x,accepted) in examples do
    unless decide (assertion.Spec x) == accepted do throw (IO.userError s!"unexpected native verdict for {label}")
    let fields := (toElements (M := Input) x).toArray
    writeJson (dir / "inputs" / s!"{label}.json") (Json.mkObj (names.zip (fields.toList.map fun f => toJson (toString f.val))))
    let some z := ProductWitness.assertionAssignment? SP1Prime 1 ops.toFlat fields (numPrvInputs := w)
      | throw (IO.userError s!"invalid intermediate in {label}")
    writeJson (dir / "witnesses" / s!"{label}.json") (toJson (z.map fun f => toString f.val))
  writeJson (dir / "cases.json") (toJson (examples.map fun (label,_,ok) => Json.mkObj [("id",toJson label),("accepted",toJson ok)]))
  IO.println s!"Exported {examples.length} assignments for {ps.length} public buffers on one {w}-input circuit."

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: exportHintProviders OUTPUT_DIRECTORY"; return 2
  let dir := System.FilePath.mk out
  let some zero := boot [[0]] | throw (IO.userError "missing zero-hint boot")
  let some one := boot [[1]] | throw (IO.userError "missing nonzero-hint boot")
  exportCases dir [] (cases zero one)
  exportCases (dir / "public-prefix") [[0],[7,8]] prefixCases
  exportCases (dir / "oversized-prefix") [List.replicate (bytes+1) 0] [("overflow",zero,false)]
  exportCases (dir / "two-unit-budget") [] budgetCases 2
  return 0
