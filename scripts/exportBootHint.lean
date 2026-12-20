import SP1Clean.Math.SP1Field
import SP1Clean.Export.BootHintSource
import SP1Clean.Export.PrivateHintRead
import SP1CleanTest.Alignment.Core.BootExecution
import Clean.Backends.Circom.R1CS

/-! Run the private HINT_READ assertion on paired syscall headers and final-word rows from complete boot witnesses.
Setup sees only the bounds, the row variant and the public address layout. -/

open Lean Clean Backends.Circom Air.Flat SP1Clean Semantics FormalModel HostHintQueue
open SP1CleanTest.Core.BootExecution
private abbrev nodes := 2
private abbrev bytes := 8
private def chip := Soundness.HintReadCoverage.component (p := SP1Prime) true
private def headerChip := HostHintReadChip.component (p := SP1Prime)
private def publicNames := ["addr0", "addr1", "addr2"]
private def names := publicNames ++ (List.range nodes).map (fun i => s!"node{i}") ++
  (List.range nodes).flatMap (fun i => (List.range bytes).map (fun j => s!"n{i}_live{j}") ++
    (List.range bytes).map (fun j => s!"n{i}_byte{j}")) ++ (List.range chip.width).map (fun i => s!"row{i}") ++
    (List.range headerChip.width).map (fun i => s!"header{i}")

private structure Sample where
  address : Array SP1Field
  opening : PrivateSource.Input nodes bytes SP1Field
  row : Array SP1Field
  header : Array SP1Field

private def Sample.fields (s : Sample) : Array SP1Field :=
  s.address ++ (toElements (M := PrivateSource.Input nodes bytes) s.opening).toArray ++ s.row ++ s.header

/-- Change the guest's immediate HINT_READ length for the empty and aligned cases. -/
private def guest (length : Nat) (publicHints : List Bytes) : BootClaim :=
  let arg := BitVec.ofNat 32 (length * 2^20 + 0x593)
  {claim with image.rom := claim.image.rom.set 1 (claim.image.entry + 4, arg), publicInputs.hints := publicHints}

private def activeRow? (Payload : TypeMap) [ProvableType Payload] (name : String)
    (tables : List (Air.Flat.Table SP1Field)) : Option (Array SP1Field) :=
  match tables.find? (·.component.circuit.name == name) with
  | none => none
  | some t => t.table.find? fun a => (valueFromOffset (ProvablePair Payload field) 0 (.fromArray a t.data)).2 == 1

/-- Match the real selected row and its publication at the installed word-source slot. -/
private def fromWitness? (length : Nat) {c : BootClaim} (w : Export.BootExecution.Witness c) : Option Sample := do
  let x ← w.hintSource? nodes bytes 4
  guard (PrivateSource.hints x.1 == c.publicInputs.hints ++ w.hints)
  let cells ← activeRow? HintReadWordChip.Inputs chip.circuit.name w.rows.tables
  let header ← activeRow? HostHintReadChip.Inputs headerChip.circuit.name w.rows.tables
  let row := (valueFromOffset HintReadWordChip.RowInput 0 (.fromArray cells (.empty SP1Field))).1
  let wanted := toElements (row.step true).word
  guard (x.2.any fun e => e.2 != 0 && toElements e.1 == wanted)
  let loc := Address.ofNat (p := SP1Prime) (0x20000 + length / 8 * 8)
  guard (row.address == loc)
  return ⟨loc.toArray, x.1, cells, header⟩

private def sample? (length : Nat) (publicHints suffix : List Bytes) : Option Sample :=
  match Export.BootExecution.compile? (guest length publicHints) suffix with
  | some w => fromWitness? length w
  | none => none

private def writeJson (path : System.FilePath) (v : Json) : IO Unit := IO.FS.writeFile path (v.pretty ++ "\n")

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: exportBootHint OUTPUT_DIRECTORY"; return 2
  let dir := System.FilePath.mk out
  let W := Export.PrivateHintRead.finalWidth nodes bytes
  unless W == names.length && chip.operations.lookups.isEmpty && headerChip.operations.lookups.isEmpty do throw (IO.userError "wrong physical layout")
  let a := Export.PrivateHintRead.finalCall nodes bytes
  let ops := (a.main (varFromOffset (fields W) 0)).operations W
  let privateCount := W - publicNames.length
  let r1cs ← IO.ofExcept (compileR1CS SP1Prime W names [] ops 1 (numPrvInputs := privateCount))
  let wasm ← IO.ofExcept (compileModule SP1Prime W names [] ops 1 (numPrvInputs := privateCount))
  let some zero := sample? 1 [] [[0]] | throw (IO.userError "missing zero HINT_READ")
  let some one := sample? 1 [] [[1]] | throw (IO.userError "missing nonzero HINT_READ")
  let some unread := sample? 1 [[1]] [[7,8]] | throw (IO.userError "missing public prefix and unread suffix")
  let some empty := sample? 0 [] [[]] | throw (IO.userError "missing empty-buffer transfer")
  let some aligned := sample? 8 [] [[1,0,0,0,0,0,0,0]] | throw (IO.userError "missing aligned final padding")
  unless zero.address == one.address && one.address == unread.address && zero.row != one.row do
    throw (IO.userError "expected different native writes at one public address")
  let withQueue (s q : Sample) := {s with opening := q.opening}
  let withBuffer (s : Sample) (buf : Gadgets.ByteBuffer.Input bytes SP1Field) : Sample :=
    {s with opening := (s.opening.1,s.opening.2.set 0 buf)}
  let first := one.opening.2[0]
  let cases := [("zero",zero.fields,true), ("one",one.fields,true), ("unread",unread.fields,true),
    ("empty",empty.fields,true), ("aligned-final",aligned.fields,true),
    ("empty-for-zero",(withQueue zero empty).fields,false), ("zero-for-empty",(withQueue empty zero).fields,false),
    ("wrong-header-value",({zero with header := one.header}).fields,false),
    ("inactive-header",({one with header := one.header.set! (size HostHintReadChip.Inputs) 0}).fields,false),
    ("wrong-byte",(withQueue one zero).fields,false), ("wrong-pointer",(withQueue unread one).fields,false),
    ("wrong-final",(withQueue one aligned).fields,false), ("wrong-index",(withQueue aligned empty).fields,false),
    ("missing-node",({empty with opening := PrivateSource.pack nodes bytes []}).fields,false),
    ("non-byte",(withBuffer one (first.1,first.2.set 0 256)).fields,false),
    ("mask-hole",(withBuffer one (first.1.set 2 1,first.2)).fields,false),
    ("dirty-padding",(withBuffer one (first.1,first.2.set 7 1)).fields,false),
    ("inactive",({one with row := one.row.set! (size HintReadWordChip.Inputs) 0}).fields,false),
    ("wrong-address",({one with address := one.address.set! 0 8}).fields,false)]
  IO.FS.createDirAll (dir / "inputs")
  IO.FS.writeFile (dir / "circuit.r1cs.json") (r1cs ++ "\n")
  IO.FS.writeBinFile (dir / "circuit.wasm") wasm
  writeJson (dir / "layout.json") (Json.mkObj [("inputNames",toJson names),("publicInputNames",toJson publicNames)])
  for (label, cells, _) in cases do
    unless cells.size == W do throw (IO.userError s!"wrong physical row width in {label}")
    writeJson (dir / "inputs" / s!"{label}.json") (Json.mkObj (names.zip (cells.toList.map fun f => toJson (toString f.val))))
  writeJson (dir / "cases.json") (toJson (cases.map fun (label, _, ok) => Json.mkObj [("id",toJson label),("accepted",toJson ok)]))
  IO.println "Exported paired private HINT_READ headers and final transfers at two node slots and eight byte slots per buffer"
  return 0
