module

import SP1Clean.Export.BootHintSource
import SP1Clean.Export.PrivateHintRead
import SP1Clean.Math.SP1Field
import SP1CleanTest.Alignment.Core.BootExecution
import ToClean.Air.TableSlots
import Clean.Backends.Circom.R1CS
import Lean.Data.Json

/-! # Compile and export the boot fixtures

Each case comes from a native trace or a targeted mutation. The same physical
input order drives Clean's R1CS and WASM compilers and the named JSON assignment.
-/

open Lean Clean Backends.Circom SP1Clean SP1CleanTest.Core.BootExecution

private structure Layout where
  names : List String
  publicNames : List String

private def Layout.compile (layout : Layout) (ops : List (Operation SP1Field)) :
    Except String (String × ByteArray) := do
  let names := layout.names
  let n := layout.publicNames.length
  unless names.take n == layout.publicNames do throw "expected a public prefix"
  let plan ← prepareCircuitPlan "bootFixtures" SP1Prime names.length names [] ops 1
    (numPrvInputs := names.length - n)
  let constraints ← compileConstraintsFromPlan plan
  let wasm ← compileModuleFromPlan names plan constraints.wireToLabel
  return (constraints.toJson, wasm)

private def writeJson (path : System.FilePath) (value : Json) : IO Unit :=
  IO.FS.writeFile path (value.pretty ++ "\n")

private def Layout.write (layout : Layout) (dir : System.FilePath) (compiled : String × ByteArray)
    (cases : List (String × Array SP1Field × Bool)) : IO Unit := do
  IO.FS.createDirAll (dir / "inputs")
  IO.FS.writeFile (dir / "circuit.r1cs.json") (compiled.1 ++ "\n")
  IO.FS.writeBinFile (dir / "circuit.wasm") compiled.2
  writeJson (dir / "layout.json") (Json.mkObj [
    ("inputNames", toJson layout.names), ("publicInputNames", toJson layout.publicNames)])
  for (label, cells, _) in cases do
    unless cells.size == layout.names.length do throw (IO.userError s!"wrong physical row width in {label}")
    let values := cells.toList.map fun x => toJson (toString x.val)
    writeJson (dir / "inputs" / s!"{label}.json") (Json.mkObj (layout.names.zip values))
  writeJson (dir / "cases.json") (toJson (cases.map fun (label, _, ok) =>
    Json.mkObj [("id", toJson label), ("accepted", toJson ok)]))

namespace Branch

-- The interpreter supplies the public source and target State messages independently.
private def publicNames : List String :=
  ["source", "target"].flatMap fun endpoint =>
    ["clkHigh", "clkLow", "pc0", "pc1", "pc2"].map fun limb => endpoint ++ "_" ++ limb

private def artifacts (r : BranchRow) (layout : Layout) : Except String (String × ByteArray) := do
  let some program := r.transition? | throw "could not wire the BEQ State channel"
  let width := publicNames.length + r.component.width
  unless width == layout.names.length do throw "incorrect branch signal layout"
  layout.compile (program.operations width)

private def sample (hint : BitVec 8) : Option (BranchRow × Array (ZMod SP1Prime)) :=
  match compiledBranch? hint, branchEndpoints? hint with
  | some row, some header => some (row, header)
  | _, _ => none

private def generate (dir : System.FilePath) : IO Unit := do
  let some (taken, jump) := sample 0 | throw (IO.userError "missing taken BEQ")
  let some (untaken, fallThrough) := sample 1 | throw (IO.userError "missing untaken BEQ")
  let some (other, otherHeader) := sample 2 | throw (IO.userError "missing second untaken BEQ")
  let names := publicNames ++ (List.range taken.component.width).map fun i => s!"cell{i}"
  let layout := Layout.mk names publicNames
  let compiled ← IO.ofExcept (artifacts taken layout)
  for row in [untaken, other] do
    unless compiled == (← IO.ofExcept (artifacts row layout)) do
      throw (IO.userError "branch inputs changed the compiled artifacts")
  unless jump != fallThrough && otherHeader == fallThrough && untaken.cells != other.cells do
    throw (IO.userError "expected two distinct private rows at the same fall-through boundary")
  let cases := [("taken", jump, taken.cells, true), ("untaken", fallThrough, untaken.cells, true),
    ("untaken-other", otherHeader, other.cells, true), ("taken-forged", jump, taken.forged, false),
    ("untaken-forged", fallThrough, untaken.forged, false), ("wrong-target", fallThrough, taken.cells, false),
    ("wrong-source", jump.set! 1 (jump[1]! + 8), taken.cells, false)]
  let inputs ← cases.mapM fun (label, header, cells, ok) => do
    unless header.size == publicNames.length do throw (IO.userError s!"wrong public width in {label}")
    return (label, header ++ cells, ok)
  layout.write dir compiled inputs

end Branch

namespace Join

open Air.Flat Semantics FormalModel Soundness

-- Both the activity bit and final clock are private at the common successor PC.
private def branch := (supportedChipFor (p := SP1Prime) .branch).table
private def addi := (supportedChipFor (p := SP1Prime) .addi).table
private def publicNames := ["start_hi", "start_lo", "start_pc0", "start_pc1", "start_pc2", "join_pc0", "join_pc1", "join_pc2"]
private def names := publicNames ++ ["join_hi", "join_lo"] ++
  (List.range branch.width).map (fun i => s!"branch{i}") ++ ["addi_occupied"] ++
  (List.range addi.width).map (fun i => s!"addi{i}")

private def program? : Option (Circuit SP1Field Unit) := do
  guard (branch.operations.lookups.isEmpty && addi.operations.lookups.isEmpty)
  let source := varFromOffset Channels.StateMsg 0
  let reg (i : Nat) : Expression SP1Field := .var ⟨i⟩
  let joined : Var Channels.StateMsg SP1Field := ⟨reg 8, reg 9, reg 5, reg 6, reg 7⟩
  let bc := varFromOffset (fields branch.width) 10
  let k := 10 + branch.width
  let active := reg k
  let ac := varFromOffset (fields addi.width) (k + 1)
  let ch := Channels.stateChannel (p := SP1Prime)
  let uses := [(ch.pushed source).toRaw, (ch.pulled joined).toRaw] ++ ChannelWiring.row branch.operations bc ++
    TableSlots.ledger addi.operations (active, ac)
  let balance ← ChannelWiring.forChannel? names.length ch.toRaw uses
  return do
    Circuit.assertZero ((varFromOffset BranchChip.Inputs 10).isBeq - 1)
    assertion (RowConstraints.assertions branch.width branch.operations.constraints) bc
    assertion (TableSlots.block addi.width 1 addi.operations.constraints) (#v[active], #v[ac])
    Circuit.assertZero (active * ((varFromOffset AddiChip.Inputs (k + 1)).is_real - 1))
    assertion balance (varFromOffset (fields names.length) 0)

private def stateCells (s : ExecutionSnapshot) : Array SP1Field :=
  (toElements ((TraceGen.StateRecord.canonical s.clock s.pc.toNat).toMessage (p := SP1Prime))).toArray

/-- Find the row by its actual State pull in the original complete table, independently
of the fixture's circuit and the order of active rows in the native shard. -/
private def findRow? (tables : List (Air.Flat.Table SP1Field)) (c : Component SP1Field) (state : Array SP1Field) : Option (Array SP1Field) :=
  match tables.find? (·.component.circuit.name == c.circuit.name) with
  | none => none
  | some t =>
    let ch := (Channels.stateChannel (p := SP1Prime)).toRaw
    let pulls := t.component.operations.interactions.filter fun i => i.channel.name == ch.name && i.direction == .pull
    t.table.find? fun cells => pulls.any fun i =>
      let occurrence := i.eval (.fromArray cells t.data)
      occurrence.mult == 1 && occurrence.msg == state

private structure Sample where
  header : Array SP1Field
  clock : Array SP1Field
  branchRow : Array SP1Field
  addiRow : Option (Array SP1Field)

private def ofWitness? (hint : BitVec 8) (w : Export.BootExecution.Witness claim) : Option Sample := do
  let step := ExecutionSnapshot.nextEvent? (Shard.policy SP1Prime claim.image) claim.image.program
  let mut s := claim.boot [[hint]]
  for _ in [:5] do s := (← step s).2
  guard (s.pc == claim.image.entry + 20)
  let (.ordinary, mid) ← step s | none
  let bc ← findRow? w.rows.tables branch (stateCells s)
  let joinPC := claim.image.entry + 28
  let (joined, ac) : ExecutionSnapshot × Option (Array SP1Field) ← if mid.pc == joinPC then pure (mid, none) else do
    guard (mid.pc == claim.image.entry + 24)
    let (.ordinary, joined) ← step mid | none
    pure (joined, some (← findRow? w.rows.tables addi (stateCells mid)))
  guard (joined.pc == joinPC)
  let endCells := stateCells joined
  return ⟨stateCells s ++ endCells.extract 2 5, endCells.extract 0 2, bc, ac⟩

private def sample? (hint : BitVec 8) : Option Sample :=
  match Export.BootExecution.compile? claim [[hint]] with
  | some w => ofWitness? hint w
  | none => none

private def generate (dir : System.FilePath) : IO Unit := do
  -- Setup precedes execution and takes no witness.
  let some program := program? | throw (IO.userError "invalid public State wiring")
  let ops := program.operations names.length
  let layout := Layout.mk names publicNames
  let compiled ← IO.ofExcept (layout.compile ops)
  let some jump := sample? 0 | throw (IO.userError "missing taken path")
  let some fall := sample? 1 | throw (IO.userError "missing fall-through path")
  let some real := fall.addiRow | throw (IO.userError "missing ADDI row")
  unless jump.addiRow.isNone && jump.header == fall.header && jump.clock != fall.clock do
    throw (IO.userError "expected different execution lengths at a common public join")
  let fill := Array.replicate addi.width 0
  let make (s : Sample) (active : SP1Field) (cells : Array SP1Field) := s.header ++ s.clock ++ s.branchRow ++ #[active] ++ cells
  let cases := [("taken", make jump 0 fill, true), ("fall-through", make fall 1 real, true),
    ("unused-real-row", make jump 0 real, true), ("missing-addi", make fall 0 real, false),
    ("extra-addi", make jump 1 real, false), ("nonboolean", make fall 2 real, false),
    ("wrong-clock", make {fall with clock := jump.clock} 1 real, false),
    ("wrong-join", make {jump with header := jump.header.set! 5 (jump.header[5]! + 4)} 0 fill, false)]
  layout.write dir compiled cases

end Join

namespace Hint

open Air.Flat Semantics FormalModel HostHintQueue

-- Setup sees the bounds, the row variant and the public address layout.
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

private def generate (dir : System.FilePath) : IO Unit := do
  let W := Export.PrivateHintRead.finalWidth nodes bytes
  unless W == names.length && chip.operations.lookups.isEmpty && headerChip.operations.lookups.isEmpty do throw (IO.userError "wrong physical layout")
  let a := Export.PrivateHintRead.finalCall nodes bytes
  let ops := (a.main (varFromOffset (fields W) 0)).operations W
  let layout := Layout.mk names publicNames
  let compiled ← IO.ofExcept (layout.compile ops)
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
  layout.write dir compiled cases

end Hint

/-- Generate the three independent boot fixtures in sibling directories. -/
public def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: bootFixtures OUTPUT_DIRECTORY"; return 2
  let dir := System.FilePath.mk out
  Branch.generate (dir / "boot-branch-r1cs")
  Join.generate (dir / "boot-join-r1cs")
  Hint.generate (dir / "boot-hint-r1cs")
  IO.println "Exported branch, join and HINT_READ fixtures"
  return 0
