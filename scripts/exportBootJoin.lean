import SP1Clean.Math.SP1Field
import SP1CleanTest.Alignment.Core.BootExecution
import ToClean.Air.TableSlots
import Clean.Backends.Circom.R1CS

/-! Export a verifier-owned branch and optional ADDI at their common successor PC.
Both the activity bit and final clock live in the private part of the assignment.
-/

open Lean Clean Backends.Circom Air.Flat SP1Clean Semantics FormalModel Soundness
open SP1CleanTest.Core.BootExecution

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

private def writeJson (path : System.FilePath) (value : Json) : IO Unit :=
  IO.FS.writeFile path (value.pretty ++ "\n")

def main (args : List String) : IO UInt32 := do
  let [out] := args | IO.eprintln "usage: exportBootJoin OUTPUT_DIRECTORY"; return 2
  let directory := System.FilePath.mk out
  -- Setup precedes execution and takes no witness.
  let some program := program? | throw (IO.userError "invalid public State wiring")
  let ops := program.operations names.length
  let privateCount := names.length - publicNames.length
  let r1cs ← IO.ofExcept (compileR1CS SP1Prime names.length names [] ops 1 (numPrvInputs := privateCount))
  let wasm ← IO.ofExcept (compileModule SP1Prime names.length names [] ops 1 (numPrvInputs := privateCount))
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
  IO.FS.createDirAll (directory / "inputs")
  IO.FS.writeFile (directory / "circuit.r1cs.json") (r1cs ++ "\n")
  IO.FS.writeBinFile (directory / "circuit.wasm") wasm
  writeJson (directory / "layout.json") (Json.mkObj [("inputNames", toJson names), ("publicInputNames", toJson publicNames)])
  for (label, cells, _) in cases do
    unless cells.size == names.length do throw (IO.userError s!"bad physical width in {label}")
    writeJson (directory / "inputs" / s!"{label}.json") (Json.mkObj (names.zip (cells.toList.map fun x => toJson (toString x.val))))
  writeJson (directory / "cases.json") (toJson (cases.map fun (label, _, ok) =>
    Json.mkObj [("id", toJson label), ("accepted", toJson ok)]))
  IO.println "Exported BEQ and BEQ/ADDI with identical public inputs at the join"
  return 0
