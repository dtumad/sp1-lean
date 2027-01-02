module

import ToClean.Air.FiniteMembership
import ToClean.Circuit.StaticTable
import ToClean.Air.BalanceScan
import SP1Clean.Circuits.Gadgets.IsZero
import SP1Clean.Circuits.Gadgets.IsZeroWord
import SP1Clean.Native.Operations.WordRangeCheck
import Clean.Backends.Circom.R1CS
import CompPoly.Fields.BN254.Basic
import Lean.Data.Json

/-! # Native standalone backend conformance exporter

The zero adapters witness the existing populate IR and invoke the public assertion with
gate one. Range checking, the fixed-size channel ledger and the finite lookup invoke their
public circuits directly. The harness exports all constraints for independent witness comparison.
-/

namespace BackendGadgets

open Clean Circuit SP1Clean Backends.Circom Lean

abbrev prime := BN254.scalarFieldSize
abbrev F := ZMod prime

instance : Fact prime.Prime := ⟨BN254.ScalarField_is_prime⟩
instance : Fact (2 ^ 17 < prime) := ⟨by decide⟩

def zeroProgram : Circuit F Unit := do
  let a : Expression F := .var ⟨0⟩
  let cols : Var Circuits.Types.IsZeroOperation F ← witness (IsZeroOperation.populateFE (.expr a))
  assertion IsZeroOperation.circuit ⟨a, cols, 1⟩

def wordZeroProgram : Circuit F Unit := do
  let a : Var Word F := varFromOffset Word 0
  let cols : Var Circuits.Types.IsZeroWordOperation F ← witness (IsZeroWordOperation.populateFE (a.map FExpr.expr))
  assertion IsZeroWordOperation.circuit ⟨a, cols, 1⟩

def rangeProgram : Circuit F Unit :=
  assertion WordRangeCheck.circuit (varFromOffset Word 0)

structure Sample where
  name : String
  inputs : List Nat
  accepted : Bool := true

structure Mutation where
  name : String
  cell : Nat
  value : Nat
  accepted : Bool

structure Gadget where
  name : String
  program : Circuit F Unit
  inputNames : List String
  cellNames : List String
  outputs : List Nat
  samples : List Sample
  mutations : Sample → List Mutation

def scalarSamples : List Sample :=
  [⟨"zero", [0], true⟩, ⟨"one", [1], true⟩, ⟨"two", [2], true⟩,
   ⟨"field-minus-one", [prime - 1], true⟩, ⟨"field-minus-two", [prime - 2], true⟩,
   ⟨"above-u64", [2 ^ 64], true⟩, ⟨"above-u128", [2 ^ 128], true⟩]

def wordSamples : List Sample :=
  [⟨"zero", [0, 0, 0, 0], true⟩, ⟨"all-field-max", List.replicate 4 (prime - 1), true⟩] ++
  (List.range 4).flatMap fun i =>
    [⟨s!"limb-{i}-one", (List.replicate 4 0).set i 1, true⟩,
     ⟨s!"limb-{i}-field-max", (List.replicate 4 0).set i (prime - 1), true⟩]

def rangeSamples : List Sample :=
  [⟨"zero", [0, 0, 0, 0], true⟩, ⟨"max-u16", List.replicate 4 65535, true⟩,
   ⟨"mixed", [1, 256, 32768, 65535], true⟩,
   ⟨"above-u64", [2 ^ 64, 0, 0, 0], false⟩] ++
  (List.range 4).flatMap fun i =>
    [⟨s!"limb-{i}-overflow", (List.replicate 4 0).set i 65536, false⟩,
     ⟨s!"limb-{i}-field-max", (List.replicate 4 0).set i (prime - 1), false⟩]

private def logUpInputs : List String :=
  ["msg0a", "msg0b", "msg1a", "msg1b", "msg2a", "msg2b", "weight0", "weight1", "weight2"]

private def logUpLedger : Gadget where
  name := "channel-balance"
  program := assertion (Air.Flat.LogUpCircuit.circuit 2 3) (varFromOffset (Air.Flat.LogUpCircuit.Input 2 3) 0)
  inputNames := logUpInputs
  cellNames := logUpInputs ++ (List.range 3).flatMap fun i => (List.range 3).flatMap fun j =>
    (List.range 2).flatMap fun k => [s!"eq{i}.{j}.{k}.inverse", s!"eq{i}.{j}.{k}.zero"]
  outputs := []
  samples := [⟨"cancel-padded", [7, 8, 7, 8, 99, 71, 4, prime - 4, 0], true⟩,
    ⟨"three-equal", [7, 8, 7, 8, 7, 8, 4, 5, prime - 9], true⟩,
    ⟨"all-inactive", [1, 2, 3, 4, 5, 6, 0, 0, 0], true⟩,
    ⟨"wrong-weight", [7, 8, 7, 8, 99, 71, 4, prime - 3, 0], false⟩,
    ⟨"different-message", [7, 8, 7, 9, 99, 71, 4, prime - 4, 0], false⟩]
  mutations := fun sample => if sample.name == "cancel-padded" then
    [⟨"activate-padding", 8, 1, false⟩, ⟨"forge-equality-bit", 10, 0, false⟩] else []

private def scanSample (name : String) (r : Vector F 3) (x : Air.Flat.LogUpCircuit.Input 2 3 F)
    (accepted : Bool) : Sample :=
  let t := Air.Flat.LogUpCircuit.Fingerprint.prefixes x (fun i => r[i])
  let values := toElements (M := Air.Flat.LogUpCircuit.Fingerprint.ScanInput 2 3) (r, x, t)
  ⟨name, values.toList.map ZMod.val, accepted⟩

private def channelScan : Gadget :=
  let names := ["pole", "coeff0", "coeff1"] ++ logUpInputs ++
    (List.range 4).flatMap fun i => [s!"prefix{i}.numerator", s!"prefix{i}.denominator"]
  let balanced : Air.Flat.LogUpCircuit.Input 2 3 F := (#v[#v[7, 8], #v[7, 8], #v[99, 71]], #v[4, -4, 0])
  let different : Air.Flat.LogUpCircuit.Input 2 3 F := (balanced.1.set 1 #v[7, 9], balanced.2)
  { name := "channel-scan"
    program := assertion (Air.Flat.LogUpCircuit.Fingerprint.circuit 2 3)
      (varFromOffset (Air.Flat.LogUpCircuit.Fingerprint.ScanInput 2 3) 0)
    inputNames := names
    cellNames := names
    outputs := []
    samples := [scanSample "cancel-padded" #v[1, 0, 1] balanced true,
      scanSample "balanced-at-pole" #v[7, 1, 0] balanced true,
      scanSample "changed-coordinate" #v[1, 0, 1] different false,
      scanSample "challenge-collision" #v[0, 1, 0] different true,
      scanSample "wrong-weight" #v[1, 0, 1] (balanced.1, #v[4, -3, 0]) false]
    mutations := fun s => if s.name == "cancel-padded" then
      [⟨"forged-initial-denominator", 13, 0, false⟩, ⟨"forged-prefix-numerator", 14, 0, false⟩,
       ⟨"forged-prefix-denominator", 15, 0, false⟩, ⟨"forged-final-numerator", 18, 1, false⟩]
      else [] }

private def fixedTable : StaticTable F (fields 2) :=
  StaticTable.ofRows "pair-membership" [#v[7, 8], #v[7, 8], #v[9, 11]]

private def finiteLookup : Gadget where
  name := "finite-lookup"
  program := assertion (Air.Flat.FiniteLookup.installed (.ofStatic fixedTable))
    (varFromOffset (fields 2) 0)
  inputNames := ["first", "second"]
  cellNames := ["first", "second"] ++ (List.range 3).flatMap fun i =>
    (List.range 2).flatMap fun j => [s!"eq{i}.{j}.inverse", s!"eq{i}.{j}.zero"]
  outputs := []
  samples := [⟨"duplicate-hit", [7, 8], true⟩, ⟨"last-hit", [9, 11], true⟩,
    ⟨"mixed-coordinates", [7, 11], false⟩, ⟨"absent", [1, 2], false⟩]
  mutations := fun sample => if sample.name == "duplicate-hit" then
    [⟨"forge-match-bit", 3, 0, false⟩] else []

def gadgets : List Gadget := [
  { name := "is-zero", program := zeroProgram, inputNames := ["a"],
    cellNames := ["a", "inverse", "result"], outputs := [2], samples := scalarSamples,
    mutations := fun sample =>
      if sample.name == "zero" then
        [⟨"zero-inverse-is-free", 1, 7, true⟩, ⟨"corrupt-zero-result", 2, 0, false⟩]
      else if sample.name == "one" then
        [⟨"corrupt-nonzero-inverse", 1, 0, false⟩, ⟨"corrupt-nonzero-result", 2, 1, false⟩]
      else [] },
  { name := "is-zero-word", program := wordZeroProgram,
    inputNames := (List.range 4).map (fun i => s!"limb{i}"),
    cellNames := ((List.range 4).map (fun i => s!"limb{i}")) ++
      ((List.range 4).flatMap (fun i => [s!"limb{i}.inverse", s!"limb{i}.result"])) ++
      ["first_half", "second_half", "result"], outputs := [14], samples := wordSamples,
    mutations := fun sample =>
      if sample.name == "zero" then
        ((List.range 4).map (fun i => ⟨s!"zero-limb-{i}-inverse-is-free", 4 + 2 * i, 7, true⟩)) ++
        [⟨"corrupt-word-result", 14, 0, false⟩, ⟨"corrupt-limb-result", 5, 0, false⟩,
         ⟨"corrupt-half-result", 12, 0, false⟩]
      else if sample.name == "all-field-max" then
        (List.range 4).map fun i => ⟨s!"corrupt-limb-{i}-nonzero-inverse", 4 + 2 * i, 0, false⟩
      else [] },
  { name := "word-range-check", program := rangeProgram,
    inputNames := (List.range 4).map (fun i => s!"limb{i}"),
    cellNames := ((List.range 4).map (fun i => s!"limb{i}")) ++
      ((List.range 4).flatMap (fun i => (List.range 16).map fun j => s!"limb{i}.bit{j}")),
    outputs := [], samples := rangeSamples,
    mutations := fun sample =>
      if sample.name == "zero" then
        (List.range 4).flatMap fun i =>
          [⟨s!"nonboolean-limb-{i}-bit", 4 + 16 * i, 2, false⟩,
           ⟨s!"wrong-limb-{i}-bit", 4 + 16 * i, 1, false⟩]
      else [] }, logUpLedger, channelScan, finiteLookup]

/-- Both artifacts and the cell map use one validated layout. The R1CS compiler checks
assertions, lookups and interactions. The WASM compiler checks executable witness IR. -/
private def compileArtifacts (names : List String) (outputs : List Nat) (flat : List (FlatOperation F)) :
    Except String (CircuitPlan F × CompiledConstraints F × ByteArray) := do
  let plan ← prepareCircuitPlanFromFlat "backendGadgets" prime names.length names outputs flat 4
  let cc ← compileConstraintsFromPlan plan
  let wasm ← compileModuleFromPlan names plan cc.wireToLabel
  return (plan, cc, wasm)

def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def jsonNat (value : Nat) : Json := toJson (toString value)

def assertionsHold (flat : List (FlatOperation F)) (cells : List F) : Bool :=
  let env := Clean.Environment.fromArray cells.toArray (.empty _)
  flat.all fun op => match op with
    | .assert expression => env expression == 0
    | .witness .. => true
    | .lookup .. | .interact .. => false

def writeJson (path : System.FilePath) (value : Json) : IO Unit :=
  IO.FS.writeFile path (value.pretty ++ "\n")

def exportGadget (directory : System.FilePath) (gadget : Gadget) : IO Json := do
  let inputs := gadget.inputNames.length
  let ops := gadget.program.operations inputs
  let flat := ops.toFlat
  let count := inputs + FlatOperation.localLength flat
  require (count == gadget.cellNames.length) s!"{gadget.name}: changed original-cell layout"
  let (plan, cc, wasm) ← IO.ofExcept (compileArtifacts gadget.inputNames gadget.outputs flat)
  let r1cs := cc.toBin
  let cellMap ← gadget.cellNames.zipIdx.mapM fun (name, cell) => do
    let signal ← IO.ofExcept (signalOfVar plan.vm cell)
    return Json.mkObj [("cell", toJson cell), ("name", toJson name), ("signal", toJson signal)]
  let path := directory / gadget.name
  IO.FS.createDirAll (path / "inputs")
  IO.FS.writeBinFile (path / "circuit.wasm") wasm
  IO.FS.writeBinFile (path / "circuit.r1cs") r1cs
  IO.FS.writeFile (path / "circuit.r1cs.json") (cc.toJson ++ "\n")
  writeJson (path / "layout.json") (Json.mkObj [
    ("constantSignal", toJson (0 : Nat)), ("originalCells", toJson cellMap),
    ("outputCells", toJson gadget.outputs), ("inputNames", toJson gadget.inputNames),
    ("auxiliarySignalsStart", toJson (count + 1))])
  let mut cases : List Json := []
  for sample in gadget.samples do
    require (sample.inputs.length == inputs && sample.inputs.all (· < prime))
      s!"{gadget.name}/{sample.name}: noncanonical or mis-sized input"
    let env := (gadget.program.proverEnvironment (.empty _) (ProverHint.empty F)
      (sample.inputs.map (fun n => (n : F)))).toEnvironment
    let cells := (List.range count).map env.get
    require (assertionsHold flat cells == sample.accepted)
      s!"{gadget.name}/{sample.name}: Lean constraints disagree with expected acceptance"
    let inputJson := Json.mkObj (gadget.inputNames.zip (sample.inputs.map jsonNat))
    writeJson (path / "inputs" / s!"{sample.name}.json") inputJson
    let mut mutations : List Json := []
    for mutation in gadget.mutations sample do
      require (mutation.cell < count && mutation.value < prime)
        s!"{gadget.name}/{mutation.name}: invalid mutation"
      require (assertionsHold flat (cells.set mutation.cell (mutation.value : F)) == mutation.accepted)
        s!"{gadget.name}/{mutation.name}: Lean mutation acceptance mismatch"
      mutations := mutations ++ [Json.mkObj [
        ("id", toJson mutation.name), ("cell", toJson mutation.cell),
        ("value", jsonNat mutation.value), ("accepted", toJson mutation.accepted)]]
    cases := cases ++ [Json.mkObj [
      ("id", toJson sample.name), ("input", inputJson), ("accepted", toJson sample.accepted),
      ("leanCells", toJson (cells.map (fun value => toString value.val))),
      ("mutations", toJson mutations)]]
  writeJson (path / "cases.json") (toJson cases)
  pure (Json.mkObj [
    ("name", toJson gadget.name), ("inputCells", toJson inputs),
    ("witnessCells", toJson (count - inputs)),
    ("leanAssertions", toJson (flat.countP fun op => match op with | .assert _ => true | _ => false)),
    ("r1csConstraints", toJson cc.constraints.length),
    ("signals", toJson cc.nVars),
    ("wasmBytes", toJson wasm.size), ("r1csBytes", toJson r1cs.size),
    ("cases", toJson gadget.samples.length)])

/-- Check rejection of the pair and each responsible compiler. Standalone R1CS
compilation can succeed without an executable witness generator. -/
private def rejected (name : String) (ops : Operations F) (r1cs := false) (wasm := false) : IO Json := do
  let .error _ := compileArtifacts [] [] ops.toFlat
    | throw (IO.userError s!"unsupported {name} unexpectedly exported")
  let mut fields := [("id", toJson name)]
  if r1cs then
    let .error reason := compileR1CSBin prime 0 [] [] ops 4
      | throw (IO.userError s!"unsupported {name} unexpectedly compiled to R1CS")
    fields := ("r1csError", toJson reason) :: fields
  if wasm then
    let .error reason := compileModule prime 0 [] [] ops 4
      | throw (IO.userError s!"unsupported {name} unexpectedly compiled to WASM")
    fields := ("wasmError", toJson reason) :: fields
  return Json.mkObj fields

def rejectionTests : IO Json := do
  let table : Table F field := { name := "reject.lookup", Contains := fun _ _ => True }
  let channel : Channel F field := { name := "reject.interaction", Guarantees := fun _ _ => True }
  return toJson [
    ← rejected "lookup" [.lookup ⟨table.toRaw, #v[0]⟩] (r1cs := true),
    ← rejected "interaction" ((channel.push (0 : Expression F)).operations 0) (r1cs := true),
    ← rejected "native" [.witness 1 (.native fun _ => #v[0])] (r1cs := true) (wasm := true),
    ← rejected "dataGet" [.witness 1 (.ir [] (.lit #v[.dataGet "external" 1 (.const 0) ⟨0, by decide⟩]))] (wasm := true),
    ← rejected "hintGet" [.witness 1 (.ir [] (.lit #v[.hintGet "external" 1 (.const 0) ⟨0, by decide⟩]))] (wasm := true),
    ← rejected "unbound-index" [.witness 1 (.ir [] (.lit #v[.ofU64 .idx]))] (wasm := true)]

end BackendGadgets

/-- Record the resolved build input without maintaining another dependency pin in this driver. -/
private def cleanRevision : IO String := do
  let manifest ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "lake-manifest.json"))
  let packages ← IO.ofExcept (manifest.getObjValAs? (Array Lean.Json) "packages")
  for package in packages do
    let name ← IO.ofExcept (package.getObjValAs? String "name")
    if name == "Clean" then
      return ← IO.ofExcept (package.getObjValAs? String "rev")
  throw (IO.userError "lake-manifest.json has no resolved Clean dependency")

/-- Stamp the expected reader version from the lockfile used by `npm ci`. -/
private def snarkjsVersion : IO String := do
  let lock ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "tools/backend-gadgets/package-lock.json"))
  let packages ← IO.ofExcept (lock.getObjVal? "packages")
  let reader ← IO.ofExcept (packages.getObjVal? "node_modules/snarkjs")
  IO.ofExcept (reader.getObjValAs? String "version")

public def main (args : List String) : IO UInt32 := do
  match args with
  | [output] =>
    let revision ← cleanRevision
    let reader ← snarkjsVersion
    let directory := System.FilePath.mk output
    IO.FS.createDirAll directory
    let rejected ← BackendGadgets.rejectionTests
    let mut costs : List Lean.Json := []
    for gadget in BackendGadgets.gadgets do
      costs := costs ++ [← BackendGadgets.exportGadget directory gadget]
    BackendGadgets.writeJson (directory / "manifest.json") (Lean.Json.mkObj [
      ("field", Lean.toJson "BN254 scalar field"), ("prime", BackendGadgets.jsonNat BackendGadgets.prime),
      ("cleanRevision", Lean.toJson revision),
      ("snarkjs", Lean.toJson reader), ("numWords", Lean.toJson (4 : Nat)),
      ("claim", Lean.toJson "standalone backend conformance; not a verified backend or ensemble export"),
      ("gadgets", Lean.toJson costs), ("rejected", rejected)])
    IO.println s!"Exported {costs.length} gadget constraint systems to {output}"
    return 0
  | _ => IO.eprintln "usage: backendGadgets OUTPUT_DIRECTORY"; return 2
