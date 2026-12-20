import CleanArkLib
import Lean.Data.Json
import Mathlib.Data.ZMod.Basic

/-! # Evaluate a Clean R1CS JSON file and a snarkjs witness with ArkLib's matrices -/

open Lean Backends.Circom

private def decimal (s : String) : Except String Nat := do
  let some n := s.toNat? | throw "expected a nonnegative decimal integer"
  unless toString n == s do throw "noncanonical integer"
  return n

private def scalar (p : Nat) (j : Json) : Except String (ZMod p) := do
  let n ← decimal (← j.getStr?)
  unless n < p do throw "field element outside modulus"
  return n

private def linear (p : Nat) (j : Json) : Except String (LinComb (ZMod p)) := do
  (← j.getObj?).toList.mapM fun (index, coeff) => do
    return (← decimal index, ← scalar p coeff)

private def row (p : Nat) (j : Json) : Except String (Constraint (ZMod p)) := do
  let #[a, b, c] ← j.getArr? | throw "expected three linear combinations"
  return (← linear p a, ← linear p b, ← linear p c)

private abbrev Evaluate := Json → Json → Except String Bool

/-- Decode the circuit once. Each assignment still supplies its own public vector, witness
and constant wire, and must pass the same layout and field checks. -/
private def prepare (system : Json) : Except String Evaluate := do
  let p ← decimal (← system.getObjValAs? String "prime")
  unless 1 < p do throw "invalid modulus"
  let x := (← system.getObjValAs? Nat "nOutputs") + (← system.getObjValAs? Nat "nPubInputs")
  let n ← system.getObjValAs? Nat "nVars"
  let privateInputs ← system.getObjValAs? Nat "nPrvInputs"
  unless 1 + x + privateInputs ≤ n do throw "signal layout mismatch"
  let triples ← (← (← system.getObjVal? "constraints").getArr?).mapM (row p)
  unless triples.size == (← system.getObjValAs? Nat "nConstraints") do throw "constraint count mismatch"
  let constraints := triples.toList
  return fun publicSignals witness => do
    let assignments ← (← witness.getArr?).mapM (scalar p)
    let publicValues ← (← publicSignals.getArr?).mapM (scalar p)
    unless assignments.size == n && publicValues.size == x do
      throw "signal layout mismatch"
    unless assignments[0]? == some 1 && assignments.extract 1 (1 + x) == publicValues do return false
    let witnessValues := assignments.extract (1 + x) n
    return CleanArkLib.check constraints publicValues.toVector.get witnessValues.toVector.get

private def load (path : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

private def run (evaluate : Evaluate) (batch : Bool) (index : Nat) : List String → IO UInt32
  | [] => return 0
  | publicPath :: witnessPath :: rest => do
    match evaluate (← load publicPath) (← load witnessPath) with
    | .error message => IO.eprintln message; return 2
    | .ok valid =>
      let verdict := if valid then "ArkLib R1CS accepted" else "ArkLib R1CS rejected"
      if batch then
        IO.println s!"{index} {verdict}"
        run evaluate batch (index + 1) rest
      else
        IO.println verdict
        return if valid then 0 else 1
  | [_] => do
    IO.eprintln "missing witness"
    return 2

private def usage : IO UInt32 := do
  IO.eprintln "usage: CheckR1CS.lean [--batch] CIRCUIT.json PUBLIC_SIGNALS.json WITNESS.json ..."
  return 2

/-- A single check signals rejection with exit status 1. A batch reports each decision
in order and exits successfully only after evaluating every pair. -/
def main (args : List String) : IO UInt32 := do
  let batch := args.head? == some "--batch"
  let system :: pairs := if batch then args.drop 1 else args | return ← usage
  if pairs.isEmpty || pairs.length % 2 != 0 || (!batch && pairs.length != 2) then return ← usage
  match prepare (← load system) with
  | .error message => IO.eprintln message; return 2
  | .ok evaluate => run evaluate batch 0 pairs
