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

private def evaluate (system publicSignals witness : Json) : Except String Bool := do
  let p ← decimal (← system.getObjValAs? String "prime")
  unless 1 < p do throw "invalid modulus"
  let x := (← system.getObjValAs? Nat "nOutputs") + (← system.getObjValAs? Nat "nPubInputs")
  let n ← system.getObjValAs? Nat "nVars"
  let privateInputs ← system.getObjValAs? Nat "nPrvInputs"
  let assignments ← (← witness.getArr?).mapM (scalar p)
  let publicValues ← (← publicSignals.getArr?).mapM (scalar p)
  unless assignments.size == n && publicValues.size == x && 1 + x + privateInputs ≤ n do
    throw "signal layout mismatch"
  let triples ← (← (← system.getObjVal? "constraints").getArr?).mapM (row p)
  unless triples.size == (← system.getObjValAs? Nat "nConstraints") do throw "constraint count mismatch"
  unless assignments[0]? == some 1 && assignments.extract 1 (1 + x) == publicValues do return false
  let witnessValues := assignments.extract (1 + x) n
  return CleanArkLib.check triples.toList publicValues.toVector.get witnessValues.toVector.get

private def load (path : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

/-- Compare a complete assignment with an independently supplied public signal vector. -/
def main (args : List String) : IO UInt32 := do
  let [system, publicSignals, witness] := args
    | IO.eprintln "usage: CheckR1CS.lean CIRCUIT.json PUBLIC_SIGNALS.json WITNESS.json"; return 2
  match evaluate (← load system) (← load publicSignals) (← load witness) with
  | .error message => IO.eprintln message; return 2
  | .ok true => IO.println "ArkLib R1CS accepted"; return 0
  | .ok false => IO.println "ArkLib R1CS rejected"; return 1
