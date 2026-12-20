module

meta import ToClean.Examples.Counter
public import ToClean.Examples.Counter

/-! # Executable checks of the complete counter example

The checks evaluate the actual physical witness, assertions, fixed lookups, and complete
State ledger. The universal acceptance equivalence lives in the production module; these
finite regression checks use the separate test/compiler trust boundary.
-/

public section

open Clean

namespace SP1CleanTest.Alignment.Examples.Counter

open Air.Flat Circuit Air.Flat.CounterExample

/-- Evaluate the actual physical row in isolation, including its fixed lookup. -/
@[expose] def checkTransition (row : Array F) : Bool :=
  description.checkRow ensemble.tables[0] (Environment.fromArray row (.empty F))

/-- Compile data-only increment events and check the returned physical AIR witness. -/
@[expose] def compiledAccepted (initial final count : ℕ) : Bool :=
  (compile (initial, final) (List.replicate count Event.increment)).any description.checkWitness

/-- Return State and complete interaction counts, including the four public-check occurrences. -/
@[expose] def compiledCount (initial final count : ℕ) : Option (ℕ × ℕ) :=
  (compile (initial, final) (List.replicate count Event.increment)).map
    (fun witness =>
      let ledger := witness.interactions
      ((ledger.filter (fun interaction => interaction.channel.name == state.name)).length, ledger.length))

/-- Named positive and adversarial checks, each using the compiler or the actual AIR evaluator. -/
@[expose] def results : List (String × Bool × Bool) :=
  [("compile-2-to-5", true, compiledAccepted 2 5 3),
   ("empty-0-to-0", true, compiledAccepted 0 0 0),
   ("empty-15-to-15", true, compiledAccepted 15 15 0),
   ("maximum-0-to-15", true, compiledAccepted 0 15 15),
   ("shuffled-physical-rows", true,
     description.checkWitness (witnessOfRows (2, 5) [(4, 5), (2, 3), (3, 4)] (by decide))),
   ("missing-transition", false, description.checkWitness (witnessOfRows (2, 5) [(2, 3), (4, 5)] (by decide))),
   ("duplicate-transition", false,
     description.checkWitness (witnessOfRows (2, 5) [(2, 3), (3, 4), (3, 4), (4, 5)] (by decide))),
   ("wrong-public-endpoint", false,
     description.checkWitness (witnessOfRows (2, 6) [(2, 3), (3, 4), (4, 5)] (by decide))),
   ("wrong-event-count", false, (compile (2, 5) (List.replicate 2 Event.increment)).isSome),
   ("endpoint-16", false, (compile (15, 16) [Event.increment]).isSome),
   ("raw-empty-endpoint-16", false, description.checkWitness (witnessOfRows (16, 16) [] (by decide))),
   ("raw-empty-endpoint-96", false, description.checkWitness (witnessOfRows (96, 96) [] (by decide))),
   ("decreasing-boundary", false, (compile (5, 2) []).isSome),
   ("empty-unequal-boundaries", false, (compile (2, 3) []).isSome),
   ("modular-wrap-row", false,
     checkTransition #[96, 0])]

/-- Both successful compilation and physical mutations have the stated executable outcomes. -/
theorem casesMatch : results.all (fun (_, expected, actual) => expected == actual) = true := by
  native_decide

/-- State endpoints and all four public-check occurrences survive, even for an empty trace. -/
theorem exactCounts :
    compiledCount 2 5 3 = some (8, 12) ∧ compiledCount 0 0 0 = some (2, 6) ∧
      compiledCount 0 15 15 = some (32, 36) := by native_decide

/-- Only transition rows determine named prover data; the verifier adds no physical table. -/
theorem physicalData :
    let witness := witnessOfRows (2, 5) [(2, 3), (3, 4), (4, 5)] (by decide)
    witness.tables.length = 1 ∧ witness.data.tables "CounterTransition" 2 =
      #[#v[2, 3], #v[3, 4], #v[4, 5]] := by native_decide

/-- The wrap row satisfies the field equation but fails the actual row's fixed lookup. -/
theorem wrapNeedsLookup :
    (0 : F) = (96 : F) + 1 ∧
      checkTransition #[96, 0] = false := by
  native_decide

/-- Print actual compiled rows and the complete positive/negative regression results. -/
@[expose] def main : IO Unit := do
  IO.println "Counter over ZMod 97: executable fixture checks, not proof certificates"
  for (name, expected, actual) in results do
    IO.println s!"{if expected == actual then "PASS" else "FAIL"} {name}: expected {expected}, actual {actual}"
  unless results.all (fun (_, expected, actual) => expected == actual) do
    throw (IO.userError "Counter fixture expectation mismatch")
  match compile (2, 5) (List.replicate 3 Event.increment) with
  | none => throw (IO.userError "Valid counter example did not compile")
  | some witness =>
    let rows := witness.tables.flatMap fun table => table.table.map fun row =>
      row.toList.map ZMod.val
    let ledger := witness.interactions
    let stateCount := (ledger.filter (fun interaction => interaction.channel.name == state.name)).length
    IO.println s!"Compiled 2 -> 5: rows {reprStr rows}; State interactions {stateCount}; total interactions {ledger.length}"

end SP1CleanTest.Alignment.Examples.Counter
