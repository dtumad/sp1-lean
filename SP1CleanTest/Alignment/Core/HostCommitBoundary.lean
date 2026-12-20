module

meta import Clean.Circuit.WitnessExport
meta import SP1Clean.Math.SP1Field
meta import SP1Clean.Proofs.Chips.HostCommitChip.Populate
meta import SP1Clean.Soundness.HostCommitEnsemble
meta import SP1CleanTest.Core.StaticMembership
public import SP1Clean.Soundness.HostCommitEnsemble
public import SP1CleanTest.Core.StaticMembership
public import SP1Clean.Proofs.Chips.HostCommitChip.Populate
public import SP1Clean.Math.SP1Field
public import Clean.Circuit.WitnessExport
import ToClean.Air.EnsembleBuild

/-! # Physical commitment-bank boundary regressions

Build the actual nine bank tables and separate public verifier. Evaluate their canonical ledger
at the data derived from the committed rows, retaining zero-multiplicity occurrences. Empty-bank
checks cover every emitted channel. Active histories check all assertions and Byte meanings, then bank-channel
balance; authenticating their HostCall inputs remains the enclosing machine's responsibility.
-/

public section

open Clean hiding Table

namespace SP1CleanTest.Core.HostCommitBoundary

open Circuit Air.Flat SP1Clean SP1Clean.HostCommitChip SP1Clean.Soundness

abbrev Ledger := List (String × List SP1Field × SP1Field)

private instance byteDecidable (op : ByteOpcode) (a b c : SP1Field) : Decidable (op.constrain a b c) := by
  cases op <;> unfold ByteOpcode.constrain <;> infer_instance

private def byteValid (values : List SP1Field) : Bool :=
  match values with
  | [opcode, a, b, c] =>
    [ByteOpcode.AND, .OR, .XOR, .U8Range, .LTU, .MSB, .Range].any fun op =>
      opcode == (op.idx : SP1Field) && decide (op.constrain a b c)
  | _ => false

private def checked (component : Component SP1Field) (data : ProverData SP1Field) (row : Array SP1Field) : Bool :=
  let env := Environment.fromArray row data
  component.rowOperations.toFlat.all fun operation =>
    match operation with
    | .assert expression => env expression == 0
    | .lookup _ => false
    | .witness .. => true
    | .interact interaction =>
      env interaction.mult == 0 || interaction.channel.name != "SP1Byte" ||
        byteValid (interaction.msg.map env).toList

def tableChecked (data : ProverData SP1Field) (table : Table SP1Field) : Bool :=
  table.table.all (checked table.component data)

def evaluatedWitness {PublicIO : TypeMap} [ProvableType PublicIO]
    {ensemble : Ensemble SP1Field PublicIO} (built : EnsembleWitness ensemble) : Bool × Ledger :=
  (built.tables.all (tableChecked built.data),
    built.interactions.map fun interaction =>
      (interaction.channel.name, interaction.msg.toList, interaction.signedMult))

def balance (ledger : Ledger) : Bool :=
  ledger.length < SP1Prime && ledger.all fun key =>
    ((ledger.filter (fun item => item.1 == key.1 && item.2.1 == key.2.1)).map (·.2.2)).sum == 0

def calls (deferred : Bool) (slot : Fin 8) : List (Inputs SP1Field) := Id.run do
  let make (clock value : ℕ) (previous : State SP1Field) := HostCommitChip.populate deferred
    ⟨0, clock, codeWord deferred, slotWord slot, Word.ofBitVec64 (BitVec.ofNat 64 value), codeWord deferred⟩ previous
  let first := make 1 65537 HostCommitBoundary.initial
  let second := make 265 131075 (first.next slot)
  return [first, second]

def lastState (deferred : Bool) (slot : Fin 8) : State SP1Field :=
  ((calls deferred slot)[1]!).next slot

private def tableFor (deferred : Bool) (events : List (Fin 8 × Inputs SP1Field))
    (terminals : List (State SP1Field))
    (eventsBound : events.length ≤ UInt64.size) (terminalsBound : terminals.length ≤ UInt64.size)
    (index : HostCommitBank.Index) : Table SP1Field :=
  match index with
  | some selected => SP1CleanTest.StaticMembership.buildTable ((HostCommitBank.view deferred (some selected)).component)
      ((events.filter (fun event => event.1 == selected)).map (fun event => (event.2, 1))) [] (.empty SP1Field) (ProverHint.empty SP1Field)
      (by exact (List.length_map _).le.trans ((List.length_filter_le ..).trans eventsBound))
  | none => SP1CleanTest.StaticMembership.buildTable ((HostCommitBank.view deferred none).component) terminals
      [] (.empty SP1Field) (ProverHint.empty SP1Field) terminalsBound

def witnessFor (deferred : Bool) (source : Semantics.HostState) (events : List (Fin 8 × Inputs SP1Field))
    (terminals : List (State SP1Field)) (publicValues : Vector (Word SP1Field) 8)
    (eventsBound : events.length ≤ UInt64.size := by simp only [List.length_cons, List.length_nil, List.length_map]; decide)
    (terminalsBound : terminals.length ≤ UInt64.size := by simp only [List.length_cons, List.length_nil, List.length_map]; decide) :
    EnsembleWitness (HostCommitEnsemble.ensemble (p := SP1Prime) deferred source [] []
      (by simpa using HostCommitBank.components_unique_names (p := SP1Prime) deferred)
      (by cases deferred <;> decide) (by simp)) :=
  EnsembleWitness.ofTables _ (HostCommitBank.indices.map (tableFor deferred events terminals eventsBound terminalsBound))
    publicValues (by
      simp only [List.map_map, HostCommitEnsemble.ensemble, HostCommitBank.components,
        HostCommitBank.views, List.append_nil, Function.comp_def]
      apply List.map_congr_left
      intro index _
      cases index <;> rfl)

def witness (deferred : Bool) (slot : Fin 8) (active : Bool)
    (terminals : List (State SP1Field)) (publicValues : Vector (Word SP1Field) 8)
    (terminalsBound : terminals.length ≤ UInt64.size := by simp only [List.length_cons, List.length_nil, List.length_map]; decide) :=
  witnessFor deferred {} (if active then (calls deferred slot).map (slot, ·) else []) terminals publicValues
    (by
      split
      · exact (show 2 ≤ UInt64.size from by decide)
      · exact Nat.zero_le _) terminalsBound

def evaluated (deferred : Bool) (slot : Fin 8) (active : Bool)
    (terminals : List (State SP1Field)) (publicValues : Vector (Word SP1Field) 8)
    (terminalsBound : terminals.length ≤ UInt64.size := by simp only [List.length_cons, List.length_nil, List.length_map]; decide) : Bool × Ledger :=
  evaluatedWitness (witness deferred slot active terminals publicValues terminalsBound)

/-- Empty banks have one genuine terminal row, nine tables, and a balanced complete ledger. -/
theorem emptyBanks : [false, true].all (fun deferred =>
    let empty := evaluated deferred 0 false [HostCommitBoundary.initial] (Vector.replicate 8 0)
    empty.1 && balance empty.2 &&
      (witness deferred 0 false [HostCommitBoundary.initial] (Vector.replicate 8 0)).tables.length == 9) = true := by
  native_decide

/-- Physical slot grouping does not lose repeated writes; the final public bank is enforced. -/
theorem repeatedBanks : [false, true].all (fun deferred => (List.finRange 8).all fun slot =>
    let last := lastState deferred slot
    let result := evaluated deferred slot true [last] last.values
    result.1 && balance (result.2.filter fun item => item.1 == (stateChannel (p := SP1Prime) deferred).name)) = true := by
  native_decide

/-- Omitting or duplicating the terminal, forging genesis, or changing the public result fails balance. -/
theorem boundaryTampering : [false, true].all (fun deferred =>
    let last := lastState deferred 3
    [evaluated deferred 0 false [] (Vector.replicate 8 0),
     evaluated deferred 0 false [HostCommitBoundary.initial, HostCommitBoundary.initial] (Vector.replicate 8 0),
     evaluated deferred 0 false [last] last.values,
     evaluated deferred 3 true [last] (Vector.replicate 8 0)].all fun result =>
       result.1 && !balance (result.2.filter fun item => item.1 == (stateChannel (p := SP1Prime) deferred).name)) = true := by
  native_decide

def interleaved (deferred : Bool) : List (Fin 8 × Inputs SP1Field) × State SP1Field := Id.run do
  let make (slot : Fin 8) (clock value : ℕ) (previous : State SP1Field) := HostCommitChip.populate deferred
    ⟨0, clock, codeWord deferred, slotWord slot, Word.ofBitVec64 (BitVec.ofNat 64 value), codeWord deferred⟩ previous
  let first := make 7 1 11 HostCommitBoundary.initial
  let second := make 0 265 22 (first.next 7)
  let third := make 7 529 33 (second.next 0)
  return ([(7, first), (0, second), (7, third)], third.next 7)

/-- Slot-grouped physical tables retain a history whose chronological order crosses tables. -/
theorem interleavedBanks : [false, true].all (fun deferred =>
    let events := (interleaved deferred).1
    let last := (interleaved deferred).2
    let built := witnessFor deferred {} events [last] last.values (by change 3 ≤ UInt64.size; decide)
    let checks := evaluatedWitness built
    checks.1 && balance (checks.2.filter fun item =>
      item.1 == (stateChannel (p := SP1Prime) deferred).name) &&
      (built.tables.flatMap (fun table => table.table.map (fun row => row[1]!))) == [265, 1, 529, 529]) = true := by
  native_decide

def terminalChecked (deferred : Bool) (state : State SP1Field) : Bool :=
  tableChecked (.empty SP1Field) (SP1CleanTest.StaticMembership.buildTable ((HostCommitBank.view deferred none).component) [state]
    [] (.empty SP1Field) (ProverHint.empty SP1Field) (by exact (show 1 ≤ UInt64.size from by decide)))

/-- The sentinel cannot be reused as an ordinary clock or as another terminal's predecessor. -/
theorem terminalClocks : [false, true].all (fun deferred =>
    terminalChecked deferred ⟨2 ^ 24 - 1, 2 ^ 24 - 1, Vector.replicate 8 0⟩ &&
    !(tableChecked (.empty SP1Field) (SP1CleanTest.StaticMembership.buildTable ((HostCommitBank.view deferred (some 0)).component)
      [(HostCommitChip.populate deferred ((calls deferred 0)[0]!).call
        (HostCommitBoundary.final (Vector.replicate 8 0)), 1)] [] (.empty SP1Field) (ProverHint.empty SP1Field) (by exact (show 1 ≤ UInt64.size from by decide)))) &&
    [⟨2 ^ 24, 0, Vector.replicate 8 0⟩, ⟨0, 2 ^ 24, Vector.replicate 8 0⟩,
     ⟨-1, 0, Vector.replicate 8 0⟩, ⟨0, -1, Vector.replicate 8 0⟩].all
       (fun state => !terminalChecked deferred state)) = true := by native_decide

/-- info: exportable ✓ (48 witness cells) -/
#guard_msgs in
#assert_exportable (HostCommitBoundary.terminal (p := SP1Prime) false)

/-- info: exportable ✓ (48 witness cells) -/
#guard_msgs in
#assert_exportable (HostCommitBoundary.terminal (p := SP1Prime) true)

/-- info: exportable ✓ (0 witness cells) -/
#guard_msgs in
#assert_exportable (HostCommitBoundary.verifier (p := SP1Prime) false (Vector.replicate 8 0))

/-- info: exportable ✓ (0 witness cells) -/
#guard_msgs in
#assert_exportable (HostCommitBoundary.verifier (p := SP1Prime) true (Vector.replicate 8 0))

def continuationSource : Semantics.HostState :=
  { committed := #v[1, 65537, 3, 4, 5, 6, 7, 4294967295],
    deferred := #v[101, 102, 103, 104, 105, 106, 107, 108],
    stdout := [11, 22], stderr := [33] }

def continuation (deferred : Bool) : List (Fin 8 × Inputs SP1Field) × State SP1Field := Id.run do
  let make (slot : Fin 8) (clock value : ℕ) (previous : State SP1Field) := HostCommitChip.populate deferred
    ⟨0, clock, codeWord deferred, slotWord slot, Word.ofBitVec64 (BitVec.ofNat 64 value), codeWord deferred⟩ previous
  let seed := HostCommitBoundary.start (HostCommitEnsemble.sourceValues deferred continuationSource)
  let first := make 7 1048577 11 seed
  let second := make 0 1048841 22 (first.next 7)
  let third := make 7 1049105 33 (second.next 0)
  return ([(7, first), (0, second), (7, third)], third.next 7)

def bankChecked (deferred : Bool) (source : Semantics.HostState)
    (events : List (Fin 8 × Inputs SP1Field)) (last : State SP1Field) (values : Vector (Word SP1Field) 8) : Bool :=
  if bounded : events.length ≤ UInt64.size then
    let checks := evaluatedWitness (witnessFor deferred source events [last] values bounded)
    checks.1 && balance (checks.2.filter fun item =>
      item.1 == (stateChannel (p := SP1Prime) deferred).name)
  else false

/-- Nonzero banks survive empty segments and repeated interleaved writes. A cut seeds the second
shard from the first result with a local clock-zero token, preserving all untouched host fields. -/
theorem continuationBanks : [false, true].all (fun deferred =>
    let seed := HostCommitBoundary.start (HostCommitEnsemble.sourceValues (p := SP1Prime) deferred continuationSource)
    let empty := evaluatedWitness (witnessFor deferred continuationSource [] [seed] seed.values)
    let (events, last) := continuation deferred
    let first := events[0]!.2.next 7
    let middle := first.apply deferred continuationSource
    let rest := events.drop 1
    let resumed := (rest[0]!.1, { rest[0]!.2 with previous := HostCommitBoundary.start first.values }) :: rest.drop 1
    empty.1 && balance empty.2 &&
      bankChecked deferred continuationSource events last last.values &&
      bankChecked deferred continuationSource (events.take 1) first first.values &&
      bankChecked deferred middle resumed last last.values &&
      decide (middle.stdout = continuationSource.stdout ∧ middle.stderr = continuationSource.stderr ∧
        (if deferred then middle.committed = continuationSource.committed
          else middle.deferred = continuationSource.deferred))) = true := by native_decide

/-- A continuation cannot reset its source, alter an untouched source slot, or forge an outgoing
slot. Changing a high word limb is rejected even when 32-bit decoding would discard that limb. -/
theorem continuationTampering : [false, true].all (fun deferred =>
    let (events, last) := continuation deferred
    let forgedSource := if deferred then { continuationSource with deferred := continuationSource.deferred.set 5 999 }
      else { continuationSource with committed := continuationSource.committed.set 5 999 }
    let forgedValues := last.values.set 5 (last.values[5].set 2 1)
    !bankChecked deferred {} events last last.values &&
      !bankChecked deferred forgedSource events last last.values &&
      !bankChecked deferred continuationSource events last forgedValues) = true := by native_decide

/-- info: exportable ✓ (0 witness cells) -/
#guard_msgs in
#assert_exportable (HostCommitBoundary.verifier (p := SP1Prime) false
  (HostCommitEnsemble.sourceValues false continuationSource))

/-- info: exportable ✓ (0 witness cells) -/
#guard_msgs in
#assert_exportable (HostCommitBoundary.verifier (p := SP1Prime) true
  (HostCommitEnsemble.sourceValues true continuationSource))

end SP1CleanTest.Core.HostCommitBoundary
