module

meta import SP1Clean.Proofs.Completeness.LoadByteStatic
public import SP1Clean.Proofs.Completeness.LoadByteStatic
public import SP1Clean.Math.SP1Field
import SP1Clean.Circuits.Gadgets.LtUnsigned
public import SP1Clean.Proofs.Chips.LoadByteStaticChip.FixedTable

/-! # Executable LoadByte fixed-lookup comparison

The matrix uses actual `MemoryEvent.toLoadByteInputs` and both actual witness builders.
Provider rows are real existing Byte/Range circuits. Only the Byte ledger is closed here;
State, Memory and Program are retained as consumer demand, not claimed balanced.
-/

public section

open Clean hiding Table

namespace SP1CleanTest.Alignment.Examples.LoadByteStatic

open Circuit Air.Flat SP1Clean SP1Clean.TraceGen
open SP1Clean.Soundness.LoadByteStatic

/-- The row generators need no external data; checks derive data from physical tables. -/
@[expose] def data : ProverData SP1Field := .empty SP1Field
/-- LoadByte's witness builder needs no external hint. -/
@[expose] def hint : ProverHint SP1Field := ProverHint.empty SP1Field

/-- A genuine event-builder input for one byte position and signedness. -/
@[expose] def event (signed : Bool) (offset value : ℕ) : MemoryEvent where
  clk := 9
  pc := 65536
  opcode := if signed then 29 else 32
  opA := 1
  opB := 2
  imm := offset
  b := 131072
  prevA := 0
  prevTsA := 0
  prevTsB := 0
  prevMem := value * 256 ^ offset
  prevTsMem := 0

/-- Inputs come from the existing memory-event compiler, not hand-written positive rows. -/
@[expose] def input (signed : Bool) (offset value : ℕ) : LoadByteChip.Inputs SP1Field :=
  (event signed offset value).toLoadByteInputs

/-- Inactive selected-byte witnesses can exceed 255 while the original arithmetic still holds. -/
@[expose] def inactive : LoadByteChip.Inputs SP1Field :=
  { input true 0 0 with
    is_lb := 0
    is_lbu := 0
    selected_limb_low_byte := 300
    selected_byte := 300 }

/-- Actual table assertions and authenticated upstream byte lookup enumeration. -/
@[expose] def tableCheck (evaluationData : ProverData SP1Field) (table : Table SP1Field) : Bool :=
  table.table.all fun row =>
    let env := Environment.fromArray row evaluationData
    table.component.operations.constraints.all (fun expression => env expression == 0) &&
      table.component.operations.lookups.all (fun lookup =>
        lookup.table.name == (LoadByteStaticChip.fixedByteLookup (p := SP1Prime)).table.name &&
        (LoadByteStaticChip.fixedByteLookup (p := SP1Prime)).rows.any (fun fixed =>
          fixed.toArray == (lookup.entry.map env).toArray))

/-- Check each physical row at the data derived from the entire assembly. -/
@[expose] def tablesCheck (tables : List (Table SP1Field)) : Bool :=
  tables.all (tableCheck (deriveProverData tables #[]))

/-- Read all physical Byte interactions, including disabled occurrences. -/
@[expose] def byteLedger (tables : List (Table SP1Field)) : List (Interaction SP1Field) :=
  (tables.flatMap (fun table => table.interactions)).filter
    (fun interaction => interaction.channel.name == "SP1Byte")

/-- Finite support check with the exact raw occurrence count, including zeros. -/
@[expose] def byteBalanced (tables : List (Table SP1Field)) : Bool :=
  let ledger := byteLedger tables
  decide (ledger.length < SP1Prime) &&
    ledger.all (fun interaction => balanceOf ledger interaction.msg == 0)

/-- Build a fixture row with the production component and consistent committed inputs. -/
private def buildProvider (component : Component SP1Field) (input : component.Input SP1Field)
    (fixed : component.FixedRowsMatch [component.buildRow input data hint]) : Table SP1Field :=
  Table.buildAt component [input] data (component.inputData [input] data) hint
    (by exact (show 1 ≤ UInt64.size from by decide)) fixed (Component.inputData_consistent ..)

/-- A residual provider is generated from the actual replacement consumer's request. -/
def providerFor (interaction : Interaction SP1Field) : Option (Option (Table SP1Field)) :=
  if interaction.mult == 0 then some none else
  match interaction.msg.toList with
  | [opcode, a, b, c] =>
    if opcode == 3 then
      some (some (buildProvider ByteChip.U8Range.component ⟨b, c, interaction.mult⟩ (by trivial)))
    else if opcode == 4 then
      some (some (buildProvider ByteChip.Ltu.component ⟨b, c, interaction.mult⟩ (by trivial)))
    else if opcode == 5 then
      some (some (buildProvider ByteChip.MSB.component ⟨b, interaction.mult⟩ (by trivial)))
    else if opcode == 6 then
      if bound : b.val < 17 then
        some (some (buildProvider (RangeChip.componentFor ⟨b.val, bound⟩)
          ⟨a, interaction.mult⟩ (by trivial)))
      else none
    else none
  | _ => none

/-- Shared residual providers preserve reader demands even when their keys equal selectedRange. -/
@[expose] def residual? (inputs : List (LoadByteChip.Inputs SP1Field)) (bounded : inputs.length ≤ UInt64.size) : Option (List (Table SP1Field)) := do
  let rows ← (byteLedger [replacementTable inputs bounded data hint]).mapM providerFor
  pure (rows.filterMap id)

/-- Both actual assemblies satisfy local constraints and Byte balance, with identical consumer cells. -/
@[expose] def caseCheck (rowInput : LoadByteChip.Inputs SP1Field) : Bool :=
  match residual? [rowInput] (by exact (show 1 ≤ UInt64.size from by decide)) with
  | none => false
  | some residual =>
    let old := originalAssembly [rowInput] (by exact (show 1 ≤ UInt64.size from by decide)) data hint residual
    let new := replacementAssembly [rowInput] (by exact (show 1 ≤ UInt64.size from by decide)) data hint residual
    tablesCheck old && tablesCheck new && byteBalanced old && byteBalanced new &&
      (originalTable [rowInput] (by exact (show 1 ≤ UInt64.size from by decide)) data hint).table == (replacementTable [rowInput] (by exact (show 1 ≤ UInt64.size from by decide)) data hint).table &&
      (byteLedger old).length == (byteLedger new).length + 2

/-- Signedness × all eight offsets × the four boundary byte values. -/
@[expose] def matrix : List (Bool × ℕ × ℕ) :=
  [true, false].flatMap fun signed => (List.range 8).flatMap fun offset =>
    [0, 127, 128, 255].map fun value => (signed, offset, value)

/-- All 64 event-built comparisons pass. -/
theorem matrix_passes : matrix.length = 64 ∧
    matrix.all (fun sample => caseCheck (input sample.1 sample.2.1 sample.2.2)) = true := by
  native_decide

/-- Padding does not acquire a byte-range restriction from the static lookup replacement. -/
theorem inactive_passes : caseCheck inactive = true := by native_decide

/-- Invalid active byte fields and nonbinary opcode selectors fail actual replacement constraints. -/
@[expose] def invalidCases : List (String × Bool) :=
  [("wrong-low-byte", tablesCheck [replacementTable
      [{ input true 0 127 with selected_limb_low_byte := 126 }] (by exact (show 1 ≤ UInt64.size from by decide)) data hint]),
   ("wrong-selectors", tablesCheck [replacementTable
      [{ input true 0 127 with is_lbu := 1 }] (by exact (show 1 ≤ UInt64.size from by decide)) data hint]),
   ("active-out-of-range", tablesCheck [replacementTable
      [{ inactive with is_lb := 1 }] (by exact (show 1 ≤ UInt64.size from by decide)) data hint])]

/-- Every negative fixture is rejected. -/
theorem invalid_rejected : invalidCases.all (fun sample => !sample.2) = true := by native_decide

/-- A reader really requests the same key as the removed selected-limb occurrence. -/
@[expose] def repeatedKeyRetained : Bool :=
  let rowInput := input true 0 0
  let selected := selectedPull rowInput
  let consumer := replacementTable [rowInput] (by exact (show 1 ≤ UInt64.size from by decide)) data hint
  match residual? [rowInput] (by exact (show 1 ≤ UInt64.size from by decide)) with
  | none => false
  | some residual =>
    let pulls := (byteLedger [consumer]).countP fun i => i.msg == selected.msg && i.direction == .pull && i.mult == 1
    let pushes := (byteLedger residual).countP fun i => i.msg == selected.msg && i.direction == .push && i.mult == 1
    decide (0 < pulls) && pulls == pushes && byteBalanced (consumer :: residual)

/-- Removing a selected occurrence does not erase reader demand with an identical byte key. -/
theorem repeated_key_retained : repeatedKeyRetained = true := by native_decide

/-- Workload for the cost report: the same 64 active events and one inactive row on each side. -/
@[expose] def workload : List (LoadByteChip.Inputs SP1Field) :=
  matrix.map (fun sample => input sample.1 sample.2.1 sample.2.2) ++ [inactive]

end SP1CleanTest.Alignment.Examples.LoadByteStatic
