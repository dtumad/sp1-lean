module

public import SP1Clean.Proofs.Operations.WriteProbeLedger
public import ToClean.Air.GuardedDemandTable

/-! # Building the physical native WRITE observation table

Clean builds the row witnesses and pads the actual read demand to its physical height.
The table retains exactly one version pull and one read receipt per row at that row's activity.
-/

public section

open Clean hiding Table

namespace SP1Clean.WriteProbe
open Circuit Air.Flat

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Honest physical rows in demand order followed by zero-activity padding. -/
@[expose] def physicalInputs (inputs : List (Inputs (ZMod p))) : List (RowInput (ZMod p)) :=
  WitnessGeneration.guardedRows inputs

omit [Fact (2 ^ 17 < p)] in
theorem physicalInputs_length (inputs : List (Inputs (ZMod p))) :
    (physicalInputs inputs).length = WitnessGeneration.demandHeight inputs.length := WitnessGeneration.guardedRows_length inputs

/-- Generate the complete demand-padded table with Clean's ordinary row builder and private inputs. -/
@[expose] def table (inputs : List (Inputs (ZMod p))) (data : ProverData (ZMod p))
    (height : WitnessGeneration.demandHeight inputs.length ≤ UInt64.size) : Table (ZMod p) :=
  let rows := physicalInputs inputs
  Table.ofInputs component rows data ((physicalInputs_length inputs).trans_le height) (fun _ => trivial)

/-- Honest inputs derived from the physical versions produce all flat constraints and guarantees.
No history oracle, dynamic table, or additional trace event is supplied in the prover data. -/
theorem table_complete {inputs : List (Inputs (ZMod p))} (honest : ∀ input ∈ inputs, ProverAssumptions input)
    (data : ProverData (ZMod p)) (height : WitnessGeneration.demandHeight inputs.length ≤ UInt64.size) :
    (table inputs data height).Constraints ∧ (table inputs data height).Guarantees := by
  exact Table.ofInputs_valid (component (p := p)) (physicalInputs inputs) data
    ((physicalInputs_length inputs).trans_le height) (fun _ => trivial)
    (WitnessGeneration.guardedRows_all (F := ZMod p) ProverAssumptions honest)

private theorem table_ledger (inputs : List (Inputs (ZMod p))) (data : ProverData (ZMod p))
    (height : WitnessGeneration.demandHeight inputs.length ≤ UInt64.size) (channel : RawChannel (ZMod p))
    (values : RowInput (ZMod p) → List (Interaction (ZMod p)))
    (point : ∀ env, component.operations.interactionValuesWith channel env =
        values (valueFromOffset RowInput 0 env)) :
    (table inputs data height).interactionsWith channel = (physicalInputs inputs).flatMap values := by
  exact Table.ofInputs_ledger (component (p := p)) (physicalInputs inputs) data
    ((physicalInputs_length inputs).trans_le height) (fun _ => trivial) channel values point

/-- The input-side signed ledger preserves every occurrence, including aliased requests and padding. -/
theorem table_versions (inputs : List (Inputs (ZMod p))) (data : ProverData (ZMod p)) (height) :
    (table inputs data height).interactionsWith versionChannel.toRaw =
      (physicalInputs inputs).flatMap fun row => [versionChannel.pulledIfValue row.2 row.1.version] := by
  exact table_ledger _ _ _ _ _ component_versions

/-- The complete generated output ledger carries the exact Read message from each active input. -/
theorem table_reads (inputs : List (Inputs (ZMod p))) (data : ProverData (ZMod p)) (height) :
    (table inputs data height).interactionsWith readChannel.toRaw =
      (physicalInputs inputs).flatMap fun row => [readChannel.pushedIfValue row.2 row.1.read] := by
  exact table_ledger _ _ _ _ _ component_reads

end SP1Clean.WriteProbe
