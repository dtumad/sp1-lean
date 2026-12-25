module

public import Clean.Backends.Plonky3.Print
public import SP1Clean.Math.SP1Field

/-! # Shared component-local export fixtures

Circuit comparisons lower the production row through Clean's existing component lowering and
Rust printer. Rust supplies the input cells and calls `complete_row`; there is no claim that an
isolated row balances its external channels. Ensemble fixtures use the complete upstream
lowering and scheduler separately.
-/

public section

open Clean

namespace SP1CleanTest.Core.ComponentExport

open Air.Flat SP1Clean

/-- Row-only fixtures never ask the scheduler to create a row. Their inputs are supplied directly
by the comparison harness before calling upstream witness completion. -/
@[expose] def component {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit SP1Field Input Output)
    (padding : Array SP1Field := Array.replicate (size Input) 0) : Component SP1Field where
  circuit
  Assumptions := circuit.Assumptions
  generation := .demand {
    channel := ({ name := "component.fixture", Guarantees _ _ := True } : Channel SP1Field unit)
    trigger := .pull
    guard _ := .false
    input _ := pure (fromElements (Vector.ofFn fun column : Fin (size Input) =>
      .witness (.hintGet "input" (size Input) (.const 0) column)))
    padding := fromElements (Vector.ofFn fun column => padding[column.val]?.getD 0)
  }

/-- These exported test ensembles make no public semantic claim. Their complete production
circuits and registries are retained; native witness and Rust comparisons are executable tests. -/
@[expose] def fixture {PublicIO : TypeMap} [ProvableType PublicIO]
    (ensemble : Ensemble SP1Field PublicIO) : FormalEnsemble SP1Field PublicIO .logUp where
  ensemble
  Spec _ := True
  soundness := fun _ _ _ _ => True.intro

/-- Lower a production row with upstream code and print a component-comparison program.
The disabled demand mode contains no fixed or count cells; full ensemble generation is tested
through `ensembleToRust` elsewhere. -/
@[expose] def exportRust {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit SP1Field Input Output)
    (padding : Array SP1Field := Array.replicate (size Input) 0) : Except String String := do
  let row := component circuit padding
  let lowered ← Backends.lowerComponent 0 row |>.mapError toString
  let mode ← Backends.lowerGeneration 0 row none |>.mapError toString
  return Backends.Plonky3.Print.programToRustFile {
    publicInputWidth := 0
    proverInputWidth := size Input
    hintTables := [{ key := "input", width := size Input, offset := 0, rows := 1 }]
    components := [lowered]
    verifierInteractions := []
    modes := [mode]
    fuel := 1
  }

open Lean

/-- Literal channel, payload and multiplicity, including zero occurrences. -/
@[expose] def interactionReference (interaction : Interaction (ZMod SP1Clean.SP1Prime)) : Json :=
  Json.mkObj [
    ("channel", toJson interaction.channel.name),
    ("message", toJson (interaction.msg.map (·.val))),
    ("multiplicity", toJson interaction.signedMult.val),
    ("direction", toJson (if interaction.direction == .pull then "pull" else "push"))]

/-- Every table and physical interaction, in its original order. -/
@[expose] def physicalReference {PublicIO : TypeMap} [ProvableType PublicIO]
    {ensemble : Air.Flat.Ensemble (ZMod SP1Clean.SP1Prime) PublicIO}
    (witness : Air.Flat.EnsembleWitness ensemble) : Json :=
  Json.mkObj [
    ("tables", toJson (witness.tables.map fun table =>
      table.table.map fun row => row.map (·.val))),
    ("interactions", toJson (witness.interactions.map interactionReference))]

end SP1CleanTest.Core.ComponentExport
