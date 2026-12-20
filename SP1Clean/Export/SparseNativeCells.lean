module

public import SP1Clean.Export.SparseObservedWitness
public import ToClean.Air.AssembleCells

/-! # The native 118-table witness from public data and a finite event tape

The two physical commitment banks determine all sixteen declaration counts. Clean's
own structural assembler binds the generated cells to the verifier's components.
The data-only entry returns the native witness and its shared retirement history for
the subsequent spatial replacements.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard Export
open WriteSourceRegistry WriteObservationAssembly

/-- Compute the public and deferred bank requests from the same finite call tape, then
fund the sixteen-row declaration source at the verifier's authenticated values. -/
@[expose] def declarations? (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) (data : ProverData SP1Field) : Option (Table SP1Field) :=
  let bank (d : Bool) := CommitBanks.rows? d 0 (ctx.source.host.bank d) (CommitBanks.calls d events)
  match bank false, bank true with
  | some publicBank, some deferredBank =>
    let requests := CommitBanks.bankRequests false publicBank ++ CommitBanks.bankRequests true deferredBank
    (CommitmentDeclaration.table ctx.commitments).countedPayload? CommitmentDeclaration.channel
      (fun _ _ _ => trivial) (CommitmentDeclaration.height_bounded ctx.commitments) requests data
  | _, _ => none

/-- Assemble the emitted cells at their verifier-owned positions. -/
@[expose] def ObservedRows.withDeclarations? (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) (raw : ObservedRows) :
    Option (EnsembleWitness (NativeShard.assembly ctx)) := do
  let decl ← declarations? ctx events (.empty SP1Field)
  WitnessGeneration.assembleCells? (NativeShard.assembly ctx) ctx.header
    (raw.original.tables.map Table.table ++ raw.suffix.map Table.table ++ [decl.table])

/-- Build the typed native witness and the sparse history for its spatial installation
from only the public context and event tape. -/
@[expose] def compileObserved? (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) :
    Option (ObservedRows × EnsembleWitness (NativeShard.assembly ctx)) := do
  let raw ← observed? ctx events
  let w ← raw.withDeclarations? ctx events
  return (raw,w)

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)

private theorem declarations?_of_statement (data : ProverData SP1Field) :
    declarations? ctx events data = some (CommitmentReaders.provider execution.1.1 execution.2.2 data) := by
  simp only [declarations?,WriteMixedHostTables.bankRows_eq execution.1.1 false,WriteMixedHostTables.bankRows_eq execution.1.1 true]
  exact (CommitmentDeclaration.table ctx.commitments).countedPayload?_of_covered CommitmentDeclaration.channel _
    (CommitmentDeclaration.height_bounded ctx.commitments) (CommitmentReaders.requests execution.1.1)
    (CommitmentReaders.requests_covered execution.1.1 execution.2.2) data

attribute [local irreducible] base NativeShard.assembly WriteObservationAssembly.preprocessing

/-- Each of the 118 physical row arrays agrees with the computed native witness, including
all source decorations, public assertions and the last declaration table. -/
theorem nativeWitness_cells :
    let actual := observedRows execution preset
    (nativeWitness execution preset).tables.map Table.table =
      actual.original.tables.map Table.table ++ actual.suffix.map Table.table ++
        [(CommitmentReaders.provider execution.1.1 execution.2.2 (.empty SP1Field)).table] := by
  intro actual
  change ((NativeShard.withFundedDeclarations (ctx := ctx) execution (observedWitness execution preset) (.empty SP1Field)).tables.map Table.table) = _
  unfold NativeShard.withFundedDeclarations NativeShard.appendDeclaration
  rw [Ensemble.AppendedTables.extend_arrays]
  apply congrArg₂ List.append _ rfl
  obtain ⟨_,layout,_,_,_,_,_,_,_,_,prepared,_⟩ := observedRows_correct execution preset
  let original := EnsembleWitness.ofTables (base ctx.image ctx.source ctx.target (targetToken ctx.target))
    actual.original.tables ctx.header layout
  change (WriteObservationAssembly.build original actual.suffix prepared.registered).tables.map Table.table = _
  rw [WriteObservationAssembly.build_arrays]
  simp only [original,EnsembleWitness.ofTables_tables,withDerivedData_map_table]

/-- Clean's assembler returns exactly the certified native witness on every released
execution within the fixed-provider preset. -/
theorem compileObserved?_of_statement :
    compileObserved? ctx events = some (observedRows execution preset,nativeWitness execution preset) := by
  have generated : observed? ctx events = some (observedRows execution preset) := (Option.some_get _).symm
  have decl := declarations?_of_statement execution (.empty SP1Field)
  let w := nativeWitness execution preset
  have header : w.publicInput = ctx.header := (nativeWitness_checked execution preset).1
  have assembled := WitnessGeneration.assembleCells?_of_witness w
  rw [header,nativeWitness_cells execution preset] at assembled
  unfold compileObserved?
  dsimp only [Bind.bind]
  rw [generated,Option.bind_some,ObservedRows.withDeclarations?]
  dsimp only [Bind.bind]
  rw [decl,Option.bind_some,assembled]
  rfl

end SP1Clean.TraceGen.SparseTape
