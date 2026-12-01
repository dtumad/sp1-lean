import SP1Clean.Export.NativeShardCompilation
import SP1Clean.Export.SparseObservedRows

/-! # Constructing the public native shard witness from its chronological tape

The original 98 components and nineteen observation components are generated jointly
before canonicalizing the rows. The statement then appends the verifier-owned commitment
provider and installs the public endpoint checks. The observed row and declaration
receipts apply to the computed witness at its own public header and heights.
-/

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard Export
open WriteSourceRegistry WriteObservationAssembly WriteGeneratedByteClients

private abbrev F := ZMod SP1Prime
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw
private abbrev decl := (CommitmentDeclaration.channel (p := SP1Prime)).toRaw

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)

include execution preset in
private theorem success : (observed? ctx events).isSome := by
  obtain ⟨made,built,_⟩ := observed?_of_statement execution preset
  exact Option.isSome_iff_exists.mpr ⟨made,built⟩

/-- Read both sets of generated arrays. The semantic proof and resource bounds erase. -/
def observedRows : ObservedRows := (observed? ctx events).get (success execution preset)

/-- All physical observations and their installed protocols belong to the computed rows. -/
theorem observedRows_correct : (observedRows execution preset).Correct execution preset := by
  obtain ⟨made,built,ok⟩ := observed?_of_statement execution preset
  have eqn : made = observedRows execution preset := Option.some.inj (built.symm.trans (Option.some_get _).symm)
  exact eqn ▸ ok

private theorem suffix_registered :
    (observedRows execution preset).suffix.map Table.component = WriteObservationAssembly.tables ctx.source ctx.target := by
  obtain ⟨_,_,_,_,_,_,_,prepared,_⟩ := observedRows_correct execution preset
  exact prepared.registered

/-- Canonicalize all funded original components and append the nineteen generated observations. -/
def observedWitness : EnsembleWitness (NativeShard.observer ctx) :=
  let actual := observedRows execution preset
  let original := EnsembleWitness.ofTables (base ctx.image ctx.source ctx.target (targetToken ctx.target))
    actual.original.tables ctx.header (observedRows_correct execution preset).1
  withPublicChecks (WriteObservationAssembly.build original actual.suffix (suffix_registered execution preset))

/-- Install the remaining declaration table, commitment assertions and resource checks. -/
def nativeWitness : EnsembleWitness (NativeShard.assembly ctx) :=
  NativeShard.statementWitness (ctx := ctx) execution (observedWitness execution preset) (.empty F)

attribute [local irreducible] base WriteGeneratedByteClients.supervisor
  WriteObservationAssembly.build withPublicChecks NativeShard.statementWitness

/-- All 118 computed arrays satisfy their circuits, the complete signed Byte ledger
balances, and the sixteen declaration lanes pay their actual commitment reads. -/
theorem nativeWitness_checked :
    let w := nativeWitness execution preset
    w.publicInput = ctx.header ∧ w.Constraints ∧ LogUpBalanced (w.interactionsWith byte) ∧
      CheckedLedger (w.interactionsWith decl) (CommitmentReaders.sites execution.1.1) := by
  intro w
  let actual := observedRows execution preset
  let bounds := preset.trans InstalledAssembly.fixedProviderPreset_le_native
  let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
    ⟨execution.1.1.mono bounds,execution.1.2⟩
  let data := ProverData.empty F
  let hint := ProverHint.empty F
  obtain ⟨layout,rows,routed,packets,_,entries,_,prepared,cells,_⟩ := observedRows_correct execution preset
  let built := EnsembleWitness.ofTables (base ctx.image ctx.source ctx.target (targetToken ctx.target))
    actual.original.tables ctx.header layout
  let reads := WriteGeneratedByteClients.demand run routed (targetToken ctx.target) data hint ctx.header packets actual.suffix
  let bounded := ((releaseStatementExecution_iff ctx.commitments).mp execution).1.headerSpecs.1
  let typed := WriteGeneratedByteClients.reads run routed (targetToken ctx.target) data hint ctx.header packets bounded actual.suffix prepared.byteReads
  let canonical := NativeShard.supervisorFromReads run routed (targetToken ctx.target) data hint ctx.header packets reads typed
  have same : built = canonical := by
    apply EnsembleWitness.eq_of_cells
    · exact (NativeShard.supervisorFromReads_header run routed (targetToken ctx.target) data hint ctx.header packets reads typed).symm
    · calc
        built.tables.map Table.table = actual.original.tables.map Table.table := by
          simp only [built,EnsembleWitness.ofTables_tables,withDerivedData_map_table]
        _ = canonical.tables.map Table.table := cells
  let full := NativeShard.fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
  have installed : w = full := by
    change NativeShard.statementWitness (ctx := ctx) execution (withPublicChecks (WriteObservationAssembly.build built actual.suffix _)) data =
      NativeShard.statementWitness (ctx := ctx) execution (withPublicChecks (WriteObservationAssembly.build canonical actual.suffix _)) data
    rw [same]
  have rowsChecked := NativeShard.fundedWitness_rows (ctx := ctx) execution bounds routed data hint packets prepared
  rw [installed]
  exact ⟨rowsChecked.1,rowsChecked.2,
    (NativeShard.fundedWitness_byte (ctx := ctx) execution bounds routed data hint packets prepared).1,
    NativeShard.fundedWitness_declarations (ctx := ctx) execution bounds routed data hint packets prepared⟩

end SP1Clean.TraceGen.SparseTape
