module

public import SP1Clean.Export.SparseOriginalSupervisor
import ToClean.Air.EnsembleCells

/-! # A canonical original ensemble witness computed from the released event tape

The public compiler is partial on arbitrary finite input. A released execution proves
success, and the generated component identities permit canonicalization through Clean's
own constructor. The resulting witness has the exact rows returned by the executable
compiler and satisfies the original assertions and the full signed Byte ledger.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Machine FormalModel.Shard Export WriteSourceRegistry

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime))

include execution bounds in
private theorem success : (original? ctx events).isSome := by
  obtain ⟨made,compiled,_⟩ := original?_of_statement execution bounds
  exact Option.isSome_iff_exists.mpr ⟨made,compiled⟩

/-- Read the emitted original rows. The proof of admissibility is erased by evaluation. -/
@[expose] def originalRows : OriginalRows := (original? ctx events).get (by exact success execution bounds)

private theorem receipt :
    let actual := originalRows execution bounds
    actual.tables.map Table.component = (base ctx.image ctx.source ctx.target actual.finish).tables ∧
    ∃ w : EnsembleWitness (base ctx.image ctx.source ctx.target actual.finish),
      w.publicInput = ctx.header ∧ actual.tables.map Table.table = w.tables.map Table.table ∧
      w.Constraints ∧ LogUpBalanced (w.interactionsWith Channels.byteChannel.toRaw) := by
  obtain ⟨made,compiled,_,layout,w,header,cells,checked,funded⟩ := original?_of_statement execution bounds
  have eqn : made = originalRows execution bounds := Option.some.inj (compiled.symm.trans (Option.some_get _).symm)
  subst made
  exact ⟨layout,w,header,cells,checked,funded⟩

/-- Build the public header and all 98 tables at their shared canonical prover data using Clean's constructor. -/
@[expose] def originalWitness : EnsembleWitness (base ctx.image ctx.source ctx.target (originalRows execution bounds).finish) :=
  EnsembleWitness.ofTables _ (originalRows execution bounds).tables ctx.header (by exact (receipt execution bounds).1)

/-- The constructed original witness has the emitted arrays, satisfies all row constraints and
balances every Byte message for all released statement executions within the native limits. -/
theorem originalWitness_checked :
    let w := originalWitness execution bounds
    w.publicInput = ctx.header ∧ w.tables.map Table.table = (originalRows execution bounds).tables.map Table.table ∧
      w.Constraints ∧ LogUpBalanced (w.interactionsWith Channels.byteChannel.toRaw) := by
  intro w
  have cells : w.tables.map Table.table = (originalRows execution bounds).tables.map Table.table := by
    simp only [w,originalWitness,EnsembleWitness.ofTables_tables,withDerivedData_map_table]
  have header : w.publicInput = ctx.header := rfl
  obtain ⟨v,sameHeader,sameCells,checked,funded⟩ := (receipt execution bounds).2
  have eqn : w = v := EnsembleWitness.eq_of_cells (header.trans sameHeader.symm) (cells.trans sameCells)
  exact ⟨header,cells,eqn.symm ▸ checked,eqn.symm ▸ funded⟩

end SP1Clean.TraceGen.SparseTape
