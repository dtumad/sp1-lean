module

public import SP1Clean.Export.CommitmentReaderLedger
import SP1Clean.Export.WriteObservationBuild

/-! # Commitment receipts on the public shard witness

The fixed source appends sixteen physical declaration sites. The two public assertion
verifiers inspect the same input and preserve every previously registered channel ledger.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard

open Circuit Air.Flat Machine Semantics FormalModel.Shard


variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
  (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
  (w : EnsembleWitness (observer ctx)) (data : ProverData SP1Field)

/-- Install both public checks on the same physical rows, header and canonical data. -/
@[expose] def withStatementChecks (base : EnsembleWitness (withDeclarations ctx)) : EnsembleWitness (assembly ctx) :=
  (ResourceBoundary.checker ctx.limits ctx.source ctx.target).lift
    (ens := (CommitmentBoundary.checker ctx.commitments).install (withDeclarations ctx))
    ((CommitmentBoundary.checker ctx.commitments).lift (ens := withDeclarations ctx) base)

private theorem lift_ledger {base : Ensemble SP1Field SP1PublicIO} (check : PublicVerifier SP1Field SP1PublicIO)
    (witness : EnsembleWitness base) (ch : RawChannel SP1Field) (member : ch ∈ base.channels) :
    (check.lift witness).interactionsWith ch = witness.interactionsWith ch :=
  (check.project_interactions (check.lift witness) ch (fun equal => check.channel_not_mem base (equal ▸ member))).symm

/-- The two public assertion channels leave the full physical ledger of any registered channel intact. -/
theorem withStatementChecks_ledger (base : EnsembleWitness (withDeclarations ctx)) (ch : RawChannel SP1Field)
    (member : ch ∈ (observer ctx).channels) :
    (withStatementChecks base).interactionsWith ch = base.interactionsWith ch := by
  have retained : ch ∈ (withDeclarations ctx).channels := member
  let commit := CommitmentBoundary.checker (p := SP1Prime) ctx.commitments
  let check := ResourceBoundary.checker (p := SP1Prime) ctx.limits ctx.source ctx.target
  have ready : ch ∈ (commit.install (withDeclarations ctx)).channels := List.mem_append_left _ retained
  exact (lift_ledger check (commit.lift base) ch ready).trans (lift_ledger commit base ch retained)

private theorem checked_header (base : EnsembleWitness (withDeclarations ctx)) :
    (withStatementChecks base).publicInput = base.publicInput := rfl

private theorem checked_tables (base : EnsembleWitness (withDeclarations ctx)) :
    (withStatementChecks (ctx := ctx) base).tables = base.tables := rfl

attribute [local irreducible] assembly withDeclarations withStatementChecks

/-- Canonically append the physical declaration source, then apply the statement and resource checks. -/
@[expose] def statementWitness : EnsembleWitness (assembly ctx) :=
  withStatementChecks (ctx := ctx) (withFundedDeclarations execution w data)

/-- The generated declaration source satisfies its circuit on the canonical 118-table witness. -/
theorem statementWitness_constraints (checked : w.Constraints) : (statementWitness (ctx := ctx) execution w data).Constraints := by
  unfold statementWitness EnsembleWitness.Constraints
  rw [checked_tables]
  change (withFundedDeclarations (ctx := ctx) execution w data).Constraints
  unfold withFundedDeclarations appendDeclaration
  apply Ensemble.AppendedTables.extend_constraints _ _ _ _ _ checked
  · intro t member
    obtain rfl := List.mem_singleton.mp member
    exact (CommitmentReaders.provider_checked execution.1.1 execution.2.2 data).1
  · rw [(declarationLayout ctx).tables]
    apply LookupFree.append (WriteObservationAssembly.preprocessing_lookupFree (image := ctx.image)
      (source := ctx.source) (target := ctx.target) (final := ctx.rebasedHintQueue))
    rw [LookupFree.cons_iff]
    refine ⟨?_, LookupFree.nil⟩
    apply Component.lookups_eq_nil_of_main
    intro input offset
    rfl

theorem statementWitness_header : (statementWitness (ctx := ctx) execution w data).publicInput = w.publicInput :=
  (checked_header (ctx := ctx) (withFundedDeclarations execution w data)).trans
    (withFundedDeclarations_header execution w data)

private theorem statementWitness_ledger (ch : RawChannel SP1Field) (member : ch ∈ (observer ctx).channels) :
    (statementWitness (ctx := ctx) execution w data).interactionsWith ch = w.interactionsWith ch ++
      (CommitmentReaders.provider execution.1.1 execution.2.2 data).interactionsWith ch :=
  (withStatementChecks_ledger (ctx := ctx) (withFundedDeclarations execution w data) ch member).trans
    (withFundedDeclarations_ledger execution w data ch)

/-- All prior channels except the declaration bus retain exactly their original traffic. -/
theorem statementWitness_other (ch : RawChannel SP1Field) (member : ch ∈ (observer ctx).channels)
    (different : ch ≠ (CommitmentDeclaration.channel (p := SP1Prime)).toRaw) :
    (statementWitness (ctx := ctx) execution w data).interactionsWith ch = w.interactionsWith ch := by
  rw [statementWitness_ledger execution w data ch member]
  have silent : (CommitmentReaders.provider execution.1.1 execution.2.2 data).interactionsWith ch = [] := by
    apply Table.interactionsWith_nil_of_channel_not_mem
    change ch ∉ [(CommitmentDeclaration.channel (p := SP1Prime)).toRaw]
    simpa only [List.mem_singleton] using different
  rw [silent, List.append_nil]

/-- A physical enumeration of the observer's declaration reads transports the funded bank result
to the complete witness, including both public checks and the sixteen-row declaration source. -/
theorem checked_of_bank_ledger (preset : ctx.limits.LE (.native SP1Prime))
    (origin : (w.interactionsWith (CommitmentDeclaration.channel (p := SP1Prime)).toRaw).Perm
      (CommitmentReaders.reads execution.1.1 data false ++ CommitmentReaders.reads execution.1.1 data true)) :
    CheckedLedger ((statementWitness (ctx := ctx) execution w data).interactionsWith (CommitmentDeclaration.channel (p := SP1Prime)).toRaw)
      (CommitmentReaders.sites execution.1.1) := by
  have same := origin.append_right ((CommitmentReaders.provider execution.1.1 execution.2.2 data).interactionsWith (CommitmentDeclaration.channel (p := SP1Prime)).toRaw)
  have paid := CommitmentReaders.physical_checked execution.1.1 execution.2.2 data preset
  rw [statementWitness_ledger (ctx := ctx) execution w data (CommitmentDeclaration.channel (p := SP1Prime)).toRaw (declarations_registered ctx)]
  exact paid.of_perm same

end SP1Clean.Export.NativeShard
