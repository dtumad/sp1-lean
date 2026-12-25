module

public import SP1Clean.Export.SpatialReadProjection
import SP1Clean.FormalModel.ShardHeader

/-! # Public commitment and resource checks of the spatial witness

The two verifier-only channels each retain their physical ledger through spatial
projection. Their funding depends entirely on the supplied public header.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard WriteProbe

private abbrev commitmentCheck (ctx : InstalledAssembly.Context) := CommitmentBoundary.checker (p := SP1Prime) ctx.commitments
private abbrev resourceCheck (ctx : InstalledAssembly.Context) := ResourceBoundary.checker (p := SP1Prime) ctx.limits ctx.source ctx.target
private abbrev withCommitment (ctx : InstalledAssembly.Context) := (commitmentCheck ctx).install (withDeclarations ctx)

/-- The two public assertions installed over the verifier-fixed declaration source. -/
inductive StatementCheck where
  | commitment | resources

/-- Its fresh channel in the installed physical registry. -/
def StatementCheck.channel (ctx : InstalledAssembly.Context) : StatementCheck → RawChannel SP1Field
  | .commitment => (commitmentCheck ctx).channel (withDeclarations ctx)
  | .resources => (resourceCheck ctx).channel (withCommitment ctx)

/-- Physical positions of the two public statement assertions. -/
theorem StatementCheck.registry (ctx : InstalledAssembly.Context) (k : StatementCheck) :
    (withCumulativeResources ctx).channels[if k matches .commitment then 60 else 61]? = some (k.channel ctx) := by
  cases k <;> rfl

/-- Semantic meaning of the assertion on the public input. -/
@[expose] def StatementCheck.Spec (ctx : InstalledAssembly.Context) (header : SP1PublicIO SP1Field) : StatementCheck → Prop
  | .commitment => CommitmentBoundary.Spec ctx.commitments header
  | .resources => ResourceBoundary.Spec ctx.limits ctx.source ctx.target header

private theorem commitment_registered (ctx : InstalledAssembly.Context) :
    StatementCheck.commitment.channel ctx ∈ (withCommitment ctx).channels :=
  List.mem_append_right _ (List.mem_singleton_self _)

private theorem native_registered (ctx : InstalledAssembly.Context) (k : StatementCheck) :
    k.channel ctx ∈ (NativeShard.assembly ctx).channels := by
  cases k with
  | commitment => exact List.mem_append_left _ (commitment_registered ctx)
  | resources => exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Both assertion channels are registered on the complete cumulative assembly. -/
theorem StatementCheck.registered (ctx : InstalledAssembly.Context) (k : StatementCheck) :
    k.channel ctx ∈ (withCumulativeResources ctx).channels :=
  endpoint_registered ctx (native_registered ctx k)

private theorem commitment_checks (ctx : InstalledAssembly.Context) (input : SP1PublicIO SP1Field) (data : ProverData SP1Field) :
    (commitmentCheck ctx).Checks input data ↔ CommitmentBoundary.Spec ctx.commitments input :=
  ⟨CommitmentBoundary.spec_of_checks ctx.commitments,
    (commitmentCheck ctx).checks_of_proverAssumptions input data (ProverHint.empty SP1Field)⟩

/-- The complete physical count fits and the ledger balances precisely when the
corresponding public contract holds, on any witness and header. -/
theorem StatementCheck.ledger_iff (ctx : InstalledAssembly.Context) (k : StatementCheck)
    (w : EnsembleWitness (withCumulativeResources ctx)) :
    let ledger := w.interactionsWith (k.channel ctx)
    ((Balance.logUp (F := SP1Field)).fits ledger.length ∧ LogUpBalanced ledger) ↔ k.Spec ctx w.publicInput := by
  let native := projectNative ctx w
  have other : k.channel ctx ≠ versionChannel.toRaw := ne_of_apply_ne RawChannel.arity (by cases k <;> change 1 ≠ versionChannel.toRaw.arity <;> decide)
  dsimp only
  rw [← projectNative_ledger ctx w _ (native_registered ctx k) other,← projectNative_header ctx w]
  change ((Balance.logUp (F := SP1Field)).fits (native.interactionsWith (k.channel ctx)).length ∧
    LogUpBalanced (native.interactionsWith (k.channel ctx))) ↔ k.Spec ctx native.publicInput
  cases k with
  | commitment =>
    let middle := (resourceCheck ctx).project (ens := withCommitment ctx) native
    have exactLedger := (resourceCheck ctx).project_interactions (ens := withCommitment ctx) native
      (StatementCheck.commitment.channel ctx) (fun eq => (resourceCheck ctx).channel_not_mem _ (eq ▸ commitment_registered ctx))
    apply Iff.trans (Iff.of_eq (congrArg (fun xs : List (Interaction SP1Field) =>
      (Balance.logUp (F := SP1Field)).fits xs.length ∧ LogUpBalanced xs) exactLedger.symm))
    refine ((commitmentCheck ctx).own_ledger_iff middle (CommitmentBoundary.count_bound ctx.commitments)).trans ?_
    exact (commitment_checks ctx middle.publicInput middle.data).trans
      (Iff.of_eq (congrArg (CommitmentBoundary.Spec ctx.commitments) ((resourceCheck ctx).project_publicInput native)))
  | resources =>
    exact ((resourceCheck ctx).own_ledger_iff native (ResourceBoundary.count_bound ctx.limits ctx.source ctx.target)).trans
      (ResourceBoundary.checks_iff ctx.limits ctx.source ctx.target _ _)

/-- A release-admissible segment funds both physical checkers at its canonical public header. -/
theorem StatementCheck.funded (ctx : InstalledAssembly.Context) (k : StatementCheck) {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (w : EnsembleWitness (withCumulativeResources ctx)) (header : w.publicInput = ctx.header) :
    let ledger := w.interactionsWith (k.channel ctx)
    (Balance.logUp (F := SP1Field)).fits ledger.length ∧ LogUpBalanced ledger := by
  apply (k.ledger_iff ctx w).mpr
  rw [header]
  obtain ⟨_,_,resources,_,declared⟩ := ((releaseStatementExecution_iff ctx.commitments).mp execution).1.headerSpecs
  cases k with
  | commitment => exact declared
  | resources => exact resources

end SP1Clean.Export.NativeShard.SpatialReads
