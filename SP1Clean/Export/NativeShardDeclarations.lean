module

public import SP1Clean.Export.NativeShardExecution
import SP1Clean.Soundness.HostObservedProducers
import SP1Clean.Export.NativeBankEndpoint

/-! # The public 118-table witness authenticates actual commitment calls -/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard
open Circuit Air.Flat Semantics Soundness HostHintReadCPU HostHintReadLocal NativeCore WriteObservationAssembly WriteSourceRegistry
variable {ctx : InstalledAssembly.Context}

private theorem observer_ledger (w : EnsembleWitness (observer ctx)) :
    w.interactionsWith CommitmentDeclaration.channel.toRaw = (supervisor (observed w)).interactionsWith CommitmentDeclaration.channel.toRaw := by
  let final := ctx.rebasedHintQueue
  have reg : CommitmentDeclaration.channel.toRaw ∈ (preprocessing ctx.image ctx.source ctx.target final).channels := by
    change _ ∈ channels ++ (withSources ctx.image ctx.source ctx.target final).channels
    rw [WriteSourceRegistry.channels_eq]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (HostObserved.declarationsRegistered (image := ctx.image) (source := ctx.source) (target := ctx.target) (final := final)))
  exact (observed_ledger w CommitmentDeclaration.channel.toRaw reg (of_decide_eq_true rfl)).symm.trans
    (unchanged_ledger (observed w) CommitmentDeclaration.channel.toRaw (ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl)) (of_decide_eq_true rfl))

private theorem original_ledger (w : EnsembleWitness (observer ctx)) :
    (cpuBoundary w).interactionsWith CommitmentDeclaration.channel.toRaw = (supervisor (observed w)).interactionsWith CommitmentDeclaration.channel.toRaw := by
  apply host_boundary_ledger
  · apply List.mem_append_right
    exact List.mem_cons_of_mem _ (HostFinalMemory.external_registered _ List.mem_cons_self)
  · exact of_decide_eq_true rfl

private abbrev original (w : EnsembleWitness (withDeclarations ctx)) := supervisor (observed (projectObserver w))
private abbrev providers (w : EnsembleWitness (withDeclarations ctx)) := w.tables.drop (observer ctx).tables.length

private theorem original_tables {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
    (w : EnsembleWitness (HostObserved.ensemble image source target final)) :
    w.interactionsWith CommitmentDeclaration.channel.toRaw = w.tables.flatMap (·.interactionsWith CommitmentDeclaration.channel.toRaw) := by
  have empty := HostObserved.verifier_declarations_silent (image := image) (source := source) (target := target) (final := final) w.data.publicEnvironment
  exact (congrArg (· ++ w.tables.flatMap (·.interactionsWith CommitmentDeclaration.channel.toRaw)) empty).trans (List.nil_append _)

private theorem full_ledger (w : EnsembleWitness (withDeclarations ctx)) :
    w.interactionsWith CommitmentDeclaration.channel.toRaw = ((original w).tables ++ providers w).flatMap (·.interactionsWith CommitmentDeclaration.channel.toRaw) :=
  ((declarationLayout ctx).ledger w CommitmentDeclaration.channel.toRaw).trans ((congrArg (· ++ (providers w).flatMap (·.interactionsWith CommitmentDeclaration.channel.toRaw))
    ((observer_ledger (projectObserver w)).trans (original_tables (original w)))).trans List.flatMap_append.symm)

private theorem request_mem (w : EnsembleWitness (withDeclarations ctx)) (i : Interaction SP1Field)
    (member : i ∈ (cpuBoundary (projectObserver w)).interactionsWith CommitmentDeclaration.channel.toRaw) : i ∈ w.interactionsWith CommitmentDeclaration.channel.toRaw := by
  rw [(declarationLayout ctx).ledger w CommitmentDeclaration.channel.toRaw]
  apply List.mem_append_left
  exact ((original_ledger (projectObserver w)).trans (observer_ledger (projectObserver w)).symm) ▸ member

private theorem table_sources (w : EnsembleWitness (withDeclarations ctx)) (ok : w.Constraints)
    (t : Table SP1Field) (used : t ∈ (original w).tables ++ providers w) :
    t.Authenticates CommitmentDeclaration.channel (· ∈ CommitmentDeclaration.rows ctx.commitments) := by
  rcases List.mem_append.mp used with prior | provider
  · have checked := (declarationLayout ctx).constraints w WriteObservationAssembly.preprocessing_lookupFree ok
    have valid := supervisor_constraints _ ((observed_constraints (projectObserver w)).mp checked)
    exact Table.Authenticates.of_component t _ _ (HostObserved.declaration_sources _ _
      (EnsembleWitness.component_mem_tables_of_mem prior)) (valid t prior)
  · have listed := List.mem_map_of_mem (f := Table.component) provider
    change t.component ∈ (w.tables.drop (observer ctx).tables.length).map Table.component at listed
    rw [(declarationLayout ctx).suffix_components w] at listed
    exact CommitmentDeclaration.source_authenticates ctx.commitments t (List.mem_singleton.mp listed) (ok t (List.mem_of_mem_drop provider))

/-- A declaration read on the original CPU boundary must match one of the sixteen rows
fixed by the public commitment statement. The proof includes every original table and
the actual physical table appended in slot 117. -/
theorem declared_member (w : EnsembleWitness (withDeclarations ctx)) (ok : w.Constraints)
    (paid : w.BalancedChannel CommitmentDeclaration.channel.toRaw) (record : CommitmentDeclaration.Row SP1Field)
    (pulled : CommitmentDeclaration.channel.pulledValue record ∈ (cpuBoundary (projectObserver w)).interactionsWith CommitmentDeclaration.channel.toRaw) :
    record ∈ CommitmentDeclaration.rows ctx.commitments := by
  have ledger := full_ledger w
  exact authenticated_pull_of_tables _ CommitmentDeclaration.channel _ (table_sources w ok)
    (Eq.mp (congrArg BalancedInteractions ledger) paid) record (ledger ▸ request_mem w _ pulled)

/-- The ordered projected CPU tape agrees with every immutable declaration in the public
statement, including repeated reads of one slot and interleaved ordinary or WRITE events. -/
theorem commitments_match (w : EnsembleWitness (withDeclarations ctx)) (ok : w.Constraints) (fit : w.InteractionsFit .logUp)
    (internal : ExternalSourcesOpen (projectObserver w)) (declaration : w.BalancedChannel CommitmentDeclaration.channel.toRaw)
    {c : GroundingCarrier (cpuBoundary (projectObserver w))} {store : Semantics.HintQueue.Store}
    (stored : PersistentQueue (projectObserver w) store) : ctx.commitments.Matches c.events := by
  have localOK := (declarationLayout ctx).constraints w WriteObservationAssembly.preprocessing_lookupFree ok
  have reads := native_commitment_reads (c := c) localOK (projectObserver_fit w fit) internal stored
  exact reads.agrees ctx.commitments (declared_member w ok declaration)

end SP1Clean.Export.NativeShard
