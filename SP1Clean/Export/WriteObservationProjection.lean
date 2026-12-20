module

public import SP1Clean.Export.WriteObservationAssembly

/-! # Projecting the public WRITE verifiers onto their installed physical tables

The public cursor endpoint emits on two private channels. All other registered channels
keep exactly the same ordered verifier and table traffic after both public projections.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly

open Circuit Air.Flat Semantics
open scoped Classical

variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
attribute [local irreducible] preprocessing

/-- Retain all physical tables and their canonical data beneath the public verifiers. -/
@[expose] def observed (w : EnsembleWitness (assembly image source target final)) : EnsembleWitness (preprocessing image source target final) :=
  w.withEnsemble _ (by unfold assembly withCursors; rfl)

/-- Use the same physical witness and canonical data with the two public WRITE checks installed. -/
@[expose] def withPublicChecks (w : EnsembleWitness (preprocessing image source target final)) : EnsembleWitness (assembly image source target final) :=
  w.withEnsemble _ (by unfold assembly withCursors; rfl)

theorem withPublicChecks_publicInput (w : EnsembleWitness (preprocessing image source target final)) :
    (withPublicChecks w).publicInput = w.publicInput := rfl

/-- Installing both public checks preserves the row constraints of the physical witness. -/
theorem withPublicChecks_constraints (w : EnsembleWitness (preprocessing image source target final)) :
    (withPublicChecks w).Constraints ↔ w.Constraints := Iff.rfl

theorem observed_constraints (w : EnsembleWitness (assembly image source target final)) :
    w.Constraints ↔ (observed w).Constraints := Iff.rfl

/-- The cursor endpoints contribute precisely their matching receipts to each older
registered channel. The original verifier precedes the endpoints and all table sites follow them. -/
theorem public_endpoint_ledger (w : EnsembleWitness (assembly image source target final)) (ch : RawChannel SP1Field)
    (registered : ch ∈ (preprocessing image source target final).channels) :
    w.interactionsWith ch =
      (preprocessing image source target final).verifierOperations.interactionValuesWith ch w.data.publicEnvironment ++
      [WriteEffects.cursorChannel.pushedValue (WriteEffects.initialCursor source.clock),
       WriteEffects.closeChannel.pulledValue (WriteEffects.finalCursor target.clock (.fromEndpoints source.host target.host))].filter
        (fun e : Interaction SP1Field => decide (e.channel = ch)) ++ w.toTables.interactionsWith ch := by
  let checker := WriteEffects.checker (p := SP1Prime) source.host target.host
  let cursors := withCursors image source target final
  have inside : ch ∈ cursors.channels := registered
  refine (checker.project_interactions (ens := cursors) w ch
    (fun eq => checker.channel_not_mem cursors (eq ▸ inside))).symm.trans ?_
  exact congrArg (· ++ w.toTables.interactionsWith ch) (withCursors_ledger ..)

/-- Moving the public endpoint receipts in front of the old verifier preserves the
whole ordered physical table contribution and the signed multiset. -/
theorem public_endpoint_perm (w : EnsembleWitness (assembly image source target final)) (ch : RawChannel SP1Field)
    (registered : ch ∈ (preprocessing image source target final).channels) :
    (w.interactionsWith ch).Perm
      ([WriteEffects.cursorChannel.pushedValue (WriteEffects.initialCursor source.clock),
        WriteEffects.closeChannel.pulledValue (WriteEffects.finalCursor target.clock (.fromEndpoints source.host target.host))].filter
        (fun e : Interaction SP1Field => decide (e.channel = ch)) ++ (observed w).interactionsWith ch) := by
  rw [public_endpoint_ledger w ch registered]
  change List.Perm ((_ ++ _) ++ w.toTables.interactionsWith ch) (_ ++ (_ ++ w.toTables.interactionsWith ch))
  rw [← List.append_assoc]
  exact (List.perm_append_comm ..).append_right _

/-- An old registered channel other than the two cursor endpoint channels has exactly its
original signed occurrences after erasing the two public verifiers. -/
theorem observed_ledger (w : EnsembleWitness (assembly image source target final)) (ch : RawChannel SP1Field)
    (registered : ch ∈ (preprocessing image source target final).channels)
    (silent : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name, (WriteEffects.closeChannel (p := SP1Prime)).name]) :
    (observed w).interactionsWith ch = w.interactionsWith ch := by
  have cursor : (WriteEffects.cursorChannel (p := SP1Prime)).toRaw ≠ ch :=
    fun eq => silent (congrArg RawChannel.name eq ▸ List.mem_cons_self)
  have close : (WriteEffects.closeChannel (p := SP1Prime)).toRaw ≠ ch :=
    fun eq => silent (congrArg RawChannel.name eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  rw [public_endpoint_ledger w ch registered]
  simp [Channel.pushedValue,Channel.pulledValue,cursor,close]
  rfl

/-- Adding the public verifiers preserves every occurrence on a previously registered silent channel. -/
theorem withPublicChecks_ledger (w : EnsembleWitness (preprocessing image source target final)) (ch : RawChannel SP1Field)
    (registered : ch ∈ (preprocessing image source target final).channels)
    (silent : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name, (WriteEffects.closeChannel (p := SP1Prime)).name]) :
    (withPublicChecks w).interactionsWith ch = w.interactionsWith ch :=
  (observed_ledger (withPublicChecks w) ch registered silent).symm

/-- The physical observer receives immutable commitment declarations from an external provider.
Every other registered channel must pass its raw balance check, including the observer's own
public check and both stream cursors. -/
@[expose] def DeclarationsOpen {ens : Ensemble SP1Field SP1PublicIO} (w : EnsembleWitness ens) : Prop :=
  ∀ ch ∈ ens.channels, ch ≠ CommitmentDeclaration.channel.toRaw → LogUpBalanced (w.interactionsWith ch)

/-- A standalone globally balanced observer also satisfies its open declaration interface. -/
theorem DeclarationsOpen.of_balanced {ens : Ensemble SP1Field SP1PublicIO} {w : EnsembleWitness ens} (raw : w.Balanced .logUp) :
    DeclarationsOpen w := fun ch member _ => raw ch member

/-- Recover genuine per-occurrence balance on a registered internal observer protocol. -/
theorem DeclarationsOpen.channel {ens : Ensemble SP1Field SP1PublicIO} {w : EnsembleWitness ens}
    (raw : DeclarationsOpen w) (fit : w.InteractionsFit .logUp) (ch : RawChannel SP1Field) (member : ch ∈ ens.channels)
    (different : ch ≠ CommitmentDeclaration.channel.toRaw) : w.BalancedChannel ch :=
  (Balance.logUp (F := SP1Field)).balancedInteractions_of_balanced _ (fit ch member) (raw ch member different)

/-- The physical host and transcript tables share all observer ledgers except the two
publication protocols whose supplies may be installed outside the observer itself. -/
@[expose] def ExternalSourcesOpen {ens : Ensemble SP1Field SP1PublicIO} (w : EnsembleWitness ens) : Prop :=
  ∀ ch ∈ ens.channels, ch ≠ CommitmentDeclaration.channel.toRaw → ch ≠ WriteProbe.versionChannel.toRaw →
    LogUpBalanced (w.interactionsWith ch)

/-- A fully funded point-version observer supplies every internal host protocol. -/
theorem DeclarationsOpen.effects {ens : Ensemble SP1Field SP1PublicIO} {w : EnsembleWitness ens} (raw : DeclarationsOpen w) :
    ExternalSourcesOpen w := fun ch member declaration _ => raw ch member declaration

/-- The field occurrence bound turns each signed internal ledger into matched occurrences. -/
theorem ExternalSourcesOpen.channel {ens : Ensemble SP1Field SP1PublicIO} {w : EnsembleWitness ens}
    (raw : ExternalSourcesOpen w) (fit : w.InteractionsFit .logUp) (ch : RawChannel SP1Field) (member : ch ∈ ens.channels)
    (declaration : ch ≠ CommitmentDeclaration.channel.toRaw)
    (version : ch ≠ WriteProbe.versionChannel.toRaw := by apply ne_of_apply_ne RawChannel.name; exact of_decide_eq_true rfl) :
    w.BalancedChannel ch :=
  (Balance.logUp (F := SP1Field)).balancedInteractions_of_balanced _ (fit ch member) (raw ch member declaration version)

/-- A host protocol silent on the public checkers retains its balanced preprocessing ledger. -/
theorem observed_effect_balance (w : EnsembleWitness (assembly image source target final)) (fit : w.InteractionsFit .logUp)
    (balanced : ExternalSourcesOpen w) (ch : RawChannel SP1Field) (registered : ch ∈ (preprocessing image source target final).channels)
    (silent : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name, (WriteEffects.closeChannel (p := SP1Prime)).name])
    (internal : ch ≠ CommitmentDeclaration.channel.toRaw := by apply ne_of_apply_ne RawChannel.name; exact of_decide_eq_true rfl)
    (version : ch ≠ WriteProbe.versionChannel.toRaw := by apply ne_of_apply_ne RawChannel.name; exact of_decide_eq_true rfl) :
    (observed w).BalancedChannel ch := by
  rw [EnsembleWitness.BalancedChannel, observed_ledger w ch registered silent]
  exact balanced.channel fit ch (List.mem_append_left _ registered) internal version

/-- Per-channel balance transports across both public projections precisely on silent channels. -/
theorem observed_balance (w : EnsembleWitness (assembly image source target final)) (fit : w.InteractionsFit .logUp)
    (balanced : DeclarationsOpen w) (ch : RawChannel SP1Field) (registered : ch ∈ (preprocessing image source target final).channels)
    (silent : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name, (WriteEffects.closeChannel (p := SP1Prime)).name])
    (internal : ch ≠ CommitmentDeclaration.channel.toRaw := by apply ne_of_apply_ne RawChannel.name; exact of_decide_eq_true rfl) :
    (observed w).BalancedChannel ch := by
  rw [EnsembleWitness.BalancedChannel, observed_ledger w ch registered silent]
  apply balanced.channel fit ch _ internal
  unfold assembly withCursors
  exact List.mem_append_left _ registered

end SP1Clean.Export.WriteObservationAssembly
