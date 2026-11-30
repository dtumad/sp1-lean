import SP1Clean.Export.WriteObservationAssembly

/-! # Projecting the public WRITE verifiers onto their installed physical tables

The public cursor endpoint emits on two private channels. All other registered channels
keep exactly the same ordered verifier and table traffic after both public projections.
-/

namespace SP1Clean.Export.WriteObservationAssembly

open Circuit Air.Flat Semantics

private abbrev F := ZMod SP1Prime
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State F}
attribute [local irreducible] preprocessing

/-- Retain all physical tables and their canonical data beneath the public verifiers. -/
def observed (w : EnsembleWitness (assembly image source target final)) : EnsembleWitness (preprocessing image source target final) :=
  w.withEnsemble _ (by unfold assembly withCursors; rfl)


/-- Use the same physical witness and canonical data with the two public WRITE checks installed. -/
def withPublicChecks (w : EnsembleWitness (preprocessing image source target final)) : EnsembleWitness (assembly image source target final) :=
  w.withEnsemble _ (by unfold assembly withCursors; rfl)

theorem withPublicChecks_publicInput (w : EnsembleWitness (preprocessing image source target final)) :
    (withPublicChecks w).publicInput = w.publicInput := rfl

/-- Installing both public checks preserves the row constraints of the physical witness. -/
theorem withPublicChecks_constraints (w : EnsembleWitness (preprocessing image source target final)) :
    (withPublicChecks w).Constraints ↔ w.Constraints := Iff.rfl

theorem observed_constraints (w : EnsembleWitness (assembly image source target final)) :
    w.Constraints ↔ (observed w).Constraints := Iff.rfl

/-- An old registered channel other than the two cursor endpoint channels has exactly its
original signed occurrences after erasing the two public verifiers. -/
theorem observed_ledger (w : EnsembleWitness (assembly image source target final)) (ch : RawChannel F)
    (registered : ch ∈ (preprocessing image source target final).channels)
    (silent : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name, (WriteEffects.closeChannel (p := SP1Prime)).name]) :
    (observed w).interactionsWith ch = w.interactionsWith ch := by
  have cursor : (WriteEffects.cursorChannel (p := SP1Prime)).toRaw ≠ ch :=
    fun eq => silent (congrArg RawChannel.name eq ▸ List.mem_cons_self)
  have close : (WriteEffects.closeChannel (p := SP1Prime)).toRaw ≠ ch :=
    fun eq => silent (congrArg RawChannel.name eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  let checker := WriteEffects.checker (p := SP1Prime) source.host target.host
  let cursors := withCursors image source target final
  let prev := checker.project (ens := cursors) w
  have installed : ch ∈ cursors.channels := by unfold cursors withCursors; exact registered
  have checkerLedger : prev.interactionsWith ch = w.interactionsWith ch :=
    checker.project_interactions _ ch (fun eq => checker.channel_not_mem cursors (eq ▸ installed))
  apply Eq.trans _ checkerLedger
  change (preprocessing image source target final).verifierOperations.interactionValuesWith ch w.data.publicEnvironment ++
    w.toTables.interactionsWith ch = (withCursors image source target final).verifierOperations.interactionValuesWith ch w.data.publicEnvironment ++ _
  rw [withCursors_ledger]
  simp [Channel.pushedValue, Channel.pulledValue, cursor, close, prev]
  rfl

/-- Adding the public verifiers preserves every occurrence on a previously registered silent channel. -/
theorem withPublicChecks_ledger (w : EnsembleWitness (preprocessing image source target final)) (ch : RawChannel F)
    (registered : ch ∈ (preprocessing image source target final).channels)
    (silent : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name, (WriteEffects.closeChannel (p := SP1Prime)).name]) :
    (withPublicChecks w).interactionsWith ch = w.interactionsWith ch :=
  (observed_ledger (withPublicChecks w) ch registered silent).symm

/-- The physical observer receives immutable commitment declarations from an external provider.
Every other registered channel must pass its raw balance check, including the observer's own
public check and both stream cursors. -/
def DeclarationsOpen {ens : Ensemble F SP1PublicIO} (w : EnsembleWitness ens) : Prop :=
  ∀ ch ∈ ens.channels, ch ≠ CommitmentDeclaration.channel.toRaw → LogUpBalanced (w.interactionsWith ch)

/-- A standalone globally balanced observer also satisfies its open declaration interface. -/
theorem DeclarationsOpen.of_balanced {ens : Ensemble F SP1PublicIO} {w : EnsembleWitness ens} (raw : w.Balanced .logUp) :
    DeclarationsOpen w := fun ch member _ => raw ch member

/-- Recover genuine per-occurrence balance on a registered internal observer protocol. -/
theorem DeclarationsOpen.channel {ens : Ensemble F SP1PublicIO} {w : EnsembleWitness ens}
    (raw : DeclarationsOpen w) (fit : w.InteractionsFit .logUp) (ch : RawChannel F) (member : ch ∈ ens.channels)
    (different : ch ≠ CommitmentDeclaration.channel.toRaw) : w.BalancedChannel ch :=
  (Balance.logUp (F := F)).balancedInteractions_of_balanced _ (fit ch member) (raw ch member different)

/-- The physical host and transcript tables share all observer ledgers except the two
publication protocols whose supplies may be installed outside the observer itself. -/
def ExternalSourcesOpen {ens : Ensemble F SP1PublicIO} (w : EnsembleWitness ens) : Prop :=
  ∀ ch ∈ ens.channels, ch ≠ CommitmentDeclaration.channel.toRaw → ch ≠ WriteProbe.versionChannel.toRaw →
    LogUpBalanced (w.interactionsWith ch)

/-- A fully funded point-version observer supplies every internal host protocol. -/
theorem DeclarationsOpen.effects {ens : Ensemble F SP1PublicIO} {w : EnsembleWitness ens} (raw : DeclarationsOpen w) :
    ExternalSourcesOpen w := fun ch member declaration _ => raw ch member declaration

/-- The field occurrence bound turns each signed internal ledger into matched occurrences. -/
theorem ExternalSourcesOpen.channel {ens : Ensemble F SP1PublicIO} {w : EnsembleWitness ens}
    (raw : ExternalSourcesOpen w) (fit : w.InteractionsFit .logUp) (ch : RawChannel F) (member : ch ∈ ens.channels)
    (declaration : ch ≠ CommitmentDeclaration.channel.toRaw)
    (version : ch ≠ WriteProbe.versionChannel.toRaw := by apply ne_of_apply_ne RawChannel.name; exact of_decide_eq_true rfl) :
    w.BalancedChannel ch :=
  (Balance.logUp (F := F)).balancedInteractions_of_balanced _ (fit ch member) (raw ch member declaration version)

/-- A host protocol silent on the public checkers retains its balanced preprocessing ledger. -/
theorem observed_effect_balance (w : EnsembleWitness (assembly image source target final)) (fit : w.InteractionsFit .logUp)
    (balanced : ExternalSourcesOpen w) (ch : RawChannel F) (registered : ch ∈ (preprocessing image source target final).channels)
    (silent : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name, (WriteEffects.closeChannel (p := SP1Prime)).name])
    (internal : ch ≠ CommitmentDeclaration.channel.toRaw := by apply ne_of_apply_ne RawChannel.name; exact of_decide_eq_true rfl)
    (version : ch ≠ WriteProbe.versionChannel.toRaw := by apply ne_of_apply_ne RawChannel.name; exact of_decide_eq_true rfl) :
    (observed w).BalancedChannel ch := by
  rw [EnsembleWitness.BalancedChannel, observed_ledger w ch registered silent]
  exact balanced.channel fit ch (List.mem_append_left _ registered) internal version

/-- Per-channel balance transports across both public projections precisely on silent channels. -/
theorem observed_balance (w : EnsembleWitness (assembly image source target final)) (fit : w.InteractionsFit .logUp)
    (balanced : DeclarationsOpen w) (ch : RawChannel F) (registered : ch ∈ (preprocessing image source target final).channels)
    (silent : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name, (WriteEffects.closeChannel (p := SP1Prime)).name])
    (internal : ch ≠ CommitmentDeclaration.channel.toRaw := by apply ne_of_apply_ne RawChannel.name; exact of_decide_eq_true rfl) :
    (observed w).BalancedChannel ch := by
  rw [EnsembleWitness.BalancedChannel, observed_ledger w ch registered silent]
  apply balanced.channel fit ch _ internal
  unfold assembly withCursors
  exact List.mem_append_left _ registered

end SP1Clean.Export.WriteObservationAssembly
