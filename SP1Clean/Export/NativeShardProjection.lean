module

public import SP1Clean.Export.NativeShardBoundary
public import SP1Clean.Export.WriteObservationBuild

/-! # Public acceptance funds the native observation prefix with its declaration bus open -/

public section

open Clean

namespace SP1Clean.Export.NativeShard
open Circuit Air.Flat Semantics Soundness
variable {ctx : InstalledAssembly.Context}

/-- The actual 117-table observer underneath the fixed declaration source. -/
@[expose] def projectObserver (w : EnsembleWitness (withDeclarations ctx)) : EnsembleWitness (observer ctx) :=
  (declarationLayout ctx).project w

theorem projectObserver_header (w : EnsembleWitness (withDeclarations ctx)) :
    (projectObserver w).publicInput = w.publicInput := (declarationLayout ctx).publicInput w

/-- The transmitted observer rows are the lookup-free preprocessing inventory. -/
theorem observer_lookup_free (ctx : InstalledAssembly.Context) : LookupFree (observer ctx).tables :=
  WriteObservationAssembly.preprocessing_lookupFree (image := ctx.image) (source := ctx.source) (target := ctx.target)
    (final := ctx.rebasedHintQueue)

/-- The count of every projected channel still fits, including the one whose supply was removed. -/
theorem projectObserver_fit (w : EnsembleWitness (withDeclarations ctx)) (fit : w.InteractionsFit .logUp) :
    (projectObserver w).InteractionsFit .logUp := by
  intro ch member
  have full : (w.interactionsWith ch).length < ComputableRingChar.char SP1Field := of_decide_eq_true (fit ch member)
  rw [(declarationLayout ctx).ledger w ch,List.length_append] at full
  apply decide_eq_true
  change ((declarationLayout ctx).project w |>.interactionsWith ch).length < ComputableRingChar.char SP1Field
  omega

/-- The declaration table changes exactly its own ledger. All other signed occurrences
survive projection, and the receiver side of the declaration ledger can remain unbalanced. -/
theorem projectObserver_open (w : EnsembleWitness (withDeclarations ctx)) (raw : w.Balanced .logUp) :
    WriteObservationAssembly.DeclarationsOpen (projectObserver w) := by
  intro ch member different
  have ledger := (declarationLayout ctx).ledger_of_silent w ch (by
    intro c listed
    obtain rfl := List.mem_singleton.mp listed
    change ch ∉ [CommitmentDeclaration.channel.toRaw]
    simpa only [List.mem_singleton] using different)
  exact ledger ▸ raw ch member

/-- Raw public acceptance preserves the committed header, checks both public verifier
contracts, and supplies the physically projected observer with precisely the funding it uses. -/
theorem observer_of_statement {header : SP1PublicIO SP1Field} {heights : List ℕ}
    (accepted : (assembly ctx).Statement .logUp header heights) :
    ∃ (w : EnsembleWitness (withDeclarations ctx)), w.publicInput = header ∧ w.heights = heights ∧
      w.Constraints ∧ w.InteractionsFit .logUp ∧ w.Balanced .logUp ∧
      (projectObserver w).Constraints ∧ (projectObserver w).InteractionsFit .logUp ∧
      WriteObservationAssembly.DeclarationsOpen (projectObserver w) ∧
      CommitmentBoundary.Spec ctx.commitments header ∧ ResourceBoundary.Spec ctx.limits ctx.source ctx.target header := by
  obtain ⟨⟨fit,w,same,size,checked,raw⟩,declared,resources⟩ := (statement_iff ctx header heights).mp accepted
  have actual := w.interactionsFit_of_heights (size ▸ fit)
  refine ⟨w,same,size,checked,actual,raw,(declarationLayout ctx).constraints w ?_ checked,
    projectObserver_fit w actual,projectObserver_open w raw,declared,resources⟩
  exact observer_lookup_free ctx

end SP1Clean.Export.NativeShard
