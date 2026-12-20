module

public import SP1Clean.Export.SpatialReplayInputs

/-! # Funding the stream endpoint assertion on the spatial witness

The verifier checks the ordered deltas of the committed source and target host
streams. Its fresh one-field channel survives all later resource installations.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard
private abbrev cursors (ctx : InstalledAssembly.Context) := WriteObservationAssembly.withCursors ctx.image ctx.source ctx.target ctx.rebasedHintQueue
private abbrev check (ctx : InstalledAssembly.Context) := WriteEffects.checker (p := SP1Prime) ctx.source.host ctx.target.host

/-- The assertion channel of the installed stream endpoint verifier. -/
def streamCheck (ctx : InstalledAssembly.Context) : RawChannel SP1Field := (check ctx).channel (cursors ctx)

theorem streamCheck_registered (ctx : InstalledAssembly.Context) :
    (withCumulativeResources ctx).channels[59]? = some (streamCheck ctx) := by rfl

/-- Fit and signed balance on the fresh stream channel are equivalent to the endpoint
record and stream-delta checks, on every physical witness and public header. -/
theorem streamCheck_iff (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx)) :
    let xs := w.interactionsWith (streamCheck ctx)
    ((Balance.logUp (F := SP1Field)).fits xs.length ∧ LogUpBalanced xs) ↔ WriteEffects.boundarySpec ctx.source.host ctx.target.host := by
  let ch := streamCheck ctx
  let native := projectNative ctx w
  let observed := projectObserver (declarationsOf native)
  have registered : ch ∈ (observer ctx).channels := List.mem_append_right _ (List.mem_singleton_self _)
  have earlier : ch ∈ (NativeShard.assembly ctx).channels := List.mem_append_left _ (List.mem_append_left _ registered)
  have old := (observer_ledger ctx native ch registered (ne_of_apply_ne RawChannel.arity (of_decide_eq_true rfl))).trans
    (projectNative_ledger ctx w ch earlier (ne_of_apply_ne RawChannel.arity (of_decide_eq_true rfl)))
  change observed.interactionsWith ch = w.interactionsWith ch at old
  change ((Balance.logUp (F := SP1Field)).fits (w.interactionsWith ch).length ∧ LogUpBalanced (w.interactionsWith ch)) ↔ _
  rw [← old]
  exact ((check ctx).own_ledger_iff (ens := cursors ctx) observed (by change 2 < ringChar SP1Field; rw [ZMod.ringChar_zmod_n]; decide)).trans
    (WriteEffects.checker_checks ctx.source.host ctx.target.host observed.publicInput observed.data)

/-- The complete mixed execution supplies the endpoint assertion at every funded
spatial witness, independently of the Byte providers and the accumulator heights. -/
theorem streamCheck_funded {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    (w : EnsembleWitness (withCumulativeResources ctx)) :
    let xs := w.interactionsWith (streamCheck ctx)
    (Balance.logUp (F := SP1Field)).fits xs.length ∧ LogUpBalanced xs :=
  (streamCheck_iff ctx w).mpr (WriteEffects.admissible_streams run)

end SP1Clean.Export.NativeShard.SpatialReads
