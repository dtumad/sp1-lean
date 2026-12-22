module

public import SP1ToMathlib.RankedGrounding
public import ToClean.Air.UnitBalance
public import ToClean.Air.MessageFilter

/-! # Signed physical ledgers of chronological walks

A walk pairs every unit-weight receipt with a publication at the same vertex.
Guarded rows contribute the same signed sum after their zero sites are removed.
Physical occurrence bounds are checked on the original ledger.
-/

@[expose] public section

open Clean

namespace Multiset.Walk
open Circuit
variable {F : Type} [FiniteField F] {Message : TypeMap} [ProvableType Message]
    {Row : Type*} (ch : Channel F Message) {start finish : Message F}
    {rows : List Row} (edge : Row → Message F × Message F)

/-- A sequence of honest local transitions closes the signed ledger against its two actual endpoints. -/
theorem transition_logUp (walk : IsWalk edge start finish rows) : LogUpBalanced (ch.transitionLedger start finish rows edge) := by
  have endpoints := Multiset.RankedGrounding.endpointBalanced_of_isWalk edge walk
  have perm := (Multiset.RankedGrounding.endpointBalanced_coe_iff _ _ _ _).mp endpoints
  exact ((ch.transitionLedger_balanced_iff _ _ _ _).mpr perm).logUp_of_isBool
    (fun i member => Or.inr (ch.transitionLedger_mult _ _ _ _ i member))

/-- A physically gated ledger has zero signed sum when its active subsequence is a walk. -/
theorem gatedTransition_logUp (gate : Row → F) (binary : ∀ r ∈ rows, gate r = 0 ∨ gate r = 1)
    (walk : IsWalk edge start finish (rows.filter (fun r => decide (gate r = 1)))) :
    LogUpBalanced (ch.gatedTransitionLedger start finish rows gate edge) := by
  intro msg
  rw [← balanceOf_filter_nonzero, ch.gatedTransitionLedger_filter_nonzero start finish rows gate edge binary]
  exact transition_logUp ch edge walk msg

end Multiset.Walk
