/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Soundness.SP1Ensemble
import ToClean.Air.ChannelRegistry

/-! # Registry order and channel identity

The executable checker may visit the channels in another order. Its capacity and
balance decisions still use every physical occurrence. Matching names and arities
alone cannot justify reusing a registry, as the SP1 State example shows.
-/

public section

open Clean

namespace SP1CleanTest.Alignment.Registry

open Air.Flat SP1Clean

-- Reversing the actual registry preserves every selected check, even when the
-- decision procedures for individual lookups are supplied independently.
example {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)] :
    let e := Soundness.sp1Ensemble (p := p)
    ∀ (w : EnsembleWitness e) (before : EnsembleCheck e)
      (after : EnsembleCheck (e.withChannels e.channels.reverse (List.reverse_perm _)))
      (selected : String → Bool),
      after.checkWitnessOn (w.withChannels _ (List.reverse_perm _)) selected =
        before.checkWitnessOn w selected := by
  intro e w before after selected
  exact EnsembleCheck.checkWitnessOn_withChannels w _ _ before after selected

/-- Replacing the State guarantee with an impossible predicate leaves the entire
seven-channel header unchanged but invalidates the permutation certificate. -/
theorem same_headers_insufficient {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)] :
    let original := (Soundness.sp1Ensemble (p := p)).channels
    let state := (Channels.stateChannel (p := p)).toRaw
    let altered := { state with Guarantees := fun _ _ _ => False }
    let other := altered :: original.tail
    other.map (fun ch => (ch.name, ch.arity)) = original.map (fun ch => (ch.name, ch.arity)) ∧
      ¬ other.Perm original := by
  intro original state altered other
  refine ⟨rfl, fun perm => ?_⟩
  have replaced : ([altered] ++ original.tail).Perm ([state] ++ original.tail) := perm
  have same := List.singleton_perm_singleton.mp ((List.perm_append_right_iff original.tail).mp replaced)
  let usable (ch : RawChannel (ZMod p)) := ∃ msg, ch.Guarantees 1 msg (.empty _)
  have real : usable state := ⟨Vector.ofFn fun _ => 0, fun _ => True.intro⟩
  rw [← same] at real
  exact real.elim fun _ impossible => impossible

end SP1CleanTest.Alignment.Registry
