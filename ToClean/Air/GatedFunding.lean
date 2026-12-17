module

public import ToClean.Air.UnitBalance

/-! # Funding Boolean-gated producer and consumer ledgers from occurrence permutations

Clean's unit-message balance applies after selecting active rows. This converse
transports the proof back to the original gated ledger, retaining every disabled
physical site for the independent verifier count check.
-/

@[expose] public section

open Clean

namespace Clean.Channel
variable {F : Type} [FiniteField F] {M : TypeMap} [ProvableType M]

/-- A permutation of active messages pays all Boolean-gated physical producer and consumer occurrences. -/
theorem gated_balanced_of_perm {A B : Type*} (ch : Channel F M)
    (as : List A) (ga : A → F) (ma : A → M F) (bs : List B) (gb : B → F) (mb : B → M F)
    (ab : ∀ a ∈ as, IsBool (ga a)) (bb : ∀ b ∈ bs, IsBool (gb b))
    (same : ((as.filter (fun a => decide (ga a = 1))).map ma).Perm ((bs.filter (fun b => decide (gb b = 1))).map mb)) :
    BalancedInteractions (as.map (fun a => ch.pushedIfValue (ga a) (ma a)) ++ bs.map (fun b => ch.pulledIfValue (gb b) (mb b))) := by
  apply BalancedInteractions.filter_nonzero_iff.mp
  rw [List.filter_append,ch.pushedIfValues_filter_nonzero as ga ma ab,ch.pulledIfValues_filter_nonzero bs gb mb bb]
  simpa only [List.map_map,Function.comp_def] using (ch.balanced_unit_iff _ _).mpr same

/-- The same occurrence funding directly gives the field-valued LogUp check on all physical sites. -/
theorem gated_logUp_of_perm {A B : Type*} (ch : Channel F M)
    (as : List A) (ga : A → F) (ma : A → M F) (bs : List B) (gb : B → F) (mb : B → M F)
    (ab : ∀ a ∈ as, IsBool (ga a)) (bb : ∀ b ∈ bs, IsBool (gb b))
    (same : ((as.filter (fun a => decide (ga a = 1))).map ma).Perm ((bs.filter (fun b => decide (gb b = 1))).map mb)) :
    LogUpBalanced (as.map (fun a => ch.pushedIfValue (ga a) (ma a)) ++ bs.map (fun b => ch.pulledIfValue (gb b) (mb b))) := by
  apply (ch.gated_balanced_of_perm as ga ma bs gb mb ab bb same).logUp_of_isBool
  intro i member
  rcases List.mem_append.mp member with left | right
  · obtain ⟨a,m,rfl⟩ := List.mem_map.mp left
    exact ab a m
  · obtain ⟨b,m,rfl⟩ := List.mem_map.mp right
    exact bb b m

end Clean.Channel
