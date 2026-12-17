module

public import ToClean.Air.GuardedDemandTable

/-! # Recovering a generated table's complete physical interaction list

Reading the actual input prefix of each checked row identifies its interactions in
table order, including results in local witness columns established by the row's
constraints. Channel filtering and count bounds can then use the same physical list.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.Table
open Circuit
variable {F : Type} [FiniteField F]

/-- Evaluate a table's complete signed interaction list from the exact input readback and local row constraints. -/
theorem interactions_of_readback (t : Table F) (c : Component F) (same : t.component = c)
    (inputs : List (c.Input F)) (values : c.Input F → List (Interaction F))
    (read : t.table.map (fun row => c.rowInput (t.environment row)) = inputs) (checked : t.Constraints)
    (point : ∀ env, c.operations.ConstraintsHold env → c.operations.interactionValues env = values (c.rowInput env)) :
    t.interactions = inputs.flatMap values := by
  rw [← read,List.flatMap_map]
  unfold interactions
  apply List.flatMap_congr
  intro row member
  rw [same]
  exact point _ (same ▸ checked row member)

end Clean.Air.Flat.Table
