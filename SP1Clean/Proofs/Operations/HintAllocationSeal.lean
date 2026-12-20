module

public import SP1Clean.Native.Operations.HintAllocationSeal
public import SP1Clean.Proofs.Operations.HintQueueSnapshot
import ToClean.Air.ChannelClosure
public import ToClean.Air.StrengthenedSlot
import ToClean.Air.ExpressionScope
import ToClean.Circuit.SubcircuitProjection

/-! # Authenticating a bounded allocation seal from its committed row

The new comparator follows the original state cells. Erasure retains the old fixed
registration and all four original messages, including their multiplicities, on every
physical input. Accepted checked rows yield the natural ceiling once the original queue
establishes canonical allocation limbs.
-/

public section

open Clean hiding Table

namespace SP1Clean.HostHintSnapshot.Seal.Allocations
open Circuit Air.Flat Semantics
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The checked physical comparator applies to the very same frontier pulled by the seal. -/
theorem checked_bound (hints : List Bytes) (limit : ℕ) (env : Environment (ZMod p))
    (checked : (component hints limit).operations.ConstraintsHold env)
    (bounded : Address.Bounded (valueFromOffset Inputs 0 env).2.1.allocated) :
    Address.toNat (valueFromOffset Inputs 0 env).2.1.allocated ≤ limit := by
  let c := component (p := p) hints limit
  have holds : c.Spec env := (Component.weakSoundness (component := c) (env := env) trivial checked ?_).1
  · exact holds.2 bounded
  · rw [Operations.guarantees_iff _ _ _ (c.inChannelsOrGuarantees env)]
    intro ch member
    have known : ch = HostHintQueue.stateChannel.toRaw ∨ ch = channel.toRaw := by
      change ch ∈ [HostHintQueue.stateChannel.toRaw, channel.toRaw] at member
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
    rcases known with rfl | rfl <;> exact Operations.channelGuarantees_of_trivial _
      (by simp [HostHintQueue.stateChannel,channel,Channel.toRaw]) _ _

omit [Fact (2 ^ 17 < p)] in
/-- Every original registered expression uses only the original seal cells. -/
private theorem scope (hints : List Bytes) :
    let c := Seal.component (p := p) hints
    Backends.expressionsBadVariable c.width (c.operations.interactions.flatMap fun i => i.mult :: i.msg.toList) = none := by
  dsimp only
  rw [Component.interactions_eq]
  let r : Var Inputs (ZMod p) := varFromOffset Inputs 0
  change Backends.expressionsBadVariable 10 ((((Seal.main hints r).operations 10).interactions).flatMap _) = none
  rw [Seal.ledger]
  simp only [endpoint, ← Address.ofNat_zero (p := p)]
  cbv

/-- The original assertions occur before every local comparison constraint. -/
private theorem original_assertions (hints : List Bytes) (limit : ℕ) :
    (Seal.component (p := p) hints).operations.constraints ⊆ (component hints limit).operations.constraints := by
  rw [Component.constraints_eq,Component.constraints_eq]
  let r : Var Inputs (ZMod p) := varFromOffset Inputs 0
  change ((Seal.main hints r).operations 10).constraints ⊆ ((main hints limit r).operations 10).constraints
  simp only [main,circuit_norm]
  exact List.subset_append_left ..

omit [Fact (2 ^ 17 < p)] in
private theorem assertion_scope (hints : List Bytes) :
    Backends.expressionsBadVariable (Seal.component (p := p) hints).width (Seal.component (p := p) hints).operations.constraints = none := by
  rw [Component.constraints_eq]
  let r : Var Inputs (ZMod p) := varFromOffset Inputs 0
  change Backends.expressionsBadVariable 10 (((Seal.main hints r).operations 10).constraints) = none
  simp only [Seal.main,circuit_norm]
  cbv

/-- The full seal is a registered local strengthening on every physical input and canonical data. -/
theorem strengthening (hints : List Bytes) (limit : ℕ) :
    (Seal.component (p := p) hints).Strengthening (component hints limit) where
  width := (width (p := p) hints limit).symm ▸ Nat.le_add_right _ _
  fixed := rfl
  constraints row data data' _ valid := by
    have noLookup : (Seal.component (p := p) hints).operations.lookups = [] := by rw [Component.lookups_eq]; rfl
    have original : (Seal.component hints).operations.ConstraintsHold (Environment.fromArray row data) :=
      ⟨fun x m => valid.1 x (original_assertions hints limit m), by simp [noLookup]⟩
    exact Backends.constraints_extract row data data' noLookup (assertion_scope hints) original
  interactions ch _ row data data' _ := by
    simp only [Operations.interactionValuesWith,Operations.interactionsWith,interactions]
    apply List.map_congr_left
    intro i used
    apply Backends.interaction_eval_extract
    apply List.findSome?_eq_none_iff.mpr
    intro x hx
    exact List.findSome?_eq_none_iff.mp (scope (p := p) hints) x
      (List.mem_flatMap.mpr ⟨i,List.mem_of_mem_filter used,hx⟩)

/-- On physical singleton tables the bounded quantity is the old decoder's exact state,
including when the narrowed table has been rebound to a different canonical data environment. -/
theorem physical_bound (hints : List Bytes) (limit : ℕ) (prior wide : Table (ZMod p))
    (old : prior.component = Seal.component hints) (new : wide.component = component hints limit)
    (rows : prior.table = wide.table.map (·.extract 0 (size Inputs)))
    (checked : wide.Constraints) (bounded : Address.Bounded (physicalState hints prior old).allocated) :
    Address.toNat (physicalState hints prior old).allocated ≤ limit := by
  have fixed := wide.fixed_rows_match
  rw [new] at fixed
  have height : wide.table.length = 1 := fixed.1
  obtain ⟨r,one⟩ := List.length_eq_one_iff.mp height
  have priorOne : prior.table = [r.extract 0 (size Inputs)] := by rw [rows,one]; rfl
  have valid := checked r (one ▸ List.mem_singleton_self _)
  rw [new] at valid
  have state : physicalState hints prior old = (valueFromOffset Inputs 0 (wide.environment r)).2.1 := by
    simp only [physicalState,priorOne,List.getElem_cons_zero,Table.environment,valueFromOffset_fromArray,
      rowPrefix_extract _ (le_refl _)]
  rw [state] at bounded ⊢
  exact checked_bound hints limit _ valid bounded

end SP1Clean.HostHintSnapshot.Seal.Allocations
