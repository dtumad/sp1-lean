/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.ChannelSource
public import ToClean.Air.SlotChannelScan
public import ToClean.Air.SlotCheck

/-! # One public source of signed interactions for a flat Clean ensemble

The physical assignment includes the header, occupancy flags and every row.
Read the registered channels from this assignment, including the ensemble's
verifier traffic. The standalone local checker uses the very same cells as the
Clean row and registry assertions, even when the opening is malformed.
-/

@[expose] public section

namespace Clean.Air.Flat.SlotEnsemble
open LogUpCircuit

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]
  (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)

/-- Count verifier sites and all row occurrences before instantiating the wires.
Each slot has the same number of channel sites, including every inactive slot. -/
theorem channelSlots_length (ch : RawChannel F) :
    (channelSlots ens caps ch).length = ens.interactionCount ch.name caps.toList := by
  rw [channelSlots, ← List.countP_eq_length_filter, ledger, List.countP_append,
    Ensemble.interactionCount]
  simp only [← blocks_components ens caps, ← blocks_capacities ens caps]
  simp [List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self, List.countP_flatMap,
    Block.ledger, TableSlots.ledger, Block.slots, ChannelWiring.row, List.countP_map,
    Function.comp_def, AbstractInteraction.guard, ChannelWiring.onCells, List.map_const',
    List.sum_replicate]

/-- The public slot layout determines the shape of every challenge check. -/
def channelSource :
    ChannelSource F {c // c ∈ ens.channels} (Vector F (width ens caps)) (challengeWidth ens) where
  arity c := c.val.arity
  capacity c := (channelSlots ens caps c.val).length
  position c := ⟨challengeIndex ens c, Fin.castLE_injective _⟩
  prepare cells :=
    let sites := ledger ens caps
    Thunk.pure fun c => ChannelWiring.inputValues (sites.filter (·.channel.name == c.val.name))
      (channel_shape ens caps _ c.property) cells

/-- Reject a changed public header, malformed prefix, failed fixed column or row equation. -/
def checkLocal (pub : P F) (cells : Vector F (width ens caps)) : Bool :=
  let env := Environment.fromArray cells.toArray (.empty F)
  toElements (header P env) == toElements pub &&
    (blocks ens caps).all fun b =>
      b.checkRows env b.component.operations.constraints && b.checkFixed env

theorem checkLocal_iff (pub : P F) (cells : Vector F (width ens caps)) :
    checkLocal ens caps pub cells = true ↔
      header P (.fromArray cells.toArray (.empty F)) = pub ∧
      (FormalAssertion.all (rowAssertions ens caps)).Spec cells := by
  simp only [checkLocal, Bool.and_eq_true, beq_iff_eq, ProvableType.toElements_inj_iff,
    List.all_eq_true, Block.checkRows_iff_checked, Block.checkFixed_iff, rowAssertions_spec, forall_and]

/-- In a supported public layout, all deterministic checks recover native acceptance. -/
theorem channelSource_valid_iff [ComputableRingChar F] (setup : (circuit? ens caps).isSome = true)
    (pub : P F) (cells : Vector F (width ens caps)) :
    (channelSource ens caps).Valid (fun v => checkLocal ens caps pub v = true) cells ↔
      header P (.fromArray cells.toArray (.empty F)) = pub ∧ Accepts ens caps cells := by
  rw [ChannelSource.Valid, checkLocal_iff, accepts_iff_polynomials ens caps setup, and_assoc]
  simp only [Fingerprint.polynomial_eq_zero_iff]
  rfl

/-- Each accepting challenge has a canonical private prefix opening. -/
theorem channelSource_passes_iff {rounds : Nat} (pub : P F) (cells : Vector F (width ens caps))
    (rs : Fin rounds → Fin (challengeWidth ens) → F) :
    (channelSource ens caps).Passes (fun v => checkLocal ens caps pub v = true) cells rs ↔
      header P (.fromArray cells.toArray (.empty F)) = pub ∧
      (FormalAssertion.all (rowAssertions ens caps)).Spec cells ∧
      ∀ j, ∃ t, (roundScan ens caps).Spec ((Vector.ofFn (rs j), cells), t) := by
  rw [ChannelSource.Passes, checkLocal_iff, and_assoc]
  simp only [roundScan_iff, Fingerprint.check_eq_eval]
  exact and_congr_right fun _ => and_congr_right fun _ => forall_comm

end Clean.Air.Flat.SlotEnsemble
