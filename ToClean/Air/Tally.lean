/-
Authors: Devon Tuma
-/
module

public import Clean.Air.WitnessGeneration.Tally
public import Clean.Air.Balance
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Weighted pushes and pulls in Clean's demand tally

Clean gives the effect of one update on a tally. These lemmas compute the effect of a
list of updates, characterize exact cancellation by direction and recover a source
interaction for each demand. Only the final projection to field balance needs a prime field.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.WitnessGeneration.Tally

section Direction

variable {Row Key : Type} [DecidableEq Key]

/-- Total natural weight at a key in one direction, counting every occurrence. -/
def directionCount (rows : List Row) (keyOf : Row → Key) (direction : Row → Channel.Direction)
    (weight : Row → ℕ) (key : Key) (side : Channel.Direction) : ℕ :=
  ((rows.filter fun r => keyOf r = key ∧ direction r = side).map weight).sum

/-- An empty batch contributes no weight in either direction. -/
@[simp] theorem directionCount_nil (keyOf : Row → Key) (direction : Row → Channel.Direction)
    (weight : Row → ℕ) (key : Key) (side : Channel.Direction) :
    directionCount [] keyOf direction weight key side = 0 := rfl

/-- One row contributes its weight exactly when both key and direction agree. -/
theorem directionCount_cons (r : Row) (rows : List Row) (keyOf : Row → Key)
    (direction : Row → Channel.Direction) (weight : Row → ℕ) (key : Key) (side : Channel.Direction) :
    directionCount (r :: rows) keyOf direction weight key side =
      (if keyOf r = key ∧ direction r = side then weight r else 0) +
        directionCount rows keyOf direction weight key side := by
  simp only [directionCount, List.filter_cons]
  by_cases h : keyOf r = key ∧ direction r = side <;> simp [h]

/-- Directional weights add when concatenating two batches. -/
theorem directionCount_append (left right : List Row) (keyOf : Row → Key)
    (direction : Row → Channel.Direction) (weight : Row → ℕ) (key : Key) (side : Channel.Direction) :
    directionCount (left ++ right) keyOf direction weight key side =
      directionCount left keyOf direction weight key side +
        directionCount right keyOf direction weight key side := by
  simp [directionCount, List.filter_append, List.map_append, List.sum_append]

/-- Weighting by sign before summing gives the exact difference of the natural counts.
This works for arbitrary keys and weights, even before choosing a field. -/
theorem signed_sum_eq_directionCounts (rows : List Row) (keyOf : Row → Key)
    (direction : Row → Channel.Direction) (weight : Row → ℕ) (key : Key) :
    (rows.map fun r =>
      if keyOf r = key then
        match direction r with
        | .push => (weight r : ℤ)
        | .pull => -(weight r : ℤ)
      else 0).sum =
      (directionCount rows keyOf direction weight key .push : ℤ) -
        (directionCount rows keyOf direction weight key .pull : ℤ) := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    rw [List.map_cons, List.sum_cons, ih, directionCount_cons, directionCount_cons]
    cases direction r <;> by_cases same : keyOf r = key <;> simp [same] <;> omega

end Direction

variable {F : Type} [FiniteField F]

/-- Query a batch of signed updates without unfolding the tally's storage. -/
theorem net_fold {Row : Type} (rows : List Row) (keyOf : Row → String × Array F)
    (weight : Row → ℤ) (t : Tally F) (key : String × Array F) :
    (rows.foldl (fun prior r => prior.add (keyOf r).1 (keyOf r).2 (weight r)) t).net key =
      t.net key + (rows.map fun r => if keyOf r = key then weight r else 0).sum := by
  induction rows generalizing t with
  | nil => simp
  | cons r rest ih =>
    rw [List.foldl_cons, ih, net_add, List.map_cons, List.sum_cons]
    change _ + (if key = keyOf r then weight r else 0) + _ = _
    by_cases same : keyOf r = key
    · simp [same, add_assoc]
    · simp [same, Ne.symm same]

/-- The native generator accumulates the signed count at each channel and message. -/
theorem net_addInteractions (rows : List (Interaction F)) (key : String × Array F) :
    (empty.addInteractions rows).net key =
      (rows.map fun i => if (i.channel.name, i.msg) = key then signedCount i else 0).sum := by
  simpa only [addInteractions, net_empty, zero_add] using
    net_fold rows (fun i => (i.channel.name, i.msg)) signedCount empty key

/-- The native net is the exact difference of total push and pull weights. -/
theorem net_eq_push_sub_pull (rows : List (Interaction F)) (key : String × Array F) :
    (empty.addInteractions rows).net key =
      (directionCount rows (fun i => (i.channel.name, i.msg)) Interaction.direction
        (fun i => FiniteField.val i.mult) key .push : ℤ) -
      (directionCount rows (fun i => (i.channel.name, i.msg)) Interaction.direction
        (fun i => FiniteField.val i.mult) key .pull : ℤ) := by
  rw [net_addInteractions]
  exact signed_sum_eq_directionCounts rows (fun i => (i.channel.name, i.msg))
    Interaction.direction (fun i => FiniteField.val i.mult) key

/-- The generator has no outstanding demands exactly when the two weights agree at every key. -/
theorem isEmpty_addInteractions_iff (rows : List (Interaction F)) :
    (empty.addInteractions rows).isEmpty ↔ ∀ key,
      directionCount rows (fun i => (i.channel.name, i.msg)) Interaction.direction
        (fun i => FiniteField.val i.mult) key .push =
      directionCount rows (fun i => (i.channel.name, i.msg)) Interaction.direction
        (fun i => FiniteField.val i.mult) key .pull := by
  simp only [isEmpty_iff, net_eq_push_sub_pull, sub_eq_zero, Int.natCast_inj]

/-- A reader-only batch owes exactly the total pull weight at each key. -/
theorem net_of_pulls (rows : List (Interaction F)) (key : String × Array F)
    (pull : ∀ i ∈ rows, i.direction = .pull) :
    (empty.addInteractions rows).net key =
      -(directionCount rows (fun i => (i.channel.name, i.msg)) Interaction.direction
        (fun i => FiniteField.val i.mult) key .pull : ℤ) := by
  have noPush : (rows.filter fun i => (i.channel.name, i.msg) = key ∧ i.direction = .push) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp [pull i hi]
  rw [net_eq_push_sub_pull]
  simp only [directionCount, noPush, List.map_nil, List.sum_nil, Nat.cast_zero, zero_sub]

/-- A native demand has a source interaction with the same key and nonzero multiplicity. -/
theorem demand_origin {rows : List (Interaction F)} {d : Demand F}
    (active : d ∈ (empty.addInteractions rows).demands) :
    ∃ i ∈ rows, (i.channel.name, i.msg) = d.key ∧ i.mult ≠ 0 := by
  obtain ⟨net, nonzero⟩ := ((empty.addInteractions rows).mem_demands d).mp active
  by_contra absent
  apply nonzero
  rw [← net, net_addInteractions]
  apply List.sum_eq_zero
  intro x used
  obtain ⟨i, seen, rfl⟩ := List.mem_map.mp used
  split
  · rename_i same
    have z : i.mult = 0 := by
      by_contra ne
      exact absent ⟨i, seen, same, ne⟩
    cases dir : i.direction <;> simp [signedCount, dir, z, FiniteField.val_zero]
  · rfl

/-- On a single named prime-field channel, casting the net gives Clean's message balance. -/
theorem intCast_net_addInteractions {p : ℕ} [Fact p.Prime]
    (rows : List (Interaction (ZMod p))) (channel : String) (msg : Array (ZMod p))
    (onChannel : ∀ i ∈ rows, i.channel.name = channel) :
    (((empty.addInteractions rows).net (channel, msg) : ℤ) : ZMod p) = balanceOf rows msg := by
  rw [net_addInteractions]
  induction rows with
  | nil => simp [balanceOf]
  | cons i tail ih =>
    have rest := ih (fun j hj => onChannel j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons, List.sum_cons, Int.cast_add, rest, balanceOf_cons, onChannel i List.mem_cons_self]
    simp only [Prod.mk.injEq, true_and]
    by_cases h : i.msg = msg
    · simp only [h, ite_true, add_left_inj]
      cases dir : i.direction <;> simp [signedCount, Interaction.signedMult, dir, FiniteField.val_F]
    · simp [h]

end Clean.Air.Flat.WitnessGeneration.Tally
