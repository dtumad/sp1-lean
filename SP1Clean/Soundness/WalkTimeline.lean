module

public import SP1Clean.Semantics.Transition.DurationTime
public import SP1Clean.Soundness.GenericWalk

/-! # The timeline determined by a State walk

A structurally valid row has a positive natural clock gap. Prefix-summing those gaps constructs
a total timeline and makes every row advance to its actual successor index. This is independent
of instruction decoding, event interpretation, and the trajectory subsequently grounded.
-/

public section

namespace SP1Clean.Soundness.TimedGrounding

open SP1Clean.Semantics SP1Clean.Channels

variable {p : ℕ}

/-- The natural width of a row's State edge. -/
@[expose] def rowDuration (row : RowFacts p) : ℕ :=
  StateMsg.timeNat row.statePush - StateMsg.timeNat row.statePull

/-- The State edges determine their own timeline; only the structural lower bound is needed. -/
@[expose] noncomputable def rowTimeline (initialClock : ℕ) (rows : List (RowFacts p))
    (gap : ∀ row ∈ rows, StateMsg.timeNat row.statePull + 8 ≤ StateMsg.timeNat row.statePush) : Timeline :=
  Timeline.ofDurations initialClock (rows.map rowDuration) (by
    intro width member
    obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp member
    have bounded := gap row rowMem
    unfold rowDuration
    omega)

/-- The constructed timeline starts at the supplied public clock. -/
@[simp] theorem rowTimeline_start (initialClock : ℕ) (rows : List (RowFacts p))
    (gap : ∀ row ∈ rows, StateMsg.timeNat row.statePull + 8 ≤ StateMsg.timeNat row.statePush) :
    (rowTimeline initialClock rows gap).start 0 = initialClock := by
  exact Timeline.ofDurations_start_zero _ _ _

private theorem duration_step {rows : List (RowFacts p)}
    (gap : ∀ row ∈ rows, StateMsg.timeNat row.statePull + 8 ≤ StateMsg.timeNat row.statePush) :
    ∀ row ∈ rows, StateMsg.timeNat row.statePush = StateMsg.timeNat row.statePull + rowDuration row := by
  intro row member
  have bounded := gap row member
  unfold rowDuration
  omega

/-- A row at a known list position starts at that position's prefix-summed clock. -/
theorem rowTimeline_pullTime_of_getElem?
    {initial final : StateMsg (ZMod p)} {rows : List (RowFacts p)}
    (walk : Multiset.Walk.IsWalk (fun row : RowFacts p => (row.statePull, row.statePush)) initial final rows)
    (gap : ∀ row ∈ rows, StateMsg.timeNat row.statePull + 8 ≤ StateMsg.timeNat row.statePush)
    {row : RowFacts p} {n : ℕ} (atIndex : rows[n]? = some row) :
    StateMsg.timeNat row.statePull = (rowTimeline (StateMsg.timeNat initial) rows gap).start n := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp atIndex
  have split : rows = rows.take n ++ rows[n] :: rows.drop (n + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have pull := statePullTime_of_stateWalk_durations _ rowDuration walk (duration_step gap)
    (rows.take n) rows[n] (rows.drop (n + 1)) split
  rw [rowTimeline, Timeline.ofDurations_start_le _ _ _ (by simpa using Nat.le_of_lt bound),
    ← List.map_take]
  exact pull

/-- Every row's State successor is the next index of the constructed timeline. -/
theorem rowTimeline_step_of_walk
    {initial final : StateMsg (ZMod p)} {rows : List (RowFacts p)}
    (walk : Multiset.Walk.IsWalk (fun row : RowFacts p => (row.statePull, row.statePush)) initial final rows)
    (gap : ∀ row ∈ rows, StateMsg.timeNat row.statePull + 8 ≤ StateMsg.timeNat row.statePush) :
    ∀ row ∈ rows, ∀ n, StateMsg.timeNat row.statePull = (rowTimeline (StateMsg.timeNat initial) rows gap).start n →
      StateMsg.timeNat row.statePush = (rowTimeline (StateMsg.timeNat initial) rows gap).start (n + 1) := by
  intro row member n atIndex
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp member
  have pull := rowTimeline_pullTime_of_getElem? walk gap (List.getElem?_eq_getElem hk)
  have index : n = k := (rowTimeline (StateMsg.timeNat initial) rows gap).strictMono_start.injective
    (atIndex.symm.trans pull)
  subst n
  rw [duration_step gap _ member, atIndex, rowTimeline,
    Timeline.ofDurations_step _ _ _ (by simpa using hk), List.getElem_map]

/-- The timeline's last covered index is exactly the public final State clock. -/
theorem rowTimeline_end_of_walk
    {initial final : StateMsg (ZMod p)} {rows : List (RowFacts p)}
    (walk : Multiset.Walk.IsWalk (fun row : RowFacts p => (row.statePull, row.statePush)) initial final rows)
    (gap : ∀ row ∈ rows, StateMsg.timeNat row.statePull + 8 ≤ StateMsg.timeNat row.statePush) :
    (rowTimeline (StateMsg.timeNat initial) rows gap).start rows.length = StateMsg.timeNat final := by
  have count := clockCount_of_stateWalk_durations _ rowDuration walk (duration_step gap)
  rw [rowTimeline, ← List.length_map (f := rowDuration) (as := rows), Timeline.ofDurations_end]
  exact count

end SP1Clean.Soundness.TimedGrounding
