import SP1Clean.Proofs.Completeness.BoundaryPayloadGroupBounds

/-! # Sampling the signed receipt scan on the genuine CPU timeline

Each original receipt belongs to one retirement. Advancing one unit past its
clock selects the same entire prefix as the incoming clock of the following
CPU cut. This remains true across the larger retirement intervals of host calls.
-/

namespace SP1Clean.BoundaryPayload
open Circuit
private abbrev F := ZMod SP1Prime
private abbrev Receipt := Contribution F

/-- All physical work at an incoming retirement is complete at its next canonical cut. -/
theorem receipt_cut_succ (xs : List Receipt) {steps : ℕ} {start : ℕ → ℕ} (strict : StrictMono start)
    (origin : ∀ c ∈ xs, ∃ i : Fin steps, c.time = start i.val) (i : Fin steps) :
    xs.map (Contribution.beforeCut (start i.val + 1)) = xs.map (Contribution.beforeCut (start (i.val + 1))) := by
  apply List.map_congr_left
  intro c member
  obtain ⟨j,time⟩ := origin c member
  have lt : c.time < start i.val + 1 ↔ c.time < start (i.val+1) := by
    rw [time,Nat.lt_succ_iff,strict.le_iff_le,strict.lt_iff_lt,Nat.lt_succ_iff]
  unfold Contribution.time at lt
  simp only [Contribution.beforeCut,lt]

/-- At the outgoing cut the complete scanned sum contains every physical receipt. -/
theorem receipt_cut_final (xs : List Receipt) {steps : ℕ} {start : ℕ → ℕ} (strict : StrictMono start)
    (origin : ∀ c ∈ xs, ∃ i : Fin steps, c.time = start i.val) :
    (xs.map (Contribution.beforeCut (start steps))).sum = (added xs : ℤ) - removed xs := by
  apply sum_before_of_lt
  intro c member
  obtain ⟨i,time⟩ := origin c member
  exact time.trans_lt (strict i.isLt)

/-- Prove the physical scan valid by sampling the admitted cut resource at the
actual CPU indices occupied by its records. -/
theorem compileGroups_valid_of_cuts (xs : List Receipt) (steps limit initial final : ℕ) (start : ℕ → ℕ)
    (strict : StrictMono start) (origin : ∀ c ∈ xs, ∃ i : Fin steps, c.time = start i.val)
    (endClock : start steps < 2^48) (width : limit < 2^48) (initialFit : initial ≤ limit)
    (bounded : ∀ c ∈ xs, Address.Bounded c.source.clock ∧ Address.Bounded c.consumed ∧ Address.Bounded c.produced)
    (count : xs.length < 2^48) (debits : removed xs < 2^48) (credits : added xs < 2^48)
    (cuts : ∀ n ≤ steps,
      let size := (initial : ℤ) + (xs.map (Contribution.beforeCut (start n))).sum
      0 ≤ size ∧ size ≤ limit)
    (endSize : (final : ℤ) = initial + (xs.map (Contribution.beforeCut (start steps))).sum) :
    TapeValid limit 0 initial final (compileGroups initial (clockGroups xs)) := by
  refine compileGroups_valid xs _ _ _ width initialFit ?_ count debits credits ?_ ?_
  · intro c h
    obtain ⟨i,time⟩ := origin c h
    have finalClock := time.trans_lt (strict i.isLt)
    exact ⟨(bounded c h).1,(bounded c h).2.1,(bounded c h).2.2,by omega⟩
  · intro c h
    obtain ⟨i,time⟩ := origin c h
    rw [time,receipt_cut_succ xs strict origin i]
    exact cuts _ i.isLt
  · rw [receipt_cut_final xs strict origin] at endSize
    exact endSize.trans (by abel)

end SP1Clean.BoundaryPayload
