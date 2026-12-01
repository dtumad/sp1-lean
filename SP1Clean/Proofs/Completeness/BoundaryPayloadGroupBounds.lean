import SP1Clean.Proofs.Completeness.BoundaryPayloadGrouping
import SP1Clean.Soundness.BoundaryPayloadCutSources

/-! # Correctness of the chronological payload scan

The signed sum at a contributing retirement determines its two nonnegative cut
sizes. The admissible cut bound applies after collecting every receipt at that
clock, even when the order of receipts inside the group is arbitrary.
-/

namespace SP1Clean.BoundaryPayload
open Circuit
private abbrev F := ZMod SP1Prime
private abbrev Receipt := Contribution F

/-- Unpadded removals issued by a list of real physical receipts. -/
def removed (xs : List Receipt) : ℕ := (xs.map (fun c => Address.toNat c.consumed)).sum

/-- Unpadded additions issued by a list of real physical receipts. -/
def added (xs : List Receipt) : ℕ := (xs.map (fun c => Address.toNat c.produced)).sum

private def earlier (t : ℕ) (xs : List Receipt) : ℤ := (xs.map (Contribution.beforeCut t)).sum

private theorem sum_differences {α : Type} (xs : List α) (p q : α → ℕ) :
    (xs.map (fun x => (p x : ℤ) - q x)).sum = ((xs.map p).sum : ℤ) - (xs.map q).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
    abel

/-- When every receipt precedes the selected cut, the signed sum is the difference of both unsigned totals. -/
theorem sum_before_of_lt (t : ℕ) (xs : List Receipt) (lt : ∀ c ∈ xs, c.time < t) :
    (xs.map (Contribution.beforeCut t)).sum = (added xs : ℤ) - removed xs := by
  have values : xs.map (Contribution.beforeCut t) =
      xs.map (fun c => (Address.toNat c.produced : ℤ) - Address.toNat c.consumed) :=
    List.map_congr_left fun c member => ite_eq_left (lt c member)
  exact (congrArg List.sum values).trans (sum_differences xs _ _)

private theorem earlier_none (t : ℕ) (xs : List Receipt) (le : ∀ c ∈ xs, t ≤ c.time) :
    earlier t xs = 0 := by
  apply List.sum_eq_zero
  intro n member
  obtain ⟨c,live,rfl⟩ := List.mem_map.mp member
  exact ite_eq_right (Nat.not_lt.mpr (le c live))

private theorem earlier_append (t : ℕ) (xs ys : List Receipt) : earlier t (xs ++ ys) = earlier t xs + earlier t ys := by
  simp only [earlier,List.map_append,List.sum_append]

private theorem scan_valid (bs : List (List Receipt)) (limit rank initial final : ℕ)
    (width : limit < 2^48) (initialFit : initial ≤ limit)
    (ordered : bs.Pairwise (fun a b => groupClock a < groupClock b))
    (ranked : ∀ b ∈ bs, rank ≤ groupClock b)
    (each : ∀ b ∈ bs, b ≠ [] ∧ ∀ c ∈ b, c.time = groupClock b)
    (repr : ∀ c ∈ bs.flatten, Address.Bounded c.source.clock ∧ Address.Bounded c.consumed ∧
      Address.Bounded c.produced ∧ c.time + 1 < 2^48)
    (count : bs.flatten.length < 2^48) (debits : removed bs.flatten < 2^48) (credits : added bs.flatten < 2^48)
    (peaks : ∀ b ∈ bs,
      let size := (initial : ℤ) + earlier (groupClock b + 1) bs.flatten
      0 ≤ size ∧ size ≤ limit)
    (endSize : (final : ℤ) = initial + (added bs.flatten : ℤ) - removed bs.flatten) :
    TapeValid limit rank initial final (compileGroups initial bs) := by
  induction bs generalizing rank initial with
  | nil =>
    simp only [List.flatten_nil,added,removed,List.map_nil,List.sum_nil,Nat.cast_zero,add_zero,sub_zero] at endSize
    exact_mod_cast endSize.symm
  | cons b bs ih =>
    have homogeneous := each b List.mem_cons_self
    have late := (List.pairwise_cons.mp ordered).1
    have actual (c : Receipt) (h : c ∈ b) : c ∈ (b :: bs).flatten := List.mem_append_left _ h
    have rest (c : Receipt) (h : c ∈ bs.flatten) : c ∈ (b :: bs).flatten := List.mem_append_right _ h
    have earlierHead (t : ℕ) (lt : groupClock b < t) : earlier t b = (added b : ℤ) - removed b :=
      sum_before_of_lt _ _ fun a h => (homogeneous.2 a h).trans_lt lt
    have laterTail : earlier (groupClock b + 1) bs.flatten = 0 := by
      apply earlier_none
      intro c h
      obtain ⟨g,member,contains⟩ := List.mem_flatten.mp h
      rw [(each g (List.mem_cons_of_mem _ member)).2 c contains]
      exact late _ member
    have peak := peaks b List.mem_cons_self
    simp only [List.flatten_cons,earlier_append,earlierHead _ (Nat.lt_succ_self _),laterTail,add_zero] at peak
    let after := initial + added b - removed b
    have account : after + removed b = initial + added b := by dsimp [after]; omega
    obtain ⟨h,mem⟩ := List.exists_mem_of_ne_nil _ homogeneous.1
    have timeFit := (repr h (actual h mem)).2.2.2
    rw [homogeneous.2 h mem] at timeFit
    have bounded (g : List Receipt) : added (b ++ g) = added b + added g ∧ removed (b ++ g) = removed b + removed g := by
      simp [added,removed]
    simp only [List.flatten_cons,List.length_append,(bounded _).1,(bounded _).2,Nat.cast_add] at count credits debits endSize
    change _ ∧ _ ∧ _ ∧ TapeValid limit (groupClock b+1) after final (compileGroups after bs)
    refine ⟨⟨homogeneous.1,?_,?_,timeFit,by change b.length < _; omega,by change removed b < _; omega,by change added b < _; omega,
      by change initial < _; omega,by change after < _; omega,account,by change after ≤ _; omega⟩,
      ranked b List.mem_cons_self,rfl,?_⟩
    · intro c member
      exact (Address.ofNat_toNat (repr c (actual c member)).1).symm.trans
        (congrArg Address.ofNat (homogeneous.2 c member))
    · intro c member
      exact ⟨(repr c (actual c member)).2.1,(repr c (actual c member)).2.2.1⟩
    · apply ih _ _ (by omega) (List.pairwise_cons.mp ordered).2 (fun g m => late g m)
        (fun g m => each g (List.mem_cons_of_mem _ m)) (fun c m => repr c (rest c m)) (by omega) (by omega) (by omega)
      · intro g m
        have next := peaks g (List.mem_cons_of_mem _ m)
        simp only [List.flatten_cons,earlier_append,earlierHead _ (Nat.lt_succ_of_lt (late g m))] at next
        dsimp only
        omega
      · omega

/-- A peak at each distinct contributing clock and the exact endpoint total certify the
data-only scan. The global unsigned bounds concern the actual physical records. -/
theorem compileGroups_valid (receipts : List Receipt) (limit initial final : ℕ)
    (width : limit < 2^48) (initialFit : initial ≤ limit)
    (repr : ∀ c ∈ receipts, Address.Bounded c.source.clock ∧ Address.Bounded c.consumed ∧
      Address.Bounded c.produced ∧ c.time + 1 < 2^48)
    (count : receipts.length < 2^48) (debits : removed receipts < 2^48) (credits : added receipts < 2^48)
    (peaks : ∀ c ∈ receipts,
      let size := (initial : ℤ) + (receipts.map (Contribution.beforeCut (c.time + 1))).sum
      0 ≤ size ∧ size ≤ limit)
    (endSize : (final : ℤ) = initial + (added receipts : ℤ) - removed receipts) :
    TapeValid limit 0 initial final (compileGroups initial (clockGroups receipts)) := by
  have perm := clockGroups_perm receipts
  have sameAdded : added (clockGroups receipts).flatten = added receipts := (perm.map _).sum_eq
  have sameRemoved : removed (clockGroups receipts).flatten = removed receipts := (perm.map _).sum_eq
  apply scan_valid _ _ _ _ _ width initialFit (clockGroups_order _) (fun _ _ => Nat.zero_le _) (fun _ => clockGroups_members)
    (fun c h => repr c (perm.mem_iff.mp h)) (perm.length_eq ▸ count) (sameRemoved ▸ debits) (sameAdded ▸ credits)
  · intro b live
    obtain ⟨nonempty,one⟩ := clockGroups_members live
    obtain ⟨c,h⟩ := List.exists_mem_of_ne_nil _ nonempty
    have bound := peaks c (perm.mem_iff.mp (List.mem_flatten.mpr ⟨b,live,h⟩))
    rw [one c h] at bound
    simpa only [earlier,(perm.map (Contribution.beforeCut (groupClock b+1))).sum_eq] using bound
  · rwa [sameAdded,sameRemoved]

end SP1Clean.BoundaryPayload
