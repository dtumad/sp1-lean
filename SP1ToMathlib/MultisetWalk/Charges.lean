module

public import SP1ToMathlib.MultisetWalk.Synchronization
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Additive accounting along a sparse walk

A meter can stay unchanged between observations. Strictly increasing timestamps
identify its value at every cut with the ordered sum of all earlier charges.
-/

public section

namespace Multiset.Walk

private theorem fold_charges {α M : Type*} [AddMonoid M] (charge : α → M) (rows : List α) (n : M) :
    rows.foldl (fun total row => total + charge row) n = n + (rows.map charge).sum := by
  induction rows generalizing n with
  | nil => simp
  | cons r rs ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]

/-- Sum the physical inventory once, counting every occurrence including zero charges.
The dense meter advances at its strictly ordered contributors and stays fixed between them. -/
theorem sum_charges {α M : Type*} [AddMonoid M] (stamp : α → ℕ) (charge : α → M)
    (rows : List α) (limit : ℕ) (meter : ℕ → M)
    (sorted : rows.Pairwise (fun a b => stamp a < stamp b)) (inside : ∀ r ∈ rows, stamp r < limit)
    (start : meter 0 = 0) (active : ∀ r ∈ rows, meter (stamp r + 1) = meter (stamp r) + charge r)
    (gap : ∀ n < limit, (∀ r ∈ rows, stamp r ≠ n) → meter (n+1) = meter n) :
    meter limit = (rows.map charge).sum := by
  have same := synchronize_fold (fun total r => total + charge r) stamp rows 0 limit sorted inside
    (fun n total => meter n = total) start (fun r hr _ prev => by rw [active r hr,prev])
    (fun n hn absent _ prev => (gap n hn absent).trans prev)
  simpa only [fold_charges,zero_add] using same

/-- The meter at an arbitrary cut counts exactly the earlier stamped rows, retaining
their order and every zero charge. -/
theorem sum_charges_before {α M : Type*} [AddMonoid M] (stamp : α → ℕ) (charge : α → M)
    (rows : List α) (limit : ℕ) (meter : ℕ → M) (sorted : rows.Pairwise (fun a b => stamp a < stamp b))
    (start : meter 0 = 0) (active : ∀ r ∈ rows, meter (stamp r + 1) = meter (stamp r) + charge r)
    (gap : ∀ n < limit, (∀ r ∈ rows, stamp r ≠ n) → meter (n+1) = meter n) (cut : ℕ) (within : cut ≤ limit) :
    meter cut = (rows.map fun r => if stamp r < cut then charge r else 0).sum := by
  let earlierRows := rows.filter fun r => decide (stamp r < cut)
  have paid := sum_charges stamp charge earlierRows cut meter (sorted.filter _)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) start
    (fun r h => active r (List.mem_filter.mp h).1) (fun n hn absent => gap n (hn.trans_le within) (by
      intro r mem equal
      exact absent r (List.mem_filter.mpr ⟨mem,decide_eq_true (equal ▸ hn)⟩) equal))
  refine paid.trans ?_
  unfold earlierRows
  clear paid sorted start active gap within
  induction rows with
  | nil => rfl
  | cons r rs ih => by_cases earlier : stamp r < cut <;> simp [earlier,ih]

end Multiset.Walk
