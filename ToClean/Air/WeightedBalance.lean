module

public import Clean.Air.Balance
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Recovering a natural request count from a weighted provider ledger

Clean checks signed balance separately at every payload. A counted provider may use
arbitrary field multiplicities, including on multiple rows with identical payloads.
This extension recovers the total number of unit requests from all its physical rows.
The natural equality uses the length of the complete physical ledger to exclude wrap.
-/

@[expose] public section

open Clean

namespace Clean.LogUpBalanced

variable {F : Type} [FiniteField F]

/-- Summing message balances retains the signed weight of every physical occurrence. -/
theorem signed_sum {ledger : List (Interaction F)} (balanced : LogUpBalanced ledger) :
    (ledger.map Interaction.signedMult).sum = 0 := by
  classical
  let keys := (ledger.map Interaction.msg).toFinset
  have partition (rows : List (Interaction F)) (covered : ∀ r ∈ rows, r.msg ∈ keys) :
      ∑ msg ∈ keys, balanceOf rows msg = (rows.map Interaction.signedMult).sum := by
    induction rows with
    | nil => simp [balanceOf]
    | cons row rest ih =>
      have present := covered row List.mem_cons_self
      rw [List.map_cons,List.sum_cons,← ih (fun r h => covered r (List.mem_cons_of_mem _ h))]
      simp only [balanceOf_cons,Finset.sum_add_distrib]
      rw [Finset.sum_eq_single row.msg (f := fun msg => if row.msg = msg then row.signedMult else 0)]
      · simp
      · intro b _ ne
        simp [Ne.symm ne]
      · simp [present]
  rw [← partition ledger (by intro r h; simp [keys,List.mem_map_of_mem h])]
  exact Finset.sum_eq_zero (fun msg _ => balanced msg)

/-- Number of physical requests with multiplicity one, including repeated messages. -/
def unitRequests (rows : List (Interaction F)) : ℕ := rows.countP (·.mult == 1)

/-- A Boolean-gated pull contributes one negative unit precisely when enabled. -/
theorem signed_sum_pulls (rows : List (Interaction F))
    (pulls : ∀ i ∈ rows, i.mult = 0 ∨ i.Pull) :
    (rows.map Interaction.signedMult).sum = -(unitRequests rows : F) := by
  induction rows with
  | nil => simp [unitRequests]
  | cons row rest ih =>
    rw [List.map_cons,List.sum_cons,ih (fun i h => pulls i (List.mem_cons_of_mem _ h))]
    simp only [unitRequests,List.countP_cons]
    rcases pulls row List.mem_cons_self with off | ⟨dir,on⟩
    · cases dir : row.direction <;> simp [Interaction.signedMult,dir,off]
    · simp [Interaction.signedMult,dir,on]

/-- The representative of the provider's total field weight is the exact number of
active requests, even when individual providers' counts are noncanonical as a family. -/
theorem natural_request_count {p : ℕ} [Fact p.Prime] {providers requests : List (Interaction (ZMod p))}
    (balanced : LogUpBalanced (providers ++ requests)) (fits : (providers ++ requests).length < p)
    (pulls : ∀ i ∈ requests, i.mult = 0 ∨ i.Pull) :
    (providers.map Interaction.signedMult).sum.val = unitRequests requests := by
  have mass := balanced.signed_sum
  rw [List.map_append,List.sum_append,signed_sum_pulls requests pulls,← sub_eq_add_neg,sub_eq_zero] at mass
  have small : unitRequests requests < p := by
    have bound : unitRequests requests ≤ requests.length := List.countP_le_length
    simp only [List.length_append] at fits
    omega
  rw [mass]
  exact ZMod.val_natCast_of_lt small

end Clean.LogUpBalanced
