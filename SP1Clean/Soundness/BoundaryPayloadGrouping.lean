module

public import SP1Clean.Native.Operations.BoundaryPayloadClock

/-! # Recovering an atomic byte change from a balanced prefix ledger

Evaluate the checked ledger at one retirement clock. Each part contributes the
increase in its consumed or produced total. Internal prefix values cancel with
their exact multiplicities, leaving the totals issued by the terminal parts.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit

variable {p : ℕ} [Fact p.Prime]

private def amount {F} (produced : Bool) (cons prod : fields 3 F) : fields 3 F :=
  if produced then prod else cons

/-- Read one side of a prefix sum only at the selected retirement. -/
def Prefix.costAt (clock : fields 3 (ZMod p)) (produced : Bool) (s : Prefix (ZMod p)) : ℕ :=
  if s.clock = clock then Address.toNat (amount produced s.consumed s.produced) else 0

/-- Count the same side of each genuine contribution at that retirement. -/
def Contribution.costAt (clock : fields 3 (ZMod p)) (produced : Bool) (r : Contribution (ZMod p)) : ℕ :=
  if r.source.clock = clock then Address.toNat (amount produced r.consumed r.produced) else 0

private theorem cost_step (clock : fields 3 (ZMod p)) (side : Bool) (r : Part (ZMod p))
    (good : r.Valid) :
    r.next.costAt clock side = r.before.costAt clock side + r.receipt.costAt clock side := by
  obtain ⟨_,_,_,same,_,spent,made⟩ := good
  simp only [Prefix.costAt,Part.next,Contribution.costAt,same]
  by_cases atClock : r.receipt.source.clock = clock
  · simp only [atClock,ite_true]
    cases side
    · exact spent.2.2.2
    · exact made.2.2.2
  · simp [atClock]

private theorem sum_steps (clock : fields 3 (ZMod p)) (side : Bool) (parts : List (Part (ZMod p)))
    (valid : ∀ r ∈ parts, r.Valid) :
    (parts.map (fun r => r.next.costAt clock side)).sum =
      (parts.map (fun r => r.before.costAt clock side)).sum +
      (parts.map (fun r => r.receipt.costAt clock side)).sum := by
  induction parts with
  | nil => rfl
  | cons head tail ih =>
    have one := cost_step clock side head (valid _ (by simp))
    have rest := ih (fun r mem => valid r (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- The complete terminal total equals the sum of actual signed contributions at
each clock. The permutation can be taken directly from the physical unit ledgers. -/
theorem grouped_change (clock : fields 3 (ZMod p)) (side : Bool)
    (parts : List (Part (ZMod p))) (retirements : List (Retirement (ZMod p)))
    (valid : ∀ r ∈ parts, r.Valid)
    (balanced : (retirements.map Retirement.start ++ parts.map Part.next).Perm
      (retirements.map Retirement.summary ++ parts.map Part.before)) :
    (retirements.map (fun r => r.summary.costAt clock side)).sum =
      (parts.map (fun r => r.receipt.costAt clock side)).sum := by
  have same := (balanced.map (Prefix.costAt clock side)).sum_eq
  change ((retirements.map Retirement.start ++ parts.map Part.next).map (Prefix.costAt clock side)).sum =
    ((retirements.map Retirement.summary ++ parts.map Part.before).map (Prefix.costAt clock side)).sum at same
  have zero (r : Retirement (ZMod p)) : r.start.costAt clock side = 0 := by
    simp [Retirement.start,Prefix.costAt,amount,Address.toNat]
  have opening (rs : List (Retirement (ZMod p))) : (rs.map (fun r => r.start.costAt clock side)).sum = 0 := by
    induction rs with
    | nil => rfl
    | cons r rs ih => rw [List.map_cons,List.sum_cons,zero,ih,zero_add]
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,opening,zero_add] at same
  have total := sum_steps clock side parts valid
  omega

end SP1Clean.BoundaryPayload
