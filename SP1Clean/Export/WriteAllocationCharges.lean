module

import SP1Clean.Export.WriteAllocationBudget
public import SP1Clean.Export.WriteDirectCalls

/-! # Charging physical WRITE dispatches for immutable allocations

Dispatcher tickets partition the active allocated-node occurrences into exact batches.
The physical count is unchanged by row permutations, padding and zero-buffer hook replies.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Semantics Soundness WriteAllocation WriteEffects

attribute [local instance 2000] FiniteField.instDecidableEq
variable {image : ProgramImage} {source target : ExecutionSnapshot}

/-- The natural size encoded by a physical allocation ticket. -/
@[expose] def allocationTicketCount (t : QueueTicket SP1Field) : ℕ :=
  Address.toNat #v[t.direct + ((1 : SP1Field) - t.direct) * t.returned[0],((1 : SP1Field) - t.direct) * t.returned[1],((1 : SP1Field) - t.direct) * t.returned[2]]

/-- A physical WRITE contributes its ticket's batch size exactly when it allocates. -/
@[expose] def dispatchAllocations (d : Dispatch SP1Field) : ℕ :=
  if d.flags.direct + d.flags.hook = 1 then allocationTicketCount (d.ticket d.flags) else 0

private theorem gated_allocations (rows : List (Dispatch SP1Field × SP1Field)) (valid : ∀ r ∈ rows, IsBool r.2) :
    ((enabledInputs rows).map dispatchAllocations).sum =
      (((rows.filter (fun r => decide (ticketGate r = 1))).map fun r => allocationTicketCount (r.1.ticket r.1.flags))).sum := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have rest := ih (fun s live => valid s (List.mem_cons_of_mem r live))
    unfold enabledInputs at rest ⊢
    rcases valid r List.mem_cons_self with off | on
    · simpa [off,ticketGate] using rest
    · by_cases charged : r.1.flags.direct + r.1.flags.hook = 1
      · simpa [on,ticketGate,dispatchAllocations,charged,List.map_map,Function.comp_def] using
          congrArg (allocationTicketCount (r.1.ticket r.1.flags) + ·) rest
      · simpa [on,ticketGate,dispatchAllocations,charged,List.map_map,Function.comp_def] using rest

/-- The complete sum of charged dispatcher tickets is exactly the number of active
fresh-node rows in the immutable store, for any accepted native observer. -/
theorem native_dispatch_allocation_count (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    ((physicalDispatches (observed w)).map dispatchAllocations).sum = (allocationInputs (observed w)).2.length := by
  have charges := gated_allocations _ (fun r live => (native_dispatch_input_facts w checked fit raw r live).1)
  have ticket := ((native_allocation_tickets w checked fit raw).1.map allocationTicketCount).sum_eq
  simp only [allocatingDispatches,List.map_map,Function.comp_def] at ticket
  obtain ⟨batches,paired,used⟩ := native_matched_allocations w checked fit raw
  have sizes : ((allocationInputs (observed w)).1.map fun o => allocationTicketCount o.ticket) = batches.map List.length := by
    apply List.ext_getElem (by simpa only [List.length_map] using paired.length_eq)
    intro i hi hj
    have left : i < (allocationInputs (observed w)).1.length := by simpa only [List.length_map] using hi
    have right : i < batches.length := by simpa only [List.length_map] using hj
    simp only [List.getElem_map]
    exact (paired.get left right).2.symm
  exact charges.trans (ticket.trans ((congrArg List.sum sizes).trans ((List.length_flatten ..).symm.trans used.length_eq)))

end SP1Clean.Export.WriteObservationAssembly
