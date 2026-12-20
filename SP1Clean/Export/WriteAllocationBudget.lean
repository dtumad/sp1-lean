module

public import SP1Clean.Export.WriteAllocationStoreBinding
public import SP1Clean.Native.Operations.CumulativeBudget
import SP1Clean.Export.WriteAllocationFrontier

/-! # The immutable queue frontier as a native allocation meter

Every active allocation step creates exactly one permanent node. The terminal frontier
stays in the physical address range even if the last allocating call returned no buffers.
Its difference from the incoming inventory can consequently be compared with any
natural public allocation ceiling using the existing cumulative terminal.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Semantics Semantics.HintQueue Soundness WriteAllocation HostHintQueue

variable {image : ProgramImage} {source target : ExecutionSnapshot}

private theorem preserves_walk {Row State : Type*} {edge : Row → State × State} {P : State → Prop}
    {a b : State} {rows : List Row} (walk : Multiset.Walk.IsWalk edge a b rows)
    (start : P a) (step : ∀ r ∈ rows, P (edge r).1 → P (edge r).2) : P b := by
  induction rows generalizing a with
  | nil => exact (show a = b from walk) ▸ start
  | cons r rs ih =>
    obtain ⟨atRow,rest⟩ := walk
    exact ih rest (step r List.mem_cons_self (atRow ▸ start)) (fun s live => step s (List.mem_cons_of_mem r live))

/-- Each limb of the sealed permanent frontier is canonical. Nonallocating rows preserve
the previous limbs and genuine allocation steps produce a canonical fresh identity. -/
theorem native_sealed_frontier_bounded (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    Address.Bounded (finalQueue (observed w)).allocated := by
  obtain ⟨ops,allOps,walk,_⟩ := native_ordered_queue w checked fit raw
  obtain ⟨batches,paired,used⟩ := native_matched_allocations w checked fit raw
  have valid := (allocation_endpoints w checked fit raw).2
  apply preserves_walk (P := fun (s : State SP1Field) => Address.Bounded s.allocated) walk (Address.bounded_ofNat _)
  intro op member before
  have belongs := allOps.mem_iff.mp member
  cases op with
  | inl h =>
    have live : h ∈ hintHandlerRows (observed w) := by simpa [queueOperations] using belongs
    exact (handler_facts _ ((observed_constraints w).mp checked) h live).2 ▸ before
  | inr o =>
    have live : o ∈ (allocationInputs (observed w)).1 := by simpa [queueOperations] using belongs
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp live
    have hb : i < batches.length := paired.length_eq ▸ hi
    have batch := (paired.get hi hb).1
    rw [show ((allocationInputs (observed w)).1).get ⟨i,hi⟩ = o from eq] at batch
    apply preserves_walk (P := fun (r : Cursor SP1Field) => Address.Bounded r.state.allocated) batch before
    intro r inBatch _
    have v := valid r (used.mem_iff.mp (List.mem_flatten.mpr ⟨_,List.getElem_mem hb,inBatch⟩))
    exact v.2.1.2.2.2.2.1.1

/-- The terminal includes the entire incoming inventory and one fresh identity for
each active allocator step, independent of subsequent pops. -/
theorem native_sealed_allocation_count (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    Address.toNat (finalQueue (observed w)).allocated = source.host.io.hints.length + (allocationInputs (observed w)).2.length := by
  obtain ⟨rows,used,_,last⟩ := native_allocation_frontier w checked fit raw
  rw [(native_initial_frontier w fit raw).2,ofList_size,used.length_eq] at last
  exact last

/-- Applying the standard saturating terminal to the private seal bounds exactly the
number of new nodes, including at ceilings wider than the physical address encoding. -/
theorem native_allocation_terminal_iff (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) (limit : ℕ) :
    CumulativeBudget.Spec (source.host.io.hints.length + limit) (finalQueue (observed w)).allocated ↔
      (allocationInputs (observed w)).2.length ≤ limit := by
  rw [CumulativeBudget.Spec,native_sealed_allocation_count w checked fit raw,Nat.add_le_add_iff_left]
  exact and_iff_right (native_sealed_frontier_bounded w checked fit raw)

end SP1Clean.Export.WriteObservationAssembly
