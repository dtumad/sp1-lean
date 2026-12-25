module

import SP1Clean.Export.WriteAllocationCalls
public import SP1Clean.Export.WriteObserverSlotLedger
public import SP1Clean.Export.CheckedLedger
public import SP1Clean.Proofs.Completeness.WriteQueueTickets

/-! # Historical WRITE allocation tickets on the installed native observer -/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteObservationAssembly

open Circuit Air.Flat Semantics Machine WriteSourceRegistry WriteEffects WriteEffects.Witness FormalModel.Shard

/-- The complete verifier and physical observer have exactly the two original ticket sites. -/
theorem installed_queue_ticket_ledger {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
    (w : EnsembleWitness (base image source target final)) (suffix : List (Table SP1Field)) (reg : suffix.map Table.component = tables source target)
    (dispatches openings : Table SP1Field) (atDispatch : suffix[8]? = some dispatches) (atOpen : suffix[15]? = some openings) :
    (withPublicChecks (build w suffix reg)).interactionsWith queueEffectChannel.toRaw = dispatches.interactionsWith queueEffectChannel.toRaw ++ openings.interactionsWith queueEffectChannel.toRaw := by
  have registered : queueEffectChannel.toRaw ∈ channels := List.mem_of_getElem? (i := 12) rfl
  rw [withPublicChecks_ledger _ _ (protocol_installed _ _ _ _ queueEffectChannel.toRaw registered) (by decide),allocation_ticket_ledger,
    build_slot_ledger w suffix reg 8 dispatches atDispatch queueEffectChannel.toRaw,build_slot_ledger w suffix reg 15 openings atOpen queueEffectChannel.toRaw]

/-- The generated dispatch and allocator headers pay every direct and hook ticket, at the
independently padded site count derived from the same execution. -/
theorem installed_queue_tickets {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
    {events : List ExecutionEvent} (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    (readers : WriteAllocation.Readers) {entries : List Entry} (built : native? image source events readers = some entries)
    (data : ProverData SP1Field) (hd ho) (w : EnsembleWitness (base image source target final))
    (suffix : List (Table SP1Field)) (reg : suffix.map Table.component = tables source target)
    (atDispatch : suffix[8]? = some (dispatchTable (inputs entries).dispatches data hd))
    (atOpen : suffix[15]? = some (WriteAllocation.openTable (inputs entries).openings data ho)) :
    CheckedLedger ((withPublicChecks (build w suffix reg)).interactionsWith queueEffectChannel.toRaw) (queueTicketSites entries) := by
  rw [installed_queue_ticket_ledger w suffix reg _ _ atDispatch atOpen]
  obtain ⟨count,small,signed⟩ := queue_ticket_funding run readers built data hd ho
  exact CheckedLedger.of_size_lt count (small.trans_lt (by decide)) signed

end SP1Clean.Export.WriteObservationAssembly
