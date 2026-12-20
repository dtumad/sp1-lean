module

public import SP1Clean.Export.SpatialHostResourceCompleteness
public import SP1Clean.Export.SpatialAllocationSeal
public import SP1Clean.Proofs.Completeness.HintAllocationSeal
import SP1Clean.Proofs.Completeness.HintQueueSnapshot
import ToClean.Air.TableEvaluation

/-! # Fund the public allocation ceiling on the canonical mixed witness

The generated persistent store has exactly its incoming size plus the sum of the real
allocation costs. Use that state to widen the existing seal. Every funded protocol,
the concrete Byte and Program occurrence ceilings, and the canonical header carry over
from the same witness by exact ordered ledger equality.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat Semantics FormalModel.Shard Machine Soundness TraceGen WriteObservationAssembly HostHintSnapshot
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly

private theorem generated_frontier {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    let run := execution.1.1.mono (InstalledAssembly.nativeBounds preset)
    CumulativeBudget.Spec (allocationLimit ctx) (outgoingState (ctx := ctx) run).allocated := by
  intro run
  let c := HintQueueReaders.finalCursor run
  obtain ⟨other,_,done,size,_⟩ := admissibleExecution_hintSnapshot run
  have same : other = c := Option.some.inj (done.symm.trans (HintQueueReaders.finalCursor_done run))
  subst other
  have width := (HintQueueReaders.native_store_sizes run (HintQueueReaders.finalCursor_done run)).1
  change CumulativeBudget.Spec _ (Address.ofNat c.1.size)
  exact (CumulativeBudget.terminal_iff _ _ width).mpr (size.trans_le (Nat.add_le_add_left (execution.1.1.2.2.1 .allocatedHints) _))

/-- Widen the existing outgoing queue seal at the retained private cursor. -/
@[expose] def sealWitness (prior : EnsembleWitness (assembly ctx)) (state : HostHintQueue.State SP1Field) : EnsembleWitness (withAllocationLimit ctx) :=
  let wide := Seal.Allocations.tableFor ctx.target.host.io.hints (allocationLimit ctx) state (.empty SP1Field)
  (sealSlot ctx).installTable (after := allocationSeal ctx) rfl (seal_channels ctx) prior wide rfl

/-- Compile the allocation-bound ensemble using the actual sparse pass's private queue state. -/
@[expose] def allocationWitness? {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) : Option (EnsembleWitness (withAllocationLimit ctx)) :=
  (resourceWitness? ctx execution preset).map fun prior =>
    sealWitness ctx prior (SparseTape.endQueue (SparseTape.observedRows execution preset).outgoing.1)

private theorem privateState {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    SparseTape.endQueue (SparseTape.observedRows execution preset).outgoing.1 =
      outgoingState (ctx := ctx) (execution.1.1.mono (InstalledAssembly.nativeBounds preset)) := by
  let run := execution.1.1.mono (InstalledAssembly.nativeBounds preset)
  obtain ⟨rows,route,_⟩ := admissibleExecution_routeMixedRows run
  obtain ⟨groups,out,pass,ending,_⟩ := SparseTape.retirements?_of_admissible run route
  have same := congrArg Prod.snd (Option.some.inj ((SparseTape.observedRows_retirements execution preset).symm.trans pass))
  change (SparseTape.observedRows execution preset).outgoing = out at same
  rw [same]
  exact SparseTape.endQueue_eq run ending

/-- Generate one witness satisfying every installed physical constraint on the allocation-bound
123-table verifier and the entire compiler funding registry at its actual channel occurrences. -/
theorem allocation_compiled_witness {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    let run := execution.1.1.mono (InstalledAssembly.nativeBounds preset)
    ∃ w : EnsembleWitness (withAllocationLimit ctx), CompilerFunding ctx w ∧ allocationWitness? ctx execution preset = some w ∧
      AllocatorOrigin run (.empty SP1Field) ((w.tables.map Table.table)[114]?) := by
  intro run
  let state := outgoingState (ctx := ctx) run
  let data := ProverData.empty SP1Field
  let hints := ctx.target.host.io.hints
  obtain ⟨prior,made,funded,origin,nodes⟩ := compiled_sealed_witness ctx execution preset
  let rawSeal := Seal.tableFor hints state data
  let wide := Seal.Allocations.tableFor hints (allocationLimit ctx) state data
  have valid := Seal.Allocations.tableFor_valid hints (allocationLimit ctx) state data (generated_frontier ctx execution preset)
  have cells : ((sealSlot ctx).table prior).table = rawSeal.table := by
    change (prior.tables.map Table.table)[(sealSlot ctx).index.val]? = some rawSeal.table at origin
    rw [(sealSlot ctx).rows_lookup prior] at origin
    exact Option.some.inj origin
  let full : EnsembleWitness (withAllocationLimit ctx) := (sealSlot ctx).installTable (after := allocationSeal ctx) rfl (seal_channels ctx) prior wide rfl
  have ledger (ch : RawChannel SP1Field) : full.interactionsWith ch = prior.interactionsWith ch := by
    apply (sealSlot ctx).installTable_ledger (after := allocationSeal ctx) rfl (seal_channels ctx)
    have old := Table.interactionsWith_eq_of_rows ((sealSlot ctx).table prior) rawSeal ch cells (by rw [(sealSlot ctx).table_component]; rfl)
    exact (Seal.Allocations.tableFor_ledger hints (allocationLimit ctx) state data ch).trans old.symm
  have checked := (sealSlot ctx).installTable_checked (after := allocationSeal ctx) rfl (seal_channels ctx) (host_lookupFree ctx)
    prior wide rfl (Seal.Allocations.lookups ..) funded.constraints valid
  have kept : (full.tables.map Table.table)[114]? = (prior.tables.map Table.table)[114]? := by
    simp only [full,TableSlot.installTable,EnsembleWitness.ofTables_tables,withDerivedData_map_table,List.map_set]
    exact List.getElem?_set_ne (by change (109 : ℕ) ≠ 114; decide)
  have computed : allocationWitness? ctx execution preset = some full := by
    rw [allocationWitness?,made,Option.map_some,privateState ctx execution preset]
    rfl
  refine ⟨full,⟨funded.header,checked,?_,?_,?_⟩,computed,kept ▸ nodes⟩
  · rw [ledger]; exact funded.byteSites
  · rw [ledger]; exact funded.programSites
  · intro ch listed
    rw [ledger]
    exact funded.channels ch listed

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
