module

public import SP1Clean.Export.HintOccupancySourceFunding
public import SP1Clean.Export.CheckedLedger
public import SP1Clean.Proofs.Completeness.HintOccupancyCounts
public import SP1Clean.Proofs.Completeness.HintOccupancyTables

/-! # Funding all physical suffix receipts from one admitted segment

The fixed table supplies the original parents and each fresh table row issues only
its actual child fanout. Both source and receiver include every padding occurrence.
The original allocator and the fresh receiver also match ticket for ticket.
-/

public section

open Clean hiding Table Step

namespace SP1Clean.Export.HintOccupancy
open Circuit Air.Flat Semantics Semantics.HintQueue Machine FormalModel.Shard TraceGen WriteEffects.Witness WitnessGeneration HintNodeOccupancy

variable {limits : ResourceLimits} {image : ProgramImage} {src dst : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution limits SP1Prime image src dst events) (native : limits.LE (.native SP1Prime))
    (readers : WriteAllocation.Readers) {entries : List Entry} (collected : native? image src events readers = some entries)
    {last : Store × ℕ} (finish : storeAfter? (policy SP1Prime image) image.program src.realize events (ofList src.host.io.hints) = some last)

/-- The pointer pass neither drops nor duplicates any mandatory fresh check. -/
theorem fresh_height (store : Store) (rows : List (WriteAllocation.Step SP1Field)) :
    demandHeight (populateSteps store rows).length = demandHeight rows.length := by simp [populateSteps]

include run native readers collected in
theorem fresh_fits {store : Store} : demandHeight (populateSteps store (inputs entries).nodes).length ≤ UInt64.size := by
  rw [fresh_height]
  exact (demandHeight_le_pow ((native_node_count (run.mono native) readers collected).trans
    (native_word_capacity (run.mono native) readers collected))).trans (show 2^29 ≤ UInt64.size by decide)

/-- The second appended table uses the actual original allocation records. -/
@[expose] def freshFor (data : ProverData SP1Field) (store : Store) : Table SP1Field :=
  compiledTable limits (populateSteps store (inputs entries).nodes) data (fresh_fits run native readers collected)

include finish in
theorem freshFor_checked (data : ProverData SP1Field) :
    (freshFor run native readers collected data last.1).Constraints ∧ (freshFor run native readers collected data last.1).Guarantees := by
  apply compiledTable_valid
  exact native_steps_valid run native readers collected finish

/-- The mandatory unit publications at all original guarded allocation rows. -/
@[expose] def tickets (entries : List Entry) : List (Interaction SP1Field) :=
  (guardedRows (inputs entries).nodes).map (fun r => nodeTicket.pushedIfValue r.2 r.1.node.node)

include run native readers collected in
theorem ticket_checked (data : ProverData SP1Field) (store : Store) :
    CheckedLedger (tickets entries ++ (freshFor run native readers collected data store).interactionsWith nodeTicket.toRaw)
      (2 * demandHeight (inputs entries).nodes.length) := by
  change CheckedLedger (_ ++ (compiledTable limits (populateSteps store _) data _).interactionsWith _) _
  rw [compiled_ticket_sites]
  have small := demandHeight_le_pow ((native_node_count (run.mono native) readers collected).trans (native_word_capacity (run.mono native) readers collected))
  apply CheckedLedger.of_size_lt
  · simp only [tickets,List.length_append,List.length_map,guardedRows_length,fresh_height]; omega
  · have room : 2 * 2^29 < SP1Prime := by decide
    omega
  · intro m
    rw [balanceOf_append,tickets,guarded_push_sum nodeTicket _ (fun r : WriteAllocation.Step SP1Field => r.node.node),guarded_pull_sum nodeTicket _ Step.node,populateSteps_tickets]
    have paid := nodeTicket.logUp_unit_of_perm (List.Perm.refl ((inputs entries).nodes.map (·.node.node))) m
    rwa [balanceOf_append] at paid

include finish in
/-- Full counted signed balance and strict field fit for the entire occupancy channel. -/
theorem occupancy_checked (data : ProverData SP1Field) :
    let fixed :=  sourceTableFor src.host.io.hints entries data (sourceEncodable_of_admissible (run.mono native))
    let added := freshFor run native readers collected data last.1
    CheckedLedger (fixed.interactionsWith channel.toRaw ++ added.interactionsWith channel.toRaw)
      ((HintNodeOccupancy.sourceTable (p := SP1Prime) src.host.io.hints).height + 2 * demandHeight (inputs entries).nodes.length) := by
  intro fixed added
  let rows := populateSteps last.1 (inputs entries).nodes
  let all := requests last.1 (inputs entries).nodes
  let incoming := all.filter (fun r => decide (Address.toNat r.pointer ≤ src.host.io.hints.length))
  let newly := all.filter (fun r => decide (src.host.io.hints.length < Address.toNat r.pointer))
  let found := rows.map (fun r => channel.pushedIfValue r.readers r.child)
  obtain ⟨_,_,_,fixedCount,fixedPaid⟩ := sourceTableFor_checked (run.mono native) entries data
  have original : sourceReads src.host.io.hints entries = incoming := native_fixed_requests (run.mono native) readers collected finish
  have occurrence : added.interactionsWith channel.toRaw = (compiledTable limits rows data _).interactionsWith channel.toRaw := rfl
  apply CheckedLedger.of_size_lt
  · rw [List.length_append,fixedCount,occurrence,compiled_occupancy_count,fresh_height]
  · exact occupancy_sites_fit (run.mono native) readers collected
  · intro m
    have left := fixedPaid m
    rw [original,balanceOf_append] at left
    have right : balanceOf (found ++ newly.map channel.pulledValue) m = 0 := native_fresh_paid (run.mono native) readers collected finish m
    rw [balanceOf_append] at right
    have groups : (incoming.map channel.pulledValue ++ newly.map channel.pulledValue).Perm (all.map channel.pulledValue) := by
      have both := (List.filter_append_perm (fun r : Receipt SP1Field => decide (Address.toNat r.pointer ≤ src.host.io.hints.length)) all).map channel.pulledValue
      simpa only [List.map_append,← decide_not,Nat.not_le] using both
    rw [balanceOf_append,occurrence,compiled_occupancy_sum,balanceOf_append,populated_parents,← balanceOf_perm groups,balanceOf_append]
    change balanceOf (fixed.interactionsWith _) m + (balanceOf (incoming.map _) m + balanceOf (newly.map _) m + balanceOf found m) = 0
    linear_combination left + right

end SP1Clean.Export.HintOccupancy
