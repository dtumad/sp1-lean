module

public import SP1Clean.Export.WritePointRouting
import SP1Clean.Proofs.Completeness.OrderedMemoryGapCapacity
import SP1Clean.Export.WriteMixedSupplyCapacity
import SP1Clean.Proofs.Completeness.WriteCountedCost

/-! # Physical costs of the original temporal WRITE readback publishers

Original instruction, syscall and refresh sites are paid by the execution length. Continuing
HINT_READ words use the released write-byte charge, while final HINT words use one row per
call. The boundary finalizers index only genuine Memory keys and the optional x12 key.
-/

public section

open Clean

namespace SP1Clean.Export.WriteMixedSourceTables

open Circuit Air.Flat Semantics Machine TraceGen Soundness FormalModel.Shard WitnessGeneration
open WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary

/-- Per-family physical occurrence ceilings after padding each original publisher. -/
private def sourceSites : Source → ℕ
  | .ordinary _ | .host .ecall => 3 * 2^21
  | .host (.word false) => 2^28
  | .host (.word true) => 2^21
  | .refresh => 2^23
  | .finalizer false => 2^5
  | .finalizer true => 2^29

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (needed : Bool) (data : ProverData SP1Field) (hint : ProverHint SP1Field)

private theorem pointSites_le (id : Source) :
    (sourcesForKeys run routed data hint (registerRequests needed) id).length * perRow (p := SP1Prime) id ≤ sourceSites id := by
  obtain ⟨_,gen,size⟩ := admissibleExecution_routeMixedRows run.1
  have size : rows.length = events.length := Option.some.inj (routed.symm.trans gen) ▸ size
  have eventsCap := run.1.2.2.1 .events
  rw [run.1.1.2.resources_events] at eventsCap
  change events.length ≤ 2^21 at eventsCap
  cases id with
  | ordinary id =>
    rw [sourcesForKeys_later run routed data hint _ _ (by change 6 ≤ 7 + _; omega),table,InstalledInstructionTables.table_length]
    have count := ((EventBuckets.length_le (rows.filterMap MixedCompiledRow.ordinaryObservation?) id).trans
      (List.length_filterMap_le ..)).trans (size ▸ eventsCap)
    have height := demandHeight_le_pow (exponent := 21) count
    exact (Nat.mul_le_mul height (OrdinarySources.accessCount_bounds id).2).trans_eq (by decide : 2^21 * 3 = 3 * 2^21)
  | host family =>
    cases family with
    | ecall =>
      rw [sourcesForKeys_later run routed data hint _ _ (by decide),table,MixedSyscallTable.table_length]
      have count := (List.length_filterMap_le (MixedCompiledRow.syscallInput? (p := SP1Prime)) rows).trans (size ▸ eventsCap)
      have height := demandHeight_le_pow (exponent := 21) count
      change _ * 3 ≤ 3 * 2^21
      omega
    | word last =>
      rw [sourcesForKeys_later run routed data hint _ _ (by cases last <;> decide),table,HintReadTransfers.wordTable_length,
        HintReadTransfers.selected_length run.1 last]
      cases last with
      | true =>
        simp only [perRow,sourceSites,Nat.mul_one,ite_true]
        exact demandHeight_le_pow (exponent := 21) ((List.length_filterMap_le ..).trans eventsCap)
      | false =>
        simp only [perRow,sourceSites,Nat.mul_one,Bool.false_eq_true,ite_false]
        have paid := run.1.2.2.1 .writeBytes
        rw [HintReadDemand.writeBytes run.1.1.2] at paid
        change 8 * _ ≤ SP1Prime - 1 at paid
        have budget : SP1Prime - 1 < 8 * 2^28 := by decide
        apply demandHeight_le_pow (exponent := 28)
        omega
  | refresh =>
    obtain ⟨inputs,bumped,_,memory,_,_,_⟩ := admissibleExecution_mixedBumpInventory run.1
    rw [routeBumpInputs?,routed,Option.map_some] at bumped
    obtain rfl := Option.some.inj bumped
    rw [sourcesForKeys_later run routed data hint _ _ (by decide),table,InstalledAssembly.bumpTables_registerLength]
    simp only [perRow,sourceSites,Nat.mul_one]
    apply demandHeight_le_pow (exponent := 23)
    omega
  | finalizer ram =>
    have bounds := terminal_native_heights run.1 routed needed data hint
    simp only [sourcesForKeys,sourceTables,perRow,finalTable_length,Nat.mul_one]
    cases ram with
    | false => exact bounds.1
    | true => exact bounds.2

/-- The 31 source ledgers plus the padded supply table fit together at native limits. The
supplier height also leaves room for both the weighted openings and the single probe table. -/
theorem point_source_capacity :
    let sites := records (sourcesForKeys run routed data hint (registerRequests needed))
    let supplier := demandHeight (Counted.live sites).length
    sites.length ≤ 979_370_016 ∧ supplier ≤ 2^30 ∧ supplier + sites.length < SP1Prime := by
  intro sites supplier
  have size : sites.length ≤ 979_370_016 := by
    rw [show sites.length = _ from records_length _ (sourcesForKeys_registered run routed data hint _)]
    exact (List.sum_le_sum (fun id _ => pointSites_le run routed needed data hint id)).trans
      (by decide : (sources.map sourceSites).sum ≤ 979_370_016)
  have live : (Counted.live sites).length ≤ sites.length := by
    simpa only [Counted.live,List.length_map] using (List.length_filter_le (fun r : SP1Field × Readback SP1Field => r.1 = 1) sites)
  have hs : supplier ≤ 2^30 := demandHeight_le_pow (live.trans (size.trans (by decide)))
  have budget : 2^30 + 979_370_016 < SP1Prime := by decide
  exact ⟨size,hs,(Nat.add_le_add hs size).trans_lt budget⟩

end SP1Clean.Export.WriteMixedSourceTables
