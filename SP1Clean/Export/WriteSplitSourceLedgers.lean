module

public import SP1Clean.Export.WritePointSourceCapacity
public import SP1Clean.Export.CheckedLedger
public import SP1Clean.Proofs.Completeness.WriteQuietLedgers
import SP1Clean.Proofs.Completeness.WriteCountedCost

/-! # Exact source ledger sizes of the spatial WRITE read block

There is one publisher occurrence for every original physical outgoing Memory site. Each
row of the point supplier, the quiet opening and the combined probe contributes one version
occurrence, including zero-weight padding in all three tables.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteMixedSourceTables

open Circuit Air.Flat Semantics Machine TraceGen Soundness FormalModel.Shard WitnessGeneration
open WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary

private theorem supply_versions (t : Table SP1Field) (registered : t.component = ReadbackSupply.component) :
    (t.interactionsWith versionChannel.toRaw).length = t.length := by
  simp only [Table.interactionsWith,registered,ReadbackSupply.version_values,List.length_flatMap,List.length_singleton,Table.length]
  simp

/-- Exact sizes on the real table constructors transport their signed balance to field fit and
opposite matches. Both pad bounds on observation queries are discharged by the packet compiler. -/
theorem checked_point_protocols {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (needed : Bool) (data : ProverData SP1Field) (hint : ProverHint SP1Field) (opens : List (QuietOpening.Inputs SP1Field)) (queries : List (Inputs SP1Field))
    (smallOpen : demandHeight opens.length ≤ 2^28) (smallQuery : demandHeight queries.length ≤ 2^28) :
    let keys := registerRequests needed
    let original := sourcesForKeys run routed data hint keys
    let sites := records original
    let physical := Counted.live sites
    ∀ requests hs ho hq,
      let supply := Counted.table (Counted.allocated physical requests) data hs
      let opening := QuietOpening.table source.sail.memory opens data ho
      let probe := WriteProbe.table queries data hq
      let receipts := AccessInventory.ledger original (sourcesForKeys_registered run routed data hint keys) supply
      let versions := supply.interactionsWith versionChannel.toRaw ++ opening.interactionsWith versionChannel.toRaw ++
        probe.interactionsWith versionChannel.toRaw
      LogUpBalanced receipts → LogUpBalanced versions →
        CheckedLedger receipts (demandHeight physical.length + sites.length) ∧
        CheckedLedger versions (demandHeight physical.length + demandHeight opens.length + demandHeight queries.length) := by
  intro keys original sites physical requests hs ho hq supply opening probe receipts versions paid versionPaid
  have cap := point_source_capacity run routed needed data hint
  have sourceSize : supply.length = demandHeight physical.length := Counted.supply_height physical requests data hs
  have count : receipts.length = demandHeight physical.length + sites.length := by
    rw [AccessInventory.ledger_length original _ supply rfl,sourceSize]
    exact congrArg (demandHeight physical.length + ·) (records_length original (sourcesForKeys_registered run routed data hint keys)).symm
  have versionCount : versions.length = demandHeight physical.length + demandHeight opens.length + demandHeight queries.length := by
    simp only [versions,List.length_append,supply_versions supply rfl,sourceSize,opening,QuietOpening.table_versions,
      List.length_map,guardedRows_length,probe,WriteProbe.table_versions,← List.map_eq_flatMap,WriteProbe.physicalInputs_length]
  have supplyBound : demandHeight physical.length ≤ 2^30 := cap.2.1
  have versionBound : 2^30 + 2^28 + 2^28 < SP1Prime := by decide
  exact ⟨CheckedLedger.of_size_lt count cap.2.2 paid,CheckedLedger.of_size_lt versionCount (by omega) versionPaid⟩

end SP1Clean.Export.WriteMixedSourceTables
