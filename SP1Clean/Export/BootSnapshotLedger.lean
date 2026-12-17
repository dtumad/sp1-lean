module

public import SP1Clean.Export.BootHintSource
import SP1Clean.Export.BoundaryPayloadSourceCells
import SP1Clean.Export.SpatialHostBoundaryChecks
import SP1Clean.Export.SnapshotMembershipRegistry
import ToClean.Air.TableEvaluation

/-! # Outgoing snapshot membership in the complete boot ensemble

The register and RAM checkers each have one private bank. Projecting away the
resource and payload tables preserves their full signed ledgers and row arrays.
-/

public section

namespace SP1Clean.Export.BootExecution
open Circuit Air.Flat Semantics Soundness NativeShard NativeShard.SpatialReads
variable (ctx : InstalledAssembly.Context)

private abbrev ordered (w : EnsembleWitness (Payload.assembly ctx)) :=
  projectOrdered ctx (HintPeaks.readWitness ctx (Payload.project ctx w))

/-- Both outgoing membership protocols remain registered in the complete payload assembly. -/
theorem target_channel_registered (ram : Bool) : SnapshotMembership.channel ctx true ram ∈ (Payload.assembly ctx).channels := by
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (SnapshotMembership.registered ctx true ram))))))))

private theorem ordered_ledger (w : EnsembleWitness (Payload.assembly ctx)) (ram : Bool) :
    let ch := SnapshotMembership.channel ctx true ram
    (ordered ctx w).interactionsWith ch = w.interactionsWith ch := by
  intro ch
  have old := SnapshotMembership.registered ctx true ram
  have host : ch ∈ (HintPeaks.prior ctx).channels := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old))))
  have peaks : ch ∈ (Payload.prior ctx).channels := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ host)
  have off : ch ≠ (WriteProbe.versionChannel (p := SP1Prime)).toRaw := by
    apply ne_of_apply_ne RawChannel.name
    rw [SnapshotMembership.channel_name]
    cases ram <;> decide
  exact (projectOrdered_ledger ctx _ ch old off).trans ((HostResources.readObserver_ledger ctx _ ch old).trans
    ((HostResources.allocationObserver_ledger ctx _ ch).trans
      ((HintPeaks.project_ledger ctx _ ch host).trans (Payload.project_ledger ctx w ch peaks))))

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly HostResources.assembly
  Payload.assembly WriteSourceRegistry.base WriteSourceRegistry.withSources

private theorem ordered_rows (w : EnsembleWitness (Payload.assembly ctx)) (i : Fin 118) (other : 109 ≠ i.val) :
    ((ordered ctx w).tables[i.val]'(by rw [← EnsembleWitness.same_length,OrderedGaps.table_count]; exact i.isLt)).table =
      (w.tables[i.val]'(by rw [← w.same_length,Payload.table_count]; omega)).table := by
  let prior := Payload.project ctx w
  let read := HintPeaks.readWitness ctx prior
  let event := CumulativeInstallation.project (SpatialReads.withEventCounter ctx) (SpatialReads.dispatchSlot ctx) read
  have orderedRows := (SpatialReads.appended ctx).rows (projectSpatial ctx read)
    ⟨i.val,by rw [OrderedGaps.table_count]; exact i.isLt⟩
  have eventRows := ProgramCounterInstallation.project_rows (SpatialReads.assembly ctx) ctx.image (SpatialReads.programSlot ctx) event
    ⟨i.val,by rw [SpatialReads.table_count]; omega⟩
  have readRows := CumulativeInstallation.project_rows (SpatialReads.withEventCounter ctx) (SpatialReads.dispatchSlot ctx) read
    ⟨i.val,by rw [SpatialReads.withEventCounter_count]; omega⟩
  have priorRows := Payload.read_cells ctx prior ⟨i.val,by omega⟩ other
  let j : Fin (Payload.prior ctx).tables.length := ⟨i.val,by rw [HintPeaks.table_count]; omega⟩
  have markedRows := (Payload.preserved ctx).rows ((Payload.appended ctx).project w) j
  have finalRows := (Payload.appended ctx).rows w ⟨j.val,(Payload.preserved ctx).length ▸ j.isLt⟩
  exact orderedRows.trans (eventRows.trans (readRows.trans (priorRows.trans (markedRows.trans finalRows))))

/-- For every raw 130-table witness, the entire outgoing register or RAM membership
ledger consists of the original reader pulls followed by the corresponding bank. -/
theorem target_ledger (w : EnsembleWitness (Payload.assembly ctx)) (ram : Bool) :
    let ch := SnapshotMembership.channel ctx true ram
    w.interactionsWith ch = ((targetCheckSlot ctx ram).table w).interactionsWith ch ++
      ((targetMemorySlot ctx ram).table w).interactionsWith ch := by
  intro ch
  let left := TableSlot.ofGetElem? (SnapshotMembership.after_boundary ctx .check ram)
  let right := TableSlot.ofGetElem? (SnapshotMembership.after_boundary ctx .target ram)
  let old := ordered ctx w
  have pair := TableSlot.pair_ledger left right
    (by change SnapshotMembership.clientIndex true ram < SnapshotMembership.bankIndex true ram; cases ram <;> decide)
    old ch (SnapshotMembership.verifier ctx true ram _) (fun i nc nb =>
      SnapshotMembership.outside ctx true ram nc nb (List.getElem?_eq_getElem i.isLt))
  rw [← ordered_ledger ctx w ram,pair]
  apply congrArg₂ (· ++ ·)
  · apply Table.interactionsWith_eq_of_rows
    · exact ordered_rows ctx w ⟨left.index.val,by change SnapshotMembership.clientIndex true ram < 118; cases ram <;> decide⟩
        (by change 109 ≠ SnapshotMembership.clientIndex true ram; cases ram <;> decide)
    · rw [left.table_component,(targetCheckSlot ctx ram).table_component]
      rfl
  · apply Table.interactionsWith_eq_of_rows
    · exact ordered_rows ctx w ⟨right.index.val,by change SnapshotMembership.bankIndex true ram < 118; cases ram <;> decide⟩
        (by change 109 ≠ SnapshotMembership.bankIndex true ram; cases ram <;> decide)
    · rw [right.table_component,(targetMemorySlot ctx ram).table_component]
      rfl

end SP1Clean.Export.BootExecution
