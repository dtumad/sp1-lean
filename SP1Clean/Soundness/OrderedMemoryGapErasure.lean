module

public import SP1Clean.Soundness.OrderedMemoryGapLedger
import SP1Clean.Soundness.SnapshotMemoryRamConstraintScope
public import ToClean.Air.EnsembleProjection
import ToClean.Air.ExpressionScope

/-! # Erasing the gap count from an arbitrary spatial Memory table

The three incoming Memory components append one private count to each physical row.
Projecting its original prefix keeps the order, every inactive row, and every occurrence
on the original channels, regardless of the value in the final cell.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness.OrderedMemoryGapProviders

open Circuit Air.Flat Semantics Channels SnapshotMemoryEnsemble
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

private theorem old_width (s : MemorySnapshot) (id : TableId) :
    (viewFor (p := p) s id).component.width ≤ (component (p := p) s id).width := by
  change _ ≤ ((viewFor s id).component.width + 1)
  omega

private theorem fixed (s : MemorySnapshot) (id : TableId) :
    (viewFor (p := p) s id).component.FixedRowsMatch = (component (p := p) s id).FixedRowsMatch := by
  cases id <;> rfl

/-- Erase exactly the last physical cell on every row of the widened incoming Memory table. -/
@[expose] def eraseCount (s : MemorySnapshot) (id : TableId) (t : Table (ZMod p)) (selected : t.component = component s id) : Table (ZMod p) :=
  t.projectPrefix (viewFor s id).component (by exact selected ▸ old_width s id) (by exact selected ▸ fixed s id)

/-- The erasure maps the same physical list, retaining duplicates, padding and table height. -/
theorem eraseCount_rows (s : MemorySnapshot) (id : TableId) (t : Table (ZMod p)) (selected) :
    (eraseCount s id t selected).table = t.table.map (·.extract 0 (viewFor (p := p) s id).component.width) := rfl

private theorem original_lookups (s : MemorySnapshot) (id : TableId) :
    (viewFor (p := p) s id).component.operations.lookups = [] := by
  cases id with
  | registers =>
    simp only [viewFor,registerView,OrderedMemoryEnsemble.providerView,Component.lookups_eq,
      Component.rowOperations,OrderedMemoryProvider.circuit,Guarded.circuit]
    exact Guarded.main_lookups _ _ _ _
  | ram =>
    simp only [viewFor,ramView,OrderedMemoryEnsemble.providerView,Component.lookups_eq,
      Component.rowOperations,OrderedMemoryProvider.circuit,Guarded.circuit]
    exact Guarded.main_lookups _ _ _ _
  | terminal =>
    simp [viewFor,terminalView,OrderedMemoryEnsemble.terminalView,Component.lookups_eq,
      Component.rowOperations,OrderedBoundaryEnd.circuit,circuit_norm]

/-- Truncating the added gap count preserves every original row constraint under the
canonical data of the projected table, for any accepted widened table. -/
theorem eraseCount_constraints (s : MemorySnapshot) (id : TableId) (t : Table (ZMod p))
    (selected : t.component = component s id) (checked : t.Constraints) :
    (eraseCount s id t selected).Constraints := by
  let old := (viewFor (p := p) s id).component
  have scope : Backends.expressionsBadVariable old.width old.operations.constraints = none := by
    cases id with
    | registers => exact register_constraint_scope s
    | ram => exact ram_constraint_scope s
    | terminal => exact terminal_constraint_scope s
  intro cells present
  rw [eraseCount_rows] at present
  obtain ⟨wide,member,rfl⟩ := List.mem_map.mp present
  have valid := checked wide member
  rw [selected] at valid
  apply Backends.constraints_extract wide t.data (eraseCount s id t selected).data (original_lookups s id) scope
  simpa only [Table.environment,Operations.ConstraintsHold,constraints,lookups] using valid

private theorem row_ledger (s : MemorySnapshot) (id : TableId) (row : Array (ZMod p)) (data data' : ProverData (ZMod p))
    (ch : RawChannel (ZMod p)) :
    let old := (viewFor (p := p) s id).component
    old.operations.interactionValuesWith ch (Environment.fromArray (row.extract 0 old.width) data') =
      old.operations.interactionValuesWith ch (Environment.fromArray row data) := by
  intro old
  apply List.map_congr_left
  intro i used
  apply Backends.interaction_eval_extract
  have scope := SnapshotMemoryEnsemble.interaction_scope (p := p) s id
  apply List.findSome?_eq_none_iff.mpr
  intro e mem
  exact List.findSome?_eq_none_iff.mp scope _ (List.mem_flatMap.mpr ⟨i,List.mem_of_mem_filter used,mem⟩)

/-- Narrowing a source row preserves both ordered rank words and their shared gate,
independently of the data attached to the receiving table. -/
theorem eraseCount_edge (s : MemorySnapshot) (id : TableId) (row : Array (ZMod p))
    (data data' : ProverData (ZMod p)) :
    let view := viewFor (p := p) s id
    let old := Environment.fromArray (row.extract 0 view.component.width) data'
    let wide := Environment.fromArray row data
    old view.activity = wide view.activity ∧ view.edge old = view.edge wide := by
  intro view old wide
  have same := row_ledger s id row data data' (OrderedBoundary.channel channelName).toRaw
  change view.component.operations.interactionValuesWith _ old = view.component.operations.interactionValuesWith _ wide at same
  rw [view.interactions,view.interactions] at same
  obtain ⟨first,last,_⟩ := List.cons.inj same |>.imp_right List.cons.inj
  exact ⟨congrArg Interaction.mult first,Prod.ext
    (ProvableType.toElements_inj_iff.mp (Vector.toArray_inj.mp (congrArg Interaction.msg first)))
    (ProvableType.toElements_inj_iff.mp (Vector.toArray_inj.mp (congrArg Interaction.msg last)))⟩

/-- The complete evaluated interaction list on each retained channel agrees under erasure. -/
theorem eraseCount_ledger (s : MemorySnapshot) (id : TableId) (t : Table (ZMod p)) (selected)
    (ch : RawChannel (ZMod p)) (other : ch ≠ OrderedMemoryGap.channel.toRaw) :
    (eraseCount s id t selected).interactionsWith ch = t.interactionsWith ch := by
  let old := (viewFor (p := p) s id).component
  let narrow := eraseCount s id t selected
  change (t.table.map (·.extract 0 old.width)).flatMap (fun row => old.operations.interactionValuesWith ch (Environment.fromArray row narrow.data)) =
    t.table.flatMap (fun row => t.component.operations.interactionValuesWith ch (Environment.fromArray row t.data))
  rw [List.flatMap_map,selected]
  apply List.flatMap_congr
  intro row _
  exact (row_ledger s id row t.data narrow.data ch).trans (congrArg (List.map (AbstractInteraction.eval (Environment.fromArray row t.data)))
    (interactions s id ch other)).symm

private def record (s : MemorySnapshot) (id : TableId) (env : Environment (ZMod p)) : Option (ZMod p × MemoryMsg (ZMod p)) :=
  (recordFor s id env).map fun msg => (env (viewFor s id).activity,msg)

private theorem row_record (s : MemorySnapshot) (id : TableId) (row : Array (ZMod p)) (data data' : ProverData (ZMod p)) :
    let old := (viewFor (p := p) s id).component
    record s id (Environment.fromArray (row.extract 0 old.width) data') = record s id (Environment.fromArray row data) := by
  intro old
  let a := Environment.fromArray (row.extract 0 old.width) data'
  let b := Environment.fromArray row data
  have same := row_ledger s id row data data' memoryChannel.toRaw
  change old.operations.interactionValuesWith _ a = old.operations.interactionValuesWith _ b at same
  rw [show old.operations.interactionValuesWith _ a = _ from recordFor_interactions s id a,
    show old.operations.interactionValuesWith _ b = _ from recordFor_interactions s id b] at same
  change record s id a = record s id b
  unfold record
  cases ha : recordFor s id a <;> cases hb : recordFor s id b <;> simp only [ha,hb,Option.toList_some,Option.toList_none,
    List.map_cons,List.map_nil,List.cons.injEq,and_true,List.cons_ne_nil,reduceCtorEq,Option.map_none,Option.map_some] at same ⊢
  exact congrArg some (Prod.ext (congrArg Interaction.mult same)
    (ProvableType.toElements_inj_iff.mp (Vector.toArray_inj.mp (congrArg Interaction.msg same))))

/-- Every decoded physical record and its gate are unchanged. A terminal row remains a hole. -/
theorem eraseCount_records (s : MemorySnapshot) (id : TableId) (t : Table (ZMod p)) (selected) :
    let narrow := eraseCount s id t selected
    narrow.table.map (fun row => (recordFor s id (narrow.environment row)).map fun msg =>
      ((narrow.environment row) (viewFor s id).activity,msg)) =
    t.table.map (fun row => (recordFor s id (t.environment row)).map fun msg =>
      ((t.environment row) (viewFor s id).activity,msg)) := by
  intro narrow
  change (t.table.map (·.extract 0 (viewFor (p := p) s id).component.width)).map (fun r => record s id (narrow.environment r)) =
    t.table.map (fun r => record s id (t.environment r))
  rw [List.map_map]
  exact List.map_congr_left fun row _ => row_record s id row t.data narrow.data

end SP1Clean.Soundness.OrderedMemoryGapProviders
