module

public import SP1Clean.Soundness.OrderedMemoryGapProviders
import SP1Clean.Soundness.SnapshotMemoryScope
public import ToClean.Air.PayloadReadCounts
public import ToClean.Air.GuardedDemandTable
import ToClean.Air.BuiltRowSuffix
import ToClean.Air.ExpressionScope

/-! # Funding quiet openings at the physical Memory source

The stock demand tally counts every quiet-opening pull. Only a final scalar is appended to
each physical register, RAM, or terminal row. Their original input columns keep the entire
table data, including its private source snapshot. Zero-count and padding rows are retained.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness.OrderedMemoryGapProviders

open Circuit Air.Flat Semantics SnapshotMemoryEnsemble

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- Clean's demand tally counts the actual opening rows selecting each four-limb edge pair. -/
@[expose] def count (reads : List (Edge (ZMod p))) : Edge (ZMod p) → ℕ :=
  ReaderCounts.byPayload (Row := ProvablePair Word Word) (OrderedMemoryGap.channel (p := p)) reads

omit [Fact (2^17 < p)] in
theorem count_eq (reads : List (Edge (ZMod p))) (edge : Edge (ZMod p)) :
    count reads edge = reads.countP (fun x => decide (x = edge)) :=
  ReaderCounts.byPayload_eq_count (Row := ProvablePair Word Word) (OrderedMemoryGap.channel (p := p)) _ _

private theorem prefix_push {F : Type} [FiniteField F] (row : Array F) (amount : F) {n : ℕ}
    (bound : n ≤ row.size) : rowPrefix n (row.push amount) = rowPrefix n row := by
  ext i hi
  simp only [rowPrefix,Vector.getElem_mk,List.getElem_toArray,List.getElem_ofFn,
    Array.getElem?_push_lt (lt_of_lt_of_le hi bound),Array.getElem?_eq_getElem (lt_of_lt_of_le hi bound)]

private theorem width (s : MemorySnapshot) (id : TableId) :
    (component (p := p) s id).width = (viewFor (p := p) s id).component.width + 1 :=
  CountedReceipt.width _ _ (fun _ _ => trivial) _ _

private def fundedRow (s : MemorySnapshot) (id : TableId) (data : ProverData (ZMod p))
    (weights : Edge (ZMod p) → ℕ) (row : Array (ZMod p)) : Array (ZMod p) :=
  let view := viewFor (p := p) s id
  row.push (weights (view.edge (Environment.fromArray row data)) : ZMod p)

/-- Attach the true reader count to each original physical row. Repeated readers share
the same count cell, while the original layout, row order, and data prefixes are retained. -/
def fundedTable (s : MemorySnapshot) (id : TableId) (t : Table (ZMod p))
    (same : t.component = (viewFor (p := p) s id).component) (reads : List (Edge (ZMod p))) : Table (ZMod p) where
  component := component s id
  table := t.table.map (fundedRow s id t.data (count reads))
  data := t.data
  uniform_width := by
    intro cells member
    obtain ⟨row,used,rfl⟩ := List.mem_map.mp member
    rw [width, ← same, ← t.uniform_width row used]
    exact Array.size_push _
  length_le := (List.length_map ..).trans_le t.length_le
  fixed_rows_match := by cases id <;> trivial
  data_consistent := by
    change t.data.tables (viewFor (p := p) s id).component.circuit.name (size (viewFor (p := p) s id).component.Input) = _
    have sourceWidth (row : Array (ZMod p)) (used : row ∈ t.table) :
        size (viewFor (p := p) s id).component.Input ≤ row.size := by
      rw [t.uniform_width row used,same,Component.width,GeneralFormalCircuit.size_eq]
      omega
    have preserved : (t.table.map (fundedRow s id t.data (count reads))).map
        (rowPrefix (size (viewFor (p := p) s id).component.Input)) =
        t.table.map (rowPrefix (size (viewFor (p := p) s id).component.Input)) := by
      rw [List.map_map]
      exact List.map_congr_left (fun row used => prefix_push _ _ (sourceWidth row used))
    change _ = ((t.table.map (fundedRow s id t.data (count reads))).map (rowPrefix _)).toArray
    rw [preserved, ← same]
    exact t.data_consistent

/-- Widening changes the record width while preserving the registered provider identity. -/
theorem fundedTable_component (s : MemorySnapshot) (id : TableId) (t : Table (ZMod p))
    (same : t.component = (viewFor (p := p) s id).component) (reads : List (Edge (ZMod p))) :
    (fundedTable s id t same reads).component = component s id := by rfl

/-- The added count column changes the width and preserves the full physical height. -/
theorem fundedTable_length (s : MemorySnapshot) (id : TableId) (t : Table (ZMod p))
    (same : t.component = (viewFor (p := p) s id).component) (reads : List (Edge (ZMod p))) :
    (fundedTable s id t same reads).length = t.length := by
  exact List.length_map _

omit [Fact (2^17 < p)] in
private theorem input_push (c : Component (ZMod p)) (row : Array (ZMod p)) (amount : ZMod p)
    (data : ProverData (ZMod p)) (bound : c.width = row.size) :
    c.rowInput (Environment.fromArray (row.push amount) data) = c.rowInput (Environment.fromArray row data) := by
  simp only [Component.rowInput,valueFromOffset_fromArray]
  rw [prefix_push _ _ (by rw [← bound, Component.width, GeneralFormalCircuit.size_eq]; omega : size c.Input ≤ row.size)]

/-- The rank payload decoded from the original typed input. -/
@[expose] def inputEdge (s : MemorySnapshot) (id : TableId) :
    (viewFor (p := p) s id).component.Input (ZMod p) → Edge (ZMod p) :=
  match id with
  | .registers => fun i => (i.1.link.previous,i.1.link.current)
  | .ram => fun i => (i.1.link.previous,i.1.link.current)
  | .terminal => fun i => (i.previous, OrderedMemoryEnsemble.endKey)

/-- Original ordered-provider selector, or one for the fixed terminal. -/
@[expose] def inputActivity (s : MemorySnapshot) (id : TableId) :
    (viewFor (p := p) s id).component.Input (ZMod p) → ZMod p :=
  match id with
  | .registers => fun i => i.2
  | .ram => fun i => i.2
  | .terminal => fun _ => 1

private theorem edge_input (s : MemorySnapshot) (id : TableId) (e : Environment (ZMod p)) :
    (viewFor (p := p) s id).edge e = inputEdge s id ((viewFor s id).component.rowInput e) := by
  cases id <;> rfl

private theorem activity_input (s : MemorySnapshot) (id : TableId) (e : Environment (ZMod p)) :
    e (viewFor (p := p) s id).activity = inputActivity s id ((viewFor s id).component.rowInput e) := by
  have selector (Payload : TypeMap) [ProvableType Payload] :
      e (varFromOffset (OrderedMemoryProvider.RowInput Payload) 0).2 =
        (valueFromOffset (OrderedMemoryProvider.RowInput Payload) 0 e).2 := by
    rw [← eval_varFromOffset_valueFromOffset]
    simp only [circuit_norm]
  cases id with
  | registers =>
    simp only [viewFor,registerView,OrderedMemoryEnsemble.providerView,Component.rowInput,inputActivity]
    exact selector SnapshotRegisterProvider.Inputs
  | ram =>
    simp only [viewFor,ramView,OrderedMemoryEnsemble.providerView,Component.rowInput,inputActivity]
    exact selector Word
  | terminal => rfl

private theorem same_edge (s : MemorySnapshot) (id : TableId) (env env' : Environment (ZMod p))
    (same : (viewFor s id).component.rowInput env = (viewFor s id).component.rowInput env') :
    (viewFor s id).edge env = (viewFor s id).edge env' ∧
      env (viewFor s id).activity = env' (viewFor s id).activity := by
  rw [edge_input,edge_input,activity_input,activity_input,same]
  exact ⟨rfl,rfl⟩

/-- The funded physical table emits exactly the demanded count at every active original
edge, with zero weight on every original padding row. -/
theorem fundedTable_ledger (s : MemorySnapshot) (id : TableId) (t : Table (ZMod p))
    (same : t.component = (viewFor (p := p) s id).component) (reads : List (Edge (ZMod p))) :
    (fundedTable s id t same reads).interactionsWith OrderedMemoryGap.channel.toRaw =
      t.table.map (fun r =>
        let e := t.environment r
        let v := viewFor (p := p) s id
        OrderedMemoryGap.channel.pushedIfValue (e v.activity * (count reads (v.edge e) : ZMod p)) (v.edge e)) := by
  unfold Table.interactionsWith
  change (t.table.map (fundedRow s id t.data (count reads))).flatMap
    (fun r => (component s id).operations.interactionValuesWith OrderedMemoryGap.channel.toRaw
      (Environment.fromArray r t.data)) = _
  rw [List.flatMap_map]
  simp only [row_gap,← List.map_eq_flatMap]
  apply List.map_congr_left
  intro row used
  let v := viewFor (p := p) s id
  let amount : ZMod p := (count reads (v.edge (t.environment row)) : ZMod p)
  have below : v.component.width = row.size := same ▸ (t.uniform_width row used).symm
  obtain ⟨edge,selector⟩ := same_edge s id _ _ (input_push v.component row amount t.data below)
  change OrderedMemoryGap.channel.pushedIfValue
      ((Environment.fromArray (row.push amount) t.data) v.activity *
        (row.push amount)[v.component.width]?.getD 0)
      (v.edge (Environment.fromArray (row.push amount) t.data)) = _
  rw [edge,selector,below,Array.getElem?_push_size]
  rfl

/-- Each original channel retains its literal evaluated ledger on the wider array.
Clean's scope check covers every original message limb and multiplicity before the count cell. -/
theorem fundedTable_preserves (s : MemorySnapshot) (id : TableId) (t : Table (ZMod p))
    (same : t.component = (viewFor (p := p) s id).component)
    (reads : List (Edge (ZMod p))) (ch : RawChannel (ZMod p))
    (different : ch ≠ OrderedMemoryGap.channel.toRaw) :
    (fundedTable s id t same reads).interactionsWith ch = t.interactionsWith ch := by
  have scope := SnapshotMemoryEnsemble.interaction_scope (p := p) s id
  dsimp only at scope
  rw [← same] at scope
  unfold Table.interactionsWith
  change (t.table.map (fun r => r.push (count reads ((viewFor s id).edge (t.environment r)) : ZMod p))).flatMap
      (fun r => (component s id).operations.interactionValuesWith ch (Environment.fromArray r t.data)) = _
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro row used
  simp only [Operations.interactionValuesWith,interactions s id ch different,← same]
  apply List.map_congr_left
  intro i inside
  have check : Backends.expressionsBadVariable t.component.width (i.mult :: i.msg.toList) = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro v member
    exact List.findSome?_eq_none_iff.mp scope _ (List.mem_flatMap.mpr ⟨i,List.mem_of_mem_filter inside,member⟩)
  let extended := row.push (count reads ((viewFor s id).edge (t.environment row)) : ZMod p)
  have original : extended.extract 0 t.component.width = row := by
    rw [← t.uniform_width row used]
    simp [extended]
  have value := Backends.interaction_eval_extract extended t.data t.data i check
  rw [original] at value
  exact value.symm

/-- The exact count ledger of a certified table built from the original typed inputs.
No multiplicity depends on a prover-selected reconstruction of the source rows. -/
theorem fundedInputs (s : MemorySnapshot) (id : TableId)
    (inputs : List ((viewFor (p := p) s id).component.Input (ZMod p))) (data : ProverData (ZMod p))
    (bound : inputs.length ≤ UInt64.size) (demand : ∀ rs, (viewFor (p := p) s id).component.FixedRowsMatch rs)
    (reads : List (Edge (ZMod p))) :
    let old := Table.ofInputs (viewFor (p := p) s id).component inputs data bound demand
    (fundedTable s id old rfl reads).interactionsWith OrderedMemoryGap.channel.toRaw =
      inputs.map (fun i => OrderedMemoryGap.channel.pushedIfValue
        (inputActivity s id i * (count reads (inputEdge s id i) : ZMod p)) (inputEdge s id i)) := by
  intro old
  refine (fundedTable_ledger s id old rfl reads).trans ?_
  let c := (viewFor (p := p) s id).component
  let publish := fun i : c.Input (ZMod p) => OrderedMemoryGap.channel.pushedIfValue
    (inputActivity s id i * (count reads (inputEdge s id i) : ZMod p)) (inputEdge s id i)
  have decoded : old.table.map (fun r => c.rowInput (old.environment r)) = inputs :=
    Table.build_inputs c inputs (c.inputData inputs data) (.empty _) bound (demand _) _ _
  calc
    _ = (old.table.map (fun r => c.rowInput (old.environment r))).map publish := by
      rw [List.map_map]
      apply List.map_congr_left
      intro r _
      simp only [edge_input,activity_input]
      rfl
    _ = _ := congrArg (List.map publish) decoded

/-- Every cell in a funded table built from honest original inputs satisfies the full
widened circuit. This uses computability of the original witnesses through their last
offset, so the appended count may have any value. -/
theorem fundedInputs_valid (s : MemorySnapshot) (id : TableId)
    (inputs : List ((viewFor (p := p) s id).component.Input (ZMod p))) (data : ProverData (ZMod p))
    (bound : inputs.length ≤ UInt64.size) (demand : ∀ rs, (viewFor (p := p) s id).component.FixedRowsMatch rs)
    (honest : ∀ i ∈ inputs, (viewFor s id).component.circuit.ProverAssumptions i
      ((viewFor (p := p) s id).component.inputData inputs data) (.empty _)) (reads : List (Edge (ZMod p))) :
    let old := Table.ofInputs (viewFor (p := p) s id).component inputs data bound demand
    let t := fundedTable s id old rfl reads
    t.Constraints ∧ t.Guarantees := by
  intro old t
  have all (row : Array (ZMod p)) (mem : row ∈ t.table) :
      t.component.operations.ConstraintsHold (t.environment row) ∧
        t.component.operations.FullGuarantees (t.environment row) := by
    let c := (viewFor (p := p) s id).component
    change row ∈ (inputs.map (c.buildRow · (c.inputData inputs data) (.empty _))).map
      (fundedRow s id old.data (count reads)) at mem
    rw [List.map_map] at mem
    obtain ⟨i,used,rfl⟩ := List.mem_map.mp mem
    let built := c.buildRow i (c.inputData inputs data) (.empty _)
    let weight : ZMod p := count reads ((viewFor s id).edge (Environment.fromArray built old.data))
    have checked := c.buildRow_push_valid i (c.inputData inputs data) (.empty _) weight (honest i used)
    exact row_valid s id _ checked.1 checked.2
  exact ⟨fun r m => (all r m).1,fun r m => (all r m).2⟩

end SP1Clean.Soundness.OrderedMemoryGapProviders
