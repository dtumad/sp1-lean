module

public import ToClean.Air.ComponentReplacement
public import ToClean.Air.AppendedTables
import ToClean.Air.EnsembleCells

/-! # Transporting physical witnesses between row-preserving ensembles

Clean's prefix projection handles unequal tables and row widths. An in-place circuit decoration
preserves a complete name and row layout in both directions. These lemmas transport witnesses,
constraints and the exact ledger of each selected channel through the same layout equivalence.
Delete this addition when Clean supplies this interface.
-/

@[expose] public section

namespace Clean.Air.Flat

variable {F : Type} [FiniteField F] {Public : TypeMap} [ProvableType Public]

/-- The physical layout and row checks agree, as do all selected original protocol occurrences. -/
structure Component.SameRows (keep : RawChannel F → Prop) (a b : Component F) : Prop where
  name : a.circuit.name = b.circuit.name
  width : a.width = b.width
  fixed : a.FixedRowsMatch = b.FixedRowsMatch
  constraints : a.operations.constraints = b.operations.constraints
  lookups : a.operations.lookups = b.operations.lookups
  interactions : ∀ channel, keep channel → a.operations.interactionsWith channel = b.operations.interactionsWith channel

theorem Component.SameRows.symm {keep : RawChannel F → Prop} {a b : Component F}
    (same : Component.SameRows keep a b) : Component.SameRows keep b a :=
  ⟨same.name.symm, same.width.symm, same.fixed.symm, same.constraints.symm, same.lookups.symm,
   fun ch h => (same.interactions ch h).symm⟩

/-- Row-preserving publisher changes compose on any common set of channels. -/
theorem Component.SameRows.trans {keep : RawChannel F → Prop} {a b c : Component F}
    (first : Component.SameRows keep a b) (second : Component.SameRows keep b c) :
    Component.SameRows keep a c :=
  ⟨first.name.trans second.name, first.width.trans second.width, first.fixed.trans second.fixed,
    first.constraints.trans second.constraints, first.lookups.trans second.lookups,
    fun ch h => (first.interactions ch h).trans (second.interactions ch h)⟩

/-- Preserve any subset of the channels covered by a row equivalence. -/
theorem Component.SameRows.restrict {keep selected : RawChannel F → Prop} {a b : Component F}
    (same : Component.SameRows keep a b) (subset : ∀ ch, selected ch → keep ch) :
    Component.SameRows selected a b :=
  ⟨same.name, same.width, same.fixed, same.constraints, same.lookups,
    fun ch h => same.interactions ch (subset ch h)⟩

/-- The same physical slots and public verifier, with channel preservation checked per slot. -/
structure Ensemble.SameRows (keep : RawChannel F → Prop) (a b : Ensemble F Public) : Prop where
  length : a.tables.length = b.tables.length
  verifier : a.verifier = b.verifier
  slot : ∀ i : Fin a.tables.length, Component.SameRows keep a.tables[i.val]
    (b.tables[i.val]'(length ▸ i.isLt))

namespace Ensemble.SameRows

/-- Build an in-place relabeling directly from the new registry's pointwise construction. -/
theorem ofDecoration (keep : RawChannel F → Prop) (a b : Ensemble F Public)
    (length : b.tables.length = a.tables.length) (verifier : b.verifier = a.verifier)
    (entries : ∀ i : Fin a.tables.length, Component.SameRows keep a.tables[i.val]
      (b.tables[i.val]'(by rw [length]; exact i.isLt))) : Ensemble.SameRows keep a b :=
  ⟨length.symm, verifier.symm, entries⟩

/-- One registered component changes in place. The new ensemble may register additional
channels. Its verifier is unchanged and the selected ledger entries agree at the edited slot. -/
theorem ofSet {keep : RawChannel F → Prop} (a b : Ensemble F Public)
    {before after : Component F} (slot : TableSlot a.tables before)
    (same : Component.SameRows keep before after)
    (tables : b.tables = a.tables.set slot.index.val after) (verifier : b.verifier = a.verifier) :
    Ensemble.SameRows keep a b := by
  apply ofDecoration keep a b (by rw [tables, List.length_set]) verifier
  intro i
  have inside : i.val < b.tables.length := by rw [tables, List.length_set]; exact i.isLt
  rw [getElem_congr_coll (i := i.val) (w := inside) tables, List.getElem_set]
  split
  next here =>
    have position : i = slot.index := Fin.ext here.symm
    subst i
    rwa [slot.component_eq]
  next => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- A row-preserving decoration of one registered slot transports the whole ensemble
on the same channels. All other physical positions retain their original components. -/
theorem ofReplacement {keep : RawChannel F → Prop} (ens : Ensemble F Public)
    {before after : Component F} (slot : TableSlot ens.tables before)
    (same : Component.SameRows keep before after) (registered : after.circuit.channels ⊆ ens.channels) :
    Ensemble.SameRows keep ens (ens.replaceComponent slot after same.name.symm registered) :=
  ofSet ens _ slot same rfl rfl

variable {keep : RawChannel F → Prop} {a b : Ensemble F Public} (same : Ensemble.SameRows keep a b)

include same in
theorem symm : Ensemble.SameRows keep b a :=
  ⟨same.length.symm, same.verifier.symm, fun i => (same.slot ⟨i.val, same.length.symm ▸ i.isLt⟩).symm⟩

include same in
/-- Restrict the ledgers preserved at every position. -/
theorem restrict {selected : RawChannel F → Prop} (subset : ∀ ch, selected ch → keep ch) :
    Ensemble.SameRows selected a b :=
  ⟨same.length, same.verifier, fun i => (same.slot i).restrict subset⟩

include same in
/-- Combine two in-place changes into one transport on the original arrays. -/
theorem trans {c : Ensemble F Public} (next : Ensemble.SameRows keep b c) :
    Ensemble.SameRows keep a c :=
  ⟨same.length.trans next.length, same.verifier.trans next.verifier,
    fun i => (same.slot i).trans (next.slot ⟨i.val, same.length ▸ i.isLt⟩)⟩

include same in
private theorem map_eq {α : Type*} (f : Component F → α)
    (preserves : ∀ {x y : Component F}, Component.SameRows keep x y → f x = f y) :
    b.tables.map f = a.tables.map f := by
  apply List.ext_getElem
  · simp only [List.length_map, same.length]
  · intro i _ right
    rw [List.getElem_map, List.getElem_map]
    exact (preserves (same.slot ⟨i, by simpa only [List.length_map] using right⟩)).symm

include same in
/-- An in-place decoration keeps every data key in its original position. -/
theorem names : b.tables.map (·.circuit.name) = a.tables.map (·.circuit.name) :=
  same.map_eq (·.circuit.name) (fun row => row.name)

include same in
/-- An in-place decoration preserves the physical width of each row in order. -/
theorem widths : b.tables.map Component.width = a.tables.map Component.width :=
  same.map_eq Component.width (fun row => row.width)

include same in
/-- Row-local lookup inventories agree in every physical slot. -/
theorem lookupFree (free : LookupFree a.tables) : LookupFree b.tables := by
  intro c member
  obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp member
  have prior : i < a.tables.length := same.length.symm ▸ inside
  exact (same.slot ⟨i, prior⟩).lookups.symm.trans (free _ (List.getElem_mem prior))

include same in
/-- In-place decoration transfers local source obligations on every retained channel. -/
theorem channelRequirements (ch : RawChannel F) (retained : keep ch)
    (prior : ∀ c ∈ a.tables, ∀ env, c.operations.ConstraintsHold env → c.operations.ChannelRequirements ch env) :
    ∀ c ∈ b.tables, ∀ env, c.operations.ConstraintsHold env → c.operations.ChannelRequirements ch env := by
  intro c member env checked
  obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.mp member
  have before : i < a.tables.length := same.length.symm ▸ bound
  have row := same.slot ⟨i, before⟩
  apply Operations.channelRequirements_of_interactionsWith_subset _ _ _ _ env (prior a.tables[i] (List.getElem_mem before) env ?_)
  · rw [← row.interactions ch retained]
  · simpa only [Operations.ConstraintsHold, row.constraints, row.lookups] using checked

/-- Relabel the same committed arrays, recomputing their data through the canonical typed API. -/
def transport (w : EnsembleWitness b) : EnsembleWitness a :=
  w.projectPrefix a same.length.le (fun i => (same.slot i).width.le) (fun i => (same.slot i).fixed)

theorem publicInput (w : EnsembleWitness b) : (same.transport w).publicInput = w.publicInput := rfl

theorem data (w : EnsembleWitness b) : (same.transport w).data = w.data :=
  w.projectPrefix_data_eq_of_layout _ _ _ (fun i => (same.slot i).width) (fun i => (same.slot i).name) same.length

theorem rows (w : EnsembleWitness b) (i : Fin a.tables.length) :
    ((same.transport w).tables[i.val]'(by rw [← EnsembleWitness.same_length]; exact i.isLt)).table =
      (w.tables[i.val]'(by rw [← EnsembleWitness.same_length, ← same.length]; exact i.isLt)).table :=
  w.projectPrefix_getElem_rows_of_width_eq _ _ _ i (same.slot i).width

/-- Removing a suffix and restoring the original publishers preserves every prefix row array. -/
theorem project_rows {whole : Ensemble F Public} {extra : List (Component F)}
    (layout : Ensemble.AppendedTables b whole extra) (w : EnsembleWitness whole) (i : Fin a.tables.length) :
    ((same.transport (layout.project w)).tables[i.val]'(by rw [← EnsembleWitness.same_length]; exact i.isLt)).table =
      (w.tables[i.val]'(by rw [← w.same_length]; exact i.isLt.trans_le (same.length.le.trans layout.prefix_length))).table :=
  (same.rows (layout.project w) i).trans (layout.rows w ⟨i.val,same.length ▸ i.isLt⟩)

/-- The entire ordered physical row inventory is identical after decoration or erasure. -/
theorem arrays (w : EnsembleWitness b) : (same.transport w).tables.map Table.table = w.tables.map Table.table := by
  apply List.ext_getElem
  · simp only [List.length_map, ← EnsembleWitness.same_length, same.length]
  · intro i left _
    have inside : i < a.tables.length := by simpa only [List.length_map, ← EnsembleWitness.same_length] using left
    simp only [List.getElem_map]
    exact same.rows w ⟨i,inside⟩

/-- Undoing a relabeling restores the entire witness, including its canonical data. -/
theorem transport_symm (w : EnsembleWitness a) : same.transport (same.symm.transport w) = w :=
  EnsembleWitness.eq_of_cells ((same.publicInput _).trans (same.symm.publicInput w))
    ((same.arrays _).trans (same.symm.arrays w))

/-- A component rebuilt from a transported slot agrees with the physical source table
when it restores the component registered there and retains the physical rows and data. -/
theorem reattach {old new : Component F} (left : TableSlot a.tables old) (right : TableSlot b.tables new)
    (position : left.index.val = right.index.val) (w : EnsembleWitness b) (rebuilt : Table F)
    (field : rebuilt.component = new ∧ rebuilt.table = (left.table (same.transport w)).table ∧
      rebuilt.data = (left.table (same.transport w)).data) : rebuilt = right.table w := by
  apply Table.ext_iff.mpr
  refine ⟨field.1.trans (right.table_component w).symm, field.2.1.trans ?_, field.2.2.trans ?_⟩
  · have h := same.rows w left.index
    change _ = (w.tables[right.index.val]'_).table
    exact h.trans (congrArg Table.table (getElem_congr_idx position))
  · exact ((same.transport w).same_data _ (left.table_mem _)).trans ((same.data w).trans (w.same_data _ (right.table_mem _)).symm)

/-- The reverse direction identifies a transported slot with a rebuilt component over the original data. -/
theorem attach {old new : Component F} (left : TableSlot a.tables old) (right : TableSlot b.tables new)
    (position : left.index.val = right.index.val) (w : EnsembleWitness b) (rebuilt : Table F)
    (field : rebuilt.component = old ∧ rebuilt.table = (right.table w).table ∧ rebuilt.data = (right.table w).data) :
    left.table (same.transport w) = rebuilt := by
  apply Table.ext_iff.mpr
  refine ⟨(left.table_component _).trans field.1.symm, ?_, ?_⟩
  · refine Eq.trans ?_ field.2.1.symm
    have h := same.rows w left.index
    change _ = (w.tables[right.index.val]'_).table
    exact h.trans (congrArg Table.table (getElem_congr_idx position))
  · exact ((same.transport w).same_data _ (left.table_mem _)).trans
      ((same.data w).trans ((w.same_data _ (right.table_mem _)).symm.trans field.2.2.symm))

/-- Transport preserves the full vector of physical heights, including empty and padded tables. -/
theorem heights (w : EnsembleWitness b) : (same.transport w).heights = w.heights := by
  simpa only [EnsembleWitness.heights, List.map_map, Function.comp_def] using
    congrArg (List.map List.length) (same.arrays w)

theorem constraints (w : EnsembleWitness b) (checked : w.Constraints) : (same.transport w).Constraints := by
  apply w.projectPrefix_constraints_of _ _ _ _ checked
  intro i row size holds
  have entry := same.slot i
  have clip : row.extract 0 a.tables[i.val].width = row := by rw [entry.width, ← size, Array.extract_size]
  change a.tables[i.val].operations.ConstraintsHold (Environment.fromArray (row.extract 0 _) (same.transport w).data)
  simpa only [clip, same.data, Operations.ConstraintsHold, entry.constraints, entry.lookups] using holds

/-- A retained channel sees the same row values and the same public data, so its
per-row guarantees transfer even when unrelated channels are decorated. -/
theorem channelGuarantees (w : EnsembleWitness b) (ch : RawChannel F) (retained : keep ch)
    (valid : ∀ t ∈ w.tables, t.ChannelGuarantees ch) :
    ∀ t ∈ (same.transport w).tables, t.ChannelGuarantees ch := by
  apply w.projectPrefix_channelGuarantees_of _ _ _ ch ?_ valid
  intro i row size holds
  have entry := same.slot i
  have clip : row.extract 0 a.tables[i.val].width = row := by rw [entry.width, ← size, Array.extract_size]
  change a.tables[i.val].operations.ChannelGuarantees ch (Environment.fromArray (row.extract 0 _) (same.transport w).data)
  rw [clip, same.data]
  apply Operations.channelGuarantees_of_interactionsWith_subset _ _ _ ?_ _ holds
  rw [entry.interactions ch retained]

/-- Equality preserves signed values, order, repeated keys and zero-weight occurrences. -/
theorem ledger (w : EnsembleWitness b) (ch : RawChannel F) (retained : keep ch) :
    (same.transport w).interactionsWith ch = w.interactionsWith ch := by
  apply w.projectPrefix_interactions _ _ _ same.verifier ch
  · intro i row size
    have entry := same.slot i
    have clip : row.extract 0 a.tables[i.val].width = row := by rw [entry.width, ← size, Array.extract_size]
    change a.tables[i.val].operations.interactionValuesWith ch (Environment.fromArray (row.extract 0 _) (same.transport w).data) = _
    simp only [clip, same.data, Operations.interactionValuesWith, entry.interactions ch retained]
  · rw [same.length, w.same_length, List.drop_length]
    simp

end Ensemble.SameRows
end Clean.Air.Flat
