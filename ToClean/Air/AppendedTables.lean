module

public import ToClean.Air.EnsembleProjection
public import ToClean.Air.LookupFree
public import ToClean.Air.TableSlot

/-! # Exact ledgers after appending physical tables

Clean provides individual table witnesses and a public verifier. For an installation that
appends tables, the original witness can be recovered from their physical prefix. Canonical
data may change under projection. Lookup-free constraints and all interaction values survive.
The suffix's full ordered interaction list remains explicit.
-/

@[expose] public section

namespace Clean.Air.Flat.Ensemble

variable {F : Type} [FiniteField F] {Public : TypeMap} [ProvableType Public]

/-- Append the physical suffix once all its channels and names have been checked. -/
def appendTables (base : Ensemble F Public) (extra : List (Component F))
    (unique : (extra.map (·.circuit.name)).Nodup)
    (fresh : ∀ name ∈ extra.map (·.circuit.name), name ∉ base.tables.map (·.circuit.name))
    (registered : ∀ t ∈ extra, t.circuit.channels ⊆ base.channels) : Ensemble F Public :=
  { base with
    tables := base.tables ++ extra
    unique_names := by
      rw [List.map_append, List.nodup_append]
      exact ⟨base.unique_names, unique, fun _ ha b hb eq => fresh b hb (eq ▸ ha)⟩
    tables_channels := fun t mem => (List.mem_append.mp mem).elim (base.tables_channels t) (registered t) }

/-- An installation leaves the physical prefix and the public verifier intact. -/
structure AppendedTables (base whole : Ensemble F Public) (extra : List (Component F)) : Prop where
  tables : whole.tables = base.tables ++ extra
  verifier : whole.verifier = base.verifier

namespace AppendedTables

variable {base whole : Ensemble F Public} {extra : List (Component F)}
  (layout : AppendedTables base whole extra)

include layout in
theorem prefix_length : base.tables.length ≤ whole.tables.length := by rw [layout.tables, List.length_append]; omega

theorem prefix_component (i : Fin base.tables.length) :
    (whole.tables[i.val]'(i.isLt.trans_le layout.prefix_length)) = base.tables[i.val] := by
  simp only [layout.tables, List.getElem_append_left i.isLt]

/-- A registered prefix slot keeps its index when the installation appends a suffix. -/
def prefixSlot {c : Component F} (slot : TableSlot base.tables c) :
    TableSlot whole.tables c where
  index := ⟨slot.index.val, slot.index.isLt.trans_le layout.prefix_length⟩
  component_eq := (layout.prefix_component slot.index).trans slot.component_eq

/-- The prefix witness uses the original table components and reconstructs its own canonical data. -/
def project (w : EnsembleWitness whole) : EnsembleWitness base :=
  w.projectPrefix base layout.prefix_length (fun i => (congrArg Component.width (layout.prefix_component i)).symm.le)
    (fun i => (congrArg Component.FixedRowsMatch (layout.prefix_component i)).symm)

theorem publicInput (w : EnsembleWitness whole) : (layout.project w).publicInput = w.publicInput := rfl

/-- Every constraint on the original physical rows survives the change of canonical data when
the retained components do not perform legacy data-dependent lookups. -/
theorem constraints (w : EnsembleWitness whole) (free : LookupFree base.tables) (checked : w.Constraints) :
    (layout.project w).Constraints := by
  apply w.projectPrefix_constraints_of _ _ _ _ checked
  intro index row width valid
  rw [layout.prefix_component index] at valid width
  rw [← width, Array.extract_size]
  exact free.constraintsHold_setData (List.getElem_mem _) valid

/-- Every retained physical slot keeps all its row arrays in order under projection. -/
theorem rows (w : EnsembleWitness whole) (i : Fin base.tables.length) :
    ((layout.project w).tables[i.val]'(by rw [← EnsembleWitness.same_length]; exact i.isLt)).table =
      (w.tables[i.val]'(by rw [← w.same_length]; exact i.isLt.trans_le layout.prefix_length)).table :=
  w.projectPrefix_getElem_rows_of_width_eq _ _ _ i (congrArg Component.width (layout.prefix_component i)).symm

include layout in
/-- Reading the omitted tables recovers exactly the new installed components. -/
theorem suffix_components (w : EnsembleWitness whole) :
    (w.tables.drop base.tables.length).map (·.component) = extra := by
  rw [List.map_drop, w.tables_map_component, layout.tables, List.drop_left]

/-- The old verifier and all old physical tables form a genuine witness's ledger. Every
interaction in appended rows follows in its original order, including zeros. -/
theorem ledger (w : EnsembleWitness whole) (ch : RawChannel F) :
    w.interactionsWith ch = (layout.project w).interactionsWith ch ++
      (w.tables.drop base.tables.length).flatMap (·.interactionsWith ch) := by
  have verified : (layout.project w).verifierInteractionsWith ch = w.verifierInteractionsWith ch := by
    simp only [EnsembleWitness.verifierInteractionsWith, Ensemble.verifierOperations, layout.verifier]
    exact Operations.interactionValuesWith_congr rfl
  have prefixLedger := w.projectPrefix_tables_interactions (target := base) layout.prefix_length
    (fun i => (congrArg Component.width (layout.prefix_component i)).symm.le)
    (fun i => (congrArg Component.FixedRowsMatch (layout.prefix_component i)).symm) ch (by
      intro index row width
      rw [layout.prefix_component index] at width ⊢
      rw [← width, Array.extract_size]
      exact Component.interactionValuesWith_setData _ ch)
  change (layout.project w).tables.flatMap (·.interactionsWith ch) =
    (w.tables.take base.tables.length).flatMap (·.interactionsWith ch) at prefixLedger
  change w.verifierInteractionsWith ch ++ w.tables.flatMap (·.interactionsWith ch) =
    ((layout.project w).verifierInteractionsWith ch ++ (layout.project w).tables.flatMap (·.interactionsWith ch)) ++ _
  rw [verified, List.append_assoc, prefixLedger, ← List.flatMap_append, List.take_append_drop]

/-- Component-level silence suffices for any physical realization of that inventory. -/
theorem silent_ledger {rows : List (Table F)} (same : rows.map (·.component) = extra)
    (ch : RawChannel F) (silent : ∀ c ∈ extra, ch ∉ c.circuit.channels) :
    rows.flatMap (·.interactionsWith ch) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro t member
  exact t.interactionsWith_nil_of_channel_not_mem (silent t.component (same ▸ List.mem_map_of_mem member))

/-- An appended block silent on an original protocol leaves the complete ledger intact. -/
theorem ledger_of_silent (w : EnsembleWitness whole) (ch : RawChannel F)
    (silent : ∀ c ∈ extra, ch ∉ c.circuit.channels) :
    w.interactionsWith ch = (layout.project w).interactionsWith ch := by
  have absent := silent_ledger (layout.suffix_components w) ch silent
  rw [layout.ledger, absent, List.append_nil]

/-- The contiguous part of an appended inventory containing all its contributions to a
channel. The result retains every physical row and its exact signed occurrences. -/
theorem ledger_window (w : EnsembleWitness whole) (ch : RawChannel F) (start count : ℕ)
    (before : ∀ c ∈ extra.take start, ch ∉ c.circuit.channels)
    (after : ∀ c ∈ extra.drop (start + count), ch ∉ c.circuit.channels) :
    w.interactionsWith ch = (layout.project w).interactionsWith ch ++
      (((w.tables.drop base.tables.length).drop start).take count).flatMap (·.interactionsWith ch) := by
  let suffix := w.tables.drop base.tables.length
  have components : suffix.map (·.component) = extra := layout.suffix_components w
  have pre := silent_ledger (rows := suffix.take start) (by rw [List.map_take, components]) ch before
  have post := silent_ledger (rows := (suffix.drop start).drop count)
    (by rw [List.drop_drop, List.map_drop, components]) ch after
  rw [layout.ledger]
  apply congrArg (List.append _)
  change suffix.flatMap _ = _
  calc
    _ = (suffix.drop start).flatMap (·.interactionsWith ch) := by
      conv_lhs => rw [← List.take_append_drop start suffix, List.flatMap_append, pre, List.nil_append]
    _ = _ := by
      conv_lhs => rw [← List.take_append_drop count (suffix.drop start), List.flatMap_append, post, List.append_nil]

/-- A single contributing position anywhere in the suffix keeps its complete physical ledger.
The silence proofs cover all components on either side of the selected slot. -/
theorem ledger_at (w : EnsembleWitness whole) (ch : RawChannel F) (i : ℕ) {component : Component F}
    (slot : TableSlot whole.tables component) (position : slot.index.val = base.tables.length + i)
    (before : ∀ c ∈ extra.take i, ch ∉ c.circuit.channels)
    (after : ∀ c ∈ extra.drop (i + 1), ch ∉ c.circuit.channels) :
    w.interactionsWith ch = (layout.project w).interactionsWith ch ++ (slot.table w).interactionsWith ch := by
  let suffix := w.tables.drop base.tables.length
  have inside : base.tables.length + i < w.tables.length := position ▸ w.same_length ▸ slot.index.isLt
  have atIndex : i < suffix.length := by simp only [suffix, List.length_drop]; omega
  have selected : suffix[i] = slot.table w := by
    simp only [suffix, List.getElem_drop]
    exact getElem_congr_idx position.symm
  rw [layout.ledger_window w ch i 1 before after]
  change _ ++ ((suffix.drop i).take 1).flatMap _ = _
  rw [List.drop_eq_getElem_cons atIndex, selected]
  simp

/-- If only the first appended table uses a channel, its exact ledger is the appended
contribution. The selected table belongs to the whole witness and retains its data. -/
theorem ledger_first (w : EnsembleWitness whole) (ch : RawChannel F) {component : Component F}
    (slot : TableSlot whole.tables component) (position : slot.index.val = base.tables.length)
    {rest : List (Component F)} (inventory : extra = component :: rest)
    (silent : ∀ c ∈ rest, ch ∉ c.circuit.channels) :
    w.interactionsWith ch = (layout.project w).interactionsWith ch ++ (slot.table w).interactionsWith ch := by
  apply layout.ledger_at w ch 0 slot position (by simp)
  simpa only [inventory, List.drop_succ_cons, List.drop_zero] using silent

end AppendedTables
end Clean.Air.Flat.Ensemble
