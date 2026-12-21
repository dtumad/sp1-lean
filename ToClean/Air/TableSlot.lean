module

public import ToClean.Air.EnsembleBuild

/-! # Typed positions in a physical ensemble

Clean's witness stores a positional component equation, but has no typed reference to an
installed component. `TableSlot` packages that equation with its bounded position. References
compose through appended component blocks and select the original physical table, including
its rows and the canonical data derived by the whole witness. Constraints and channel guarantees are
inherited independently; selecting a table makes no claim about projected channel balance.

A typed selection API in `Clean/Air/FlatEnsemble.lean` can replace this file once it
transports table references across appended blocks and exposes the corresponding row
and data projections.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat

variable {F : Type} [FiniteField F]

/-- A bounded physical position carrying the identity of the component installed there. -/
structure TableSlot (components : List (Component F)) (component : Component F) where
  /-- The bounded position in the physical component inventory. -/
  index : Fin components.length
  /-- The component at this position is exactly the registered circuit. -/
  component_eq : components[index.val] = component

namespace TableSlot

variable {components : List (Component F)} {component : Component F}

/-- Every bounded position names its actual installed component. -/
def ofIndex (components : List (Component F)) (index : Fin components.length) :
    TableSlot components components[index.val] := ⟨index, rfl⟩

/-- A registry lookup supplies its bounded physical position and exact component identity. -/
def ofGetElem? {i : ℕ} (found : components[i]? = some component) : TableSlot components component :=
  let facts := List.getElem?_eq_some_iff.mp found
  ⟨⟨i, facts.1⟩, facts.2⟩

@[simp] theorem ofGetElem?_index {i : ℕ} (found : components[i]? = some component) :
    (ofGetElem? found).index.val = i := rfl

/-- Recover the registry lookup, including its bound, from a typed position. -/
theorem lookup (slot : TableSlot components component) :
    components[slot.index.val]? = some component :=
  List.getElem?_eq_some_iff.mpr ⟨slot.index.isLt, slot.component_eq⟩

/-- Appending resources preserves the positions of an existing component block. -/
def appendLeft (slot : TableSlot components component) (suffix : List (Component F)) :
    TableSlot (components ++ suffix) component where
  index := ⟨slot.index.val, by simp only [List.length_append]; omega⟩
  component_eq := by rw [List.getElem_append_left slot.index.isLt]; exact slot.component_eq

/-- Prepending a block shifts the physical position by exactly that block's length. -/
def appendRight (slot : TableSlot components component) (before : List (Component F)) :
    TableSlot (before ++ components) component where
  index := ⟨before.length + slot.index.val, by simp only [List.length_append]; omega⟩
  component_eq := by
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact slot.component_eq

/-- Retyping a component inventory changes no physical position. -/
def cast {other : List (Component F)} (slot : TableSlot components component)
    (same : components = other) : TableSlot other component := same ▸ slot

/-- Inventory transport preserves the numerical physical position. -/
@[simp] theorem cast_index {other : List (Component F)} (slot : TableSlot components component)
    (same : components = other) : (slot.cast same).index.val = slot.index.val := by
  cases same
  rfl

/-- A replacement occupies the same physical position as the component it supersedes. -/
def setSelf (slot : TableSlot components component) (replacement : Component F) :
    TableSlot (components.set slot.index.val replacement) replacement where
  index := ⟨slot.index.val, by simpa only [List.length_set] using slot.index.isLt⟩
  component_eq := List.getElem_set_self _

/-- Replacing another component preserves this registration and its physical position. -/
def setOther (slot : TableSlot components component) (position : ℕ) (replacement : Component F)
    (different : position ≠ slot.index.val) : TableSlot (components.set position replacement) component where
  index := ⟨slot.index.val, by simpa only [List.length_set] using slot.index.isLt⟩
  component_eq := (List.getElem_set_ne different _).trans slot.component_eq

/-- Decorating the whole registry preserves the position and applies the decoration there. -/
def mapIdx (slot : TableSlot components component) (f : ℕ → Component F → Component F) :
    TableSlot (components.mapIdx f) (f slot.index.val component) where
  index := ⟨slot.index.val, by simpa only [List.length_mapIdx] using slot.index.isLt⟩
  component_eq := by rw [List.getElem_mapIdx, slot.component_eq]

variable {PublicIO : TypeMap} [ProvableType PublicIO] {ens : Ensemble F PublicIO}

/-- In an ensemble, a component can occur only at its registered position.
The proof uses uniqueness of circuit names, so no equality test on circuits is needed. -/
theorem index_eq_of_component (slot : TableSlot ens.tables component) {i : ℕ}
    {hi : i < ens.tables.length} (atIndex : ens.tables[i] = component) :
    i = slot.index.val := by
  apply (ens.unique_names.getElem_inj_iff (hi := by simpa using hi)
    (hj := by simp)).mp
  simp only [List.getElem_map]
  exact congrArg (fun c : Component F => c.circuit.name) (atIndex.trans slot.component_eq.symm)

/-- Read the selected table without rebuilding or decoding any physical row. -/
def table (slot : TableSlot ens.tables component) (witness : EnsembleWitness ens) : Table F :=
  witness.tables[slot.index.val]'(by rw [← witness.same_length]; exact slot.index.isLt)

/-- The witness lookup recovers the selected table at its registered index. -/
theorem table_lookup (slot : TableSlot ens.tables component) (w : EnsembleWitness ens) :
    w.tables[slot.index.val]? = some (slot.table w) :=
  List.getElem?_eq_getElem (w.same_length ▸ slot.index.isLt)

/-- Reading the witness as a list of row arrays retains the exact table cells. -/
theorem rows_lookup (slot : TableSlot ens.tables component) (w : EnsembleWitness ens) :
    (w.tables.map Table.table)[slot.index.val]? = some (slot.table w).table := by
  rw [List.getElem?_map, slot.table_lookup w, Option.map_some]

/-- The selected physical table is interpreted by the registered component. -/
theorem table_component (slot : TableSlot ens.tables component) (witness : EnsembleWitness ens) :
    (slot.table witness).component = component := by
  rw [table, ← witness.same_circuits]
  exact slot.component_eq

/-- A selected table belongs to the original complete physical inventory. -/
theorem table_mem (slot : TableSlot ens.tables component) (witness : EnsembleWitness ens) :
    slot.table witness ∈ witness.tables := List.getElem_mem _

/-- The selected physical table determines its entry in the witness's canonical data. -/
theorem table_data (slot : TableSlot ens.tables component) (witness : EnsembleWitness ens) (arity : ℕ) :
    witness.data.tables component.circuit.name arity = (slot.table witness).rowPrefixes arity := by
  have sameName := congrArg (fun component : Component F => component.circuit.name) (slot.table_component witness)
  simpa only [sameName, slot.table_component witness] using witness.data_of_mem_table (slot.table_mem witness) arity

/-- Whole-witness constraints restrict to the original selected physical table. -/
theorem table_constraints (slot : TableSlot ens.tables component) (witness : EnsembleWitness ens)
    (checked : witness.Constraints) : (slot.table witness).Constraints :=
  checked _ (slot.table_mem witness)

/-- Individual channel guarantees restrict without claiming balance of any smaller inventory. -/
theorem table_channelGuarantees (slot : TableSlot ens.tables component) (witness : EnsembleWitness ens)
    (channel : RawChannel F) (guarantees : ∀ table ∈ witness.tables, table.ChannelGuarantees channel) :
    (slot.table witness).ChannelGuarantees channel := guarantees _ (slot.table_mem witness)

/-- Every selected interaction remains an occurrence in the complete physical ledger. -/
theorem table_interactions_subset (slot : TableSlot ens.tables component) (witness : EnsembleWitness ens)
    (channel : RawChannel F) :
    (slot.table witness).interactionsWith channel ⊆ witness.interactionsWith channel := by
  intro interaction member
  exact EnsembleWitness.mem_interactionsWith.mpr
    (Or.inr ⟨slot.table witness, slot.table_mem witness, member⟩)

private theorem only_index {α β : Type*} (rows : List α) (i : Fin rows.length) (values : α → List β)
    (silent : ∀ j : Fin rows.length, j.val ≠ i.val → values rows[j] = []) :
    rows.flatMap values = values rows[i] := by
  induction rows with
  | nil => exact Fin.elim0 i
  | cons head tail ih =>
    rcases i with ⟨_ | n,inside⟩
    · have quiet : tail.flatMap values = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro v member
        obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp member
        exact silent ⟨j+1,by simpa using h⟩ (by simp)
      simp [quiet]
    · have off := silent ⟨0,by simp⟩ (by simp)
      change values head = [] at off
      rw [List.flatMap_cons,off,List.nil_append]
      exact ih ⟨n,by simpa using inside⟩ (fun j ne => silent ⟨j.val+1,by simp⟩ (by simpa using ne))

/-- On a verifier-silent channel, a sole contributor before a physical cutoff
retains its entire ordered ledger, followed by the actual suffix tables. -/
theorem prefix_ledger (slot : TableSlot ens.tables component) (w : EnsembleWitness ens) (ch : RawChannel F)
    (cutoff : ℕ) (before : slot.index.val < cutoff) (verifier : w.verifierInteractionsWith ch = [])
    (outside : ∀ j : Fin ens.tables.length, j.val < cutoff → j.val ≠ slot.index.val → ch ∉ ens.tables[j].circuit.channels) :
    w.interactionsWith ch = (slot.table w).interactionsWith ch ++ (w.tables.drop cutoff).flatMap (·.interactionsWith ch) := by
  change w.verifierInteractionsWith ch ++ w.tables.flatMap _ = _
  have split := congrArg (List.flatMap (fun t : Table F => t.interactionsWith ch)) (List.take_append_drop cutoff w.tables)
  rw [List.flatMap_append] at split
  rw [verifier,List.nil_append,← split]
  apply congrArg (· ++ _)
  have inside : slot.index.val < w.tables.length := w.same_length ▸ slot.index.isLt
  let selected : Fin (w.tables.take cutoff).length := ⟨slot.index.val,by simp [before,inside]⟩
  rw [only_index (w.tables.take cutoff) selected (fun t => t.interactionsWith ch) (by
    intro j other
    have lt := j.isLt.trans_le (List.length_take (i := cutoff) (l := w.tables)).le
    obtain ⟨early,size⟩ := Nat.lt_min.mp lt
    have valid : j.val < ens.tables.length := size.trans_le w.same_length.symm.le
    apply Table.interactionsWith_nil_of_channel_not_mem
    change ch ∉ ((w.tables.take cutoff)[j.val]).component.circuit.channels
    rw [List.getElem_take,← w.same_circuits j.val valid]
    exact outside ⟨j.val,valid⟩ early other)]
  change ((w.tables.take cutoff)[selected.val]).interactionsWith ch = _
  rw [List.getElem_take]
  rfl

/-- A verifier-silent channel used only in this slot has exactly its physical ledger,
in the original row order. No restriction is placed on multiplicities. -/
theorem sole_ledger (slot : TableSlot ens.tables component) (w : EnsembleWitness ens) (ch : RawChannel F)
    (verifier : w.verifierInteractionsWith ch = [])
    (outside : ∀ j : Fin ens.tables.length, j.val ≠ slot.index.val → ch ∉ ens.tables[j].circuit.channels) :
    w.interactionsWith ch = (slot.table w).interactionsWith ch := by
  have all := slot.prefix_ledger w ch ens.tables.length slot.index.isLt verifier (fun j _ => outside j)
  simpa only [w.same_length,List.drop_length,List.flatMap_nil,List.append_nil] using all

private theorem only_pair {α β : Type*} (rows : List α) (i j : Fin rows.length) (ordered : i.val < j.val)
    (values : α → List β) (silent : ∀ k : Fin rows.length, k.val ≠ i.val → k.val ≠ j.val → values rows[k] = []) :
    rows.flatMap values = values rows[i] ++ values rows[j] := by
  induction rows with
  | nil => exact Fin.elim0 i
  | cons head tail ih =>
    rcases j with ⟨_ | j,hj⟩
    · exact False.elim (Nat.not_lt_zero _ ordered)
    rcases i with ⟨_ | i,hi⟩
    · rw [List.flatMap_cons]
      apply congrArg (values head ++ ·)
      exact only_index tail ⟨j,by simpa using hj⟩ values (fun k ne =>
        silent ⟨k.val+1,by simp⟩ (by simp) (by simpa using ne))
    · have off := silent ⟨0,by simp⟩ (by simp) (by simp)
      change values head = [] at off
      rw [List.flatMap_cons,off,List.nil_append]
      exact ih ⟨i,by simpa using hi⟩ ⟨j,by simpa using hj⟩ (Nat.lt_of_succ_lt_succ ordered) (fun k ni nj =>
        silent ⟨k.val+1,by simp⟩ (by simpa using ni) (by simpa using nj))

/-- A two-table channel retains the complete verifier ledger before both physical
ledgers, including disabled rows and repeated messages. -/
theorem pair_ledger_with_verifier {first second : Component F} (left : TableSlot ens.tables first)
    (right : TableSlot ens.tables second) (ordered : left.index.val < right.index.val)
    (w : EnsembleWitness ens) (ch : RawChannel F)
    (outside : ∀ j : Fin ens.tables.length, j.val ≠ left.index.val → j.val ≠ right.index.val → ch ∉ ens.tables[j].circuit.channels) :
    w.interactionsWith ch = w.verifierInteractionsWith ch ++ ((left.table w).interactionsWith ch ++ (right.table w).interactionsWith ch) := by
  change w.verifierInteractionsWith ch ++ w.tables.flatMap _ = _
  apply congrArg (w.verifierInteractionsWith ch ++ ·)
  apply only_pair w.tables ⟨left.index.val,w.same_length ▸ left.index.isLt⟩ ⟨right.index.val,w.same_length ▸ right.index.isLt⟩ ordered
  intro j nl nr
  apply Table.interactionsWith_nil_of_channel_not_mem
  have inside : j.val < ens.tables.length := w.same_length.symm ▸ j.isLt
  change ch ∉ (w.tables[j.val]'j.isLt).component.circuit.channels
  rw [← w.same_circuits j.val inside]
  exact outside ⟨j.val,inside⟩ nl nr

/-- On a verifier-silent channel with two participating components, preserve both physical
ledgers in registry order, including disabled interactions and repeated messages. -/
theorem pair_ledger {first second : Component F} (left : TableSlot ens.tables first)
    (right : TableSlot ens.tables second) (ordered : left.index.val < right.index.val)
    (w : EnsembleWitness ens) (ch : RawChannel F) (verifier : w.verifierInteractionsWith ch = [])
    (outside : ∀ j : Fin ens.tables.length, j.val ≠ left.index.val → j.val ≠ right.index.val → ch ∉ ens.tables[j].circuit.channels) :
    w.interactionsWith ch = (left.table w).interactionsWith ch ++ (right.table w).interactionsWith ch := by
  rw [pair_ledger_with_verifier left right ordered w ch outside,verifier,List.nil_append]

end TableSlot
end Clean.Air.Flat
