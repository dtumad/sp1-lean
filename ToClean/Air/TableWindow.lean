/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.TableLedgerSlices
import Mathlib.Data.List.TakeDrop

/-! # Replacing a contiguous block of physical tables

Clean derives committed data for the entire ensemble at once. A registered window lets
a caller replace just its tables, optionally append other tables, and derive data once.
The number and order of components stay fixed within the window. Individual heights
and traffic can change. Whole-ledger preservation requires equality of the two blocks'
ordered interactions on the chosen channel, including repetitions and zero weights.

These rules belong beside Clean's flat ensemble constructor. They require no change
to its representation of witnesses or its evaluation of channels.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat
open Circuit

variable {F : Type} [FiniteField F] {Public : TypeMap} [ProvableType Public]

/-- A bounded contiguous block of registered components in physical order. -/
structure TableWindow (registry roles : List (Component F)) where
  /-- Zero-based position of the first role in the registry. -/
  start : ℕ
  /-- Number of consecutive physical tables occupied by the roles. -/
  count : ℕ
  inside : start + count ≤ registry.length
  registered : (registry.drop start).take count = roles

namespace TableWindow

variable {ens : Ensemble F Public} {roles : List (Component F)}
  (window : TableWindow ens.tables roles) (w : EnsembleWitness ens)

/-- The original witness has exactly the registered roles in this window. -/
theorem original :
    ((w.tables.drop window.start).take window.count).map Table.component = roles := by
  rw [List.map_take, List.map_drop, w.tables_map_component, window.registered]

/-- Place the replacement before deriving the new canonical environment. -/
def fill (block : List (Table F)) : List (Table F) :=
  w.tables.take window.start ++ (block ++ w.tables.drop (window.start + window.count))

private theorem front_length : (w.tables.take window.start).length = window.start := by
  have bound := window.inside
  rw [List.length_take, ← w.same_length, Nat.min_eq_left (by omega)]

variable (block : List (Table F)) (registered : block.map Table.component = roles)

include registered in
/-- Registration fixes the number of tables, independently of their individual heights. -/
theorem block_length : block.length = window.count := by
  have bound := window.inside
  have size := congrArg List.length (registered.trans window.registered.symm)
  rw [List.length_map, List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at size
  exact size

include registered in
/-- The complete component registry is unchanged by the replacement. -/
theorem components : (window.fill w block).map Table.component = ens.tables := by
  rw [fill, List.map_append, List.map_append, List.map_take, List.map_drop, w.tables_map_component,
    registered.trans window.registered.symm, List.drop_take_append_drop, List.take_append_drop]

include registered in
theorem length : (window.fill w block).length = w.tables.length := by
  have size := congrArg List.length (window.components w block registered)
  rw [List.length_map] at size
  exact size.trans w.same_length

theorem take_fill : (window.fill w block).take window.start = w.tables.take window.start := by
  unfold fill
  exact List.take_left' (window.front_length w)

theorem drop_fill : (window.fill w block).drop window.start =
    block ++ w.tables.drop (window.start + window.count) := by
  unfold fill
  exact List.drop_left' (window.front_length w)

include registered in
/-- All other tables stay at the same indices, including every table after the block. -/
theorem retained {i : ℕ} (outside : i < window.start ∨ window.start + window.count ≤ i) :
    (window.fill w block)[i]? = w.tables[i]? := by
  have front := window.front_length w
  have width := window.block_length block registered
  unfold fill
  rcases outside with before | after
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt before]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_drop]
    rw [show window.start + window.count + (i - (w.tables.take window.start).length - block.length) = i by omega]

/-- Checked original and replacement tables suffice before canonical data is rebound. -/
theorem constraints (prior : w.Constraints) (checked : ∀ t ∈ block, t.Constraints) :
    ∀ t ∈ window.fill w block, t.Constraints := by
  intro t member
  unfold fill at member
  rcases List.mem_append.mp member with front | rest
  · exact prior t (List.mem_of_mem_take front)
  rcases List.mem_append.mp rest with changed | back
  · exact checked t changed
  · exact prior t (List.mem_of_mem_drop back)

/-- Equal traffic in the window gives the same ordered table ledger on that channel. -/
theorem ledger_of_eq (ch : RawChannel F)
    (same : ((w.tables.drop window.start).take window.count).flatMap (·.interactionsWith ch) =
      block.flatMap (·.interactionsWith ch)) :
    (window.fill w block).flatMap (·.interactionsWith ch) = w.tables.flatMap (·.interactionsWith ch) := by
  rw [fill, List.flatMap_append, List.flatMap_append, ← same,
    ← List.flatMap_append, ← List.flatMap_append, List.drop_take_append_drop, List.take_append_drop]

end TableWindow

/-- Rebinding the final physical inventory preserves exactly its submitted heights. -/
theorem EnsembleWitness.ofTables_heights (ens : Ensemble F Public) (tables : List (Table F))
    (input : Public F) (registered) :
    (EnsembleWitness.ofTables ens tables input registered).heights = tables.map Table.length := by
  have arrays : (EnsembleWitness.ofTables ens tables input registered).tables.map Table.table =
      tables.map Table.table := by rw [EnsembleWitness.ofTables_tables, withDerivedData_map_table]
  have heights := congrArg (List.map List.length) arrays
  simp only [List.map_map] at heights
  exact heights

/-- With the same verifier and header, new tables contribute their exact ordered ledger. -/
theorem EnsembleWitness.ofTables_ledger {base : Ensemble F Public} (w : EnsembleWitness base)
    (target : Ensemble F Public) (tables : List (Table F)) (registered)
    (same : target.verifier = base.verifier) (ch : RawChannel F) :
    (EnsembleWitness.ofTables target tables w.publicInput registered).interactionsWith ch =
      w.verifierInteractionsWith ch ++ tables.flatMap (·.interactionsWith ch) := by
  let full := EnsembleWitness.ofTables target tables w.publicInput registered
  have verifier : full.verifierInteractionsWith ch = w.verifierInteractionsWith ch := by
    simp only [EnsembleWitness.verifierInteractionsWith, Ensemble.verifierOperations, same]
    apply Operations.interactionValuesWith_congr
    rfl
  change full.verifierInteractionsWith ch ++ full.tables.flatMap _ = _
  rw [verifier, show full.tables = _ from EnsembleWitness.ofTables_tables .., withDerivedData_interactionsWith]

end Clean.Air.Flat
