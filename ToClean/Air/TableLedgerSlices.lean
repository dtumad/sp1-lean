module

public import ToClean.Air.EnsembleRelabel
public import ToClean.Air.AppendedBuild
public import ToClean.Air.TableEvaluation
import SP1ToMathlib.ListFilterMap

/-! # Per-table ledger preservation for canonical installations

Clean's whole-ensemble ledger flattens the table boundaries. These identities retain
each table's evaluated list so that a caller can select arbitrary physical windows.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat
open Circuit

variable {F : Type} [FiniteField F] {Public : TypeMap} [ProvableType Public]

/-- Physical positions that declare the given channel name. The registry can contain
other channels with that name. Filtering by name is only used to skip impossible matches. -/
def Component.declaringSlots {n : ℕ} (cs : List (Component F)) (size : cs.length = n)
    (ch : RawChannel F) : List (Fin n) :=
  (List.finRange n).filter fun i =>
    ((cs[i.val]'(size.symm ▸ i.isLt)).circuit.channels.map RawChannel.name).contains ch.name

/-- Restrict a ledger to the declaring positions of the registered components. Each
selected table still uses the raw channel, retaining all repeated and zero-weight rows. -/
theorem Table.interactionsWith_declaringSlots {n : ℕ} (ts : List (Table F)) {cs : List (Component F)}
    (registered : ts.map Table.component = cs) (size : cs.length = n) (ch : RawChannel F) :
    ts.flatMap (·.interactionsWith ch) = (Component.declaringSlots cs size ch).flatMap fun i =>
      (ts[i.val]'(by rw [← List.length_map (as := ts) Table.component, registered, size]; exact i.isLt)).interactionsWith ch := by
  have len : ts.length = n := (List.length_map ..).symm.trans ((congrArg List.length registered).trans size)
  let row (i : Fin n) := ts[i.val]'(len.symm ▸ i.isLt)
  have rows : (List.finRange n).map row = ts := by
    rw [← List.ofFn_eq_map, List.ofFn_congr len.symm]
    exact List.ofFn_getElem (xs := ts)
  conv_lhs => rw [← rows, List.flatMap_map]
  symm
  apply List.flatMap_filter_of_eq_nil
  intro i _ missing
  apply Table.interactionsWith_nil_of_channel_not_mem
  intro present
  have atSlot : (row i).component = cs[i.val]'(size.symm ▸ i.isLt) := by
    have h := List.getElem_of_eq registered (i := i.val) (by rw [registered, size]; exact i.isLt)
    exact (List.getElem_map ..).symm.trans h
  change ch ∈ (row i).component.circuit.channels at present
  rw [atSlot] at present
  exact Bool.noConfusion ((List.contains_iff_mem.mpr
    (List.mem_map_of_mem (f := RawChannel.name) present)).symm.trans missing)

/-- Rebinding the prover data preserves the full ledger of each individual table in order. -/
theorem withDerivedData_tableLedgers (tables : List (Table F)) (unique) (input : Array F) (ch : RawChannel F) :
    (withDerivedData tables unique input).map (·.interactionsWith ch) = tables.map (·.interactionsWith ch) := by
  rw [withDerivedData,List.map_map]
  apply Eq.trans _ (List.attach_map_val (l := tables) (f := fun t => t.interactionsWith ch))
  apply List.map_congr_left
  intro t _
  exact Table.interactionsWith_setData t.val (deriveProverData tables input) (deriveTables_eq_of_mem tables unique t.property _) ch

/-- An in-place decoration preserves each old channel at each physical position. -/
theorem Ensemble.SameRows.tableLedgers {keep : RawChannel F → Prop} {a b : Ensemble F Public}
    (same : Ensemble.SameRows keep a b) (w : EnsembleWitness b) (ch : RawChannel F) (kept : keep ch) :
    ((same.transport w).tables.map (·.interactionsWith ch)) = w.tables.map (·.interactionsWith ch) := by
  apply List.ext_getElem
  · simp only [List.length_map,← EnsembleWitness.same_length,same.length]
  intro n left _
  have inside : n < a.tables.length := by simpa only [List.length_map,← EnsembleWitness.same_length] using left
  rw [List.getElem_map,List.getElem_map]
  apply Table.interactionsWith_eq_of_rows _ _ _ (same.rows w ⟨n,inside⟩)
  have here := (same.transport w).same_circuits n inside
  have there := w.same_circuits n (same.length ▸ inside)
  rw [← here,← there]
  exact (same.slot ⟨n,inside⟩).interactions ch kept

/-- Extending a canonical witness appends exactly the per-table ledgers of the added rows. -/
theorem Ensemble.AppendedTables.extend_tableLedgers {a b : Ensemble F Public} {extra : List (Component F)}
    (layout : Ensemble.AppendedTables a b extra) (w : EnsembleWitness a) (suffix : List (Table F)) (registered)
    (ch : RawChannel F) :
    (layout.extend w suffix registered).tables.map (·.interactionsWith ch) =
      w.tables.map (·.interactionsWith ch) ++ suffix.map (·.interactionsWith ch) := by
  rw [Ensemble.AppendedTables.extend,EnsembleWitness.ofTables_tables,withDerivedData_tableLedgers,List.map_append]

namespace Ensemble.AppendedTables

variable {keep : RawChannel F → Prop} {a b c : Ensemble F Public} {extra : List (Component F)}
  (layout : Ensemble.AppendedTables a c extra) (same : Ensemble.SameRows keep a b)
  (w : EnsembleWitness b) (suffix : List (Table F)) (registered : suffix.map (·.component) = extra)
  (ch : RawChannel F) (kept : keep ch) (silent : ∀ t ∈ extra, ch ∉ t.circuit.channels)

include kept silent

/-- Decorating old tables and appending silent ones preserves the complete ledger,
including verifier interactions. -/
theorem extend_ledger_of_silent :
    (layout.extend (same.transport w) suffix registered).interactionsWith ch = w.interactionsWith ch := by
  rw [extend_ledger, same.ledger w ch kept, silent_ledger registered ch silent, List.append_nil]

/-- The per-table list survives from any physical position, even inside or beyond the new suffix. -/
theorem extend_drop_of_silent (start : ℕ) :
    ((layout.extend (same.transport w) suffix registered).tables.drop start).flatMap (·.interactionsWith ch) =
      (w.tables.drop start).flatMap (·.interactionsWith ch) := by
  refine List.flatMap_drop_eq_of_map_eq_append (Table.interactionsWith · ch) start
    (later := suffix.map (fun t : Table F => t.interactionsWith ch)) ?_ ?_
  · rw [extend_tableLedgers, same.tableLedgers w ch kept]
  · exact silent_ledger registered ch silent

end Ensemble.AppendedTables

end Clean.Air.Flat
