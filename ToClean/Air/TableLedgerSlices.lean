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

namespace Air.Flat
open Circuit

variable {F : Type} [FiniteField F] {Public : TypeMap} [ProvableType Public]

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

end Air.Flat
