module

public import SP1Clean.Export.BootProviderRows
public import ToClean.Air.TableRegistry

/-! # Delegate installed boot tables to a bounded Clean registry

Each selected slot still names its original physical rows. The native checker
retains responsibility for all other tables and every channel ledger.
-/

public section

open Clean

namespace SP1Clean.Export.BootExecution
open Circuit Air.Flat Semantics FormalModel Machine NativeShard.SpatialReads

/-- Delegate installed local predicates to one bounded Clean registry. Every other
selected table and every original occurrence still goes through the same native checker. -/
theorem checkRowsSelected_registry {α : Type} (c : BootClaim) (hs : List Bytes) (target : ExecutionSnapshot)
    (w : EnsembleWitness (Payload.assembly (context c hs target)))
    (component : α → Component SP1Field) (ids : List α) (capacity : α → Nat)
    (slot : (i : α) → TableSlot (Payload.assembly (context c hs target)).tables (component i))
    (rows channels : String → Bool)
    (selected : ∀ i ∈ ids, rows ((slot i).table w).component.circuit.name = true)
    (room : ∀ i ∈ ids, ((slot i).table w).length ≤ capacity i) :
    let delegated := ids.map fun i => (slot i).table w
    let cells := fun i => ((slot i).table w).table
    checkRowsSelected c hs target w rows channels = true ↔
      checkRowsSelected c hs target w (EnsembleCheck.exceptTables rows delegated) channels = true ∧
        (TableRegistry.circuit component capacity ids).Spec (TableRegistry.pack component capacity ids cells) := by
  intro delegated cells
  let ctx := context c hs target
  have split := TableRegistry.checkSelected_iff component capacity (Payload.description ctx) w ids slot rows channels
    selected room (fun i _ => Payload.lookupFree ctx _ (EnsembleWitness.component_mem_tables_of_mem ((slot i).table_mem w)))
  change (_ && (Payload.description ctx).checkSelected w _ channels) = true ↔ (_ && _) = true ∧ _
  simp only [Bool.and_eq_true,split]
  exact and_assoc.symm

end SP1Clean.Export.BootExecution
