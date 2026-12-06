module

public import ToClean.Air.TableSlot
public import ToClean.Air.LookupFreeBuild
public import ToClean.Air.TableLedgerSlices
public import ToClean.Air.MessageFilter

/-! # Reconstructing one checked provider in an ensemble

Replacing the private counts of a preallocated provider may change the order
or distribution of its weighted messages. Equal signed balances at the same
physical height suffice for LogUp. All remaining row arrays and the public
input are preserved when Clean derives the canonical prover data again.
-/

@[expose] public section

namespace Air.Flat.TableSlot
variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P] {ens : Ensemble F P} {c : Component F}

variable (slot : TableSlot ens.tables c) (w : EnsembleWitness ens) (t : Table F) (component : t.component = c)

/-- Rebind the ensemble to its original header and every original array except the selected one. -/
def refill (same : t.component = c) : EnsembleWitness ens :=
  EnsembleWitness.ofTables ens (w.tables.set slot.index.val t) w.publicInput (by
    rw [List.map_set,w.tables_map_component]
    exact (congrArg (ens.tables.set slot.index.val) (same.trans slot.component_eq.symm)).trans (List.set_getElem_self ..))

theorem refill_arrays : (slot.refill w t component).tables.map Table.table =
    (w.tables.map Table.table).set slot.index.val t.table := by
  simp only [refill,EnsembleWitness.ofTables_tables,withDerivedData_map_table,List.map_set]

theorem refill_header : (slot.refill w t component).publicInput = w.publicInput :=
  EnsembleWitness.ofTables_publicInput ..

private theorem set_map_eq {V : Type*} (f : Table F → V) {v : V} (same : v = f (slot.table w)) :
    (w.tables.map f).set slot.index.val v = w.tables.map f := by
  have inside : slot.index.val < w.tables.length := w.same_length ▸ slot.index.isLt
  change v = f (w.tables[slot.index.val]'inside) at same
  rw [same,← List.getElem_map (f := f) (l := w.tables),List.set_getElem_self]
  simpa only [List.length_map] using inside

theorem refill_heights (height : t.length = (slot.table w).length) :
    (slot.refill w t component).heights = w.heights := by
  have arrays := congrArg (List.map List.length) (slot.refill_arrays w t component)
  rw [List.map_set,List.map_map,List.map_map] at arrays
  apply arrays.trans
  exact set_map_eq slot w _ height

theorem refill_constraints (free : LookupFree ens.tables) (prior : w.Constraints) (ok : t.Constraints) :
    (slot.refill w t component).Constraints := by
  apply EnsembleWitness.ofTables_constraints free
  exact fun other h => (List.mem_or_eq_of_mem_set h).elim (prior other) fun eq => eq ▸ ok

private theorem balance_tables (ts : List (Table F)) (ch : RawChannel F) (key : Array F) :
    balanceOf (ts.flatMap (·.interactionsWith ch)) key =
      (ts.map fun u => balanceOf (u.interactionsWith ch) key).sum := by
  induction ts with
  | nil => rfl
  | cons u us ih => simp only [List.flatMap_cons,balanceOf_append,ih,List.map_cons,List.sum_cons]

/-- Each complete channel balance is preserved, including verifier interactions. -/
theorem refill_balance (ch : RawChannel F) (key : Array F)
    (same : balanceOf (t.interactionsWith ch) key = balanceOf ((slot.table w).interactionsWith ch) key) :
    balanceOf ((slot.refill w t component).interactionsWith ch) key = balanceOf (w.interactionsWith ch) key := by
  let new := slot.refill w t component
  have verifier : new.verifierInteractionsWith ch = w.verifierInteractionsWith ch := Operations.interactionValuesWith_congr rfl
  change balanceOf (new.verifierInteractionsWith ch ++ new.tables.flatMap _) _ =
    balanceOf (w.verifierInteractionsWith ch ++ w.tables.flatMap _) _
  rw [verifier,show new.tables = _ from EnsembleWitness.ofTables_tables ..,withDerivedData_interactionsWith,
    balanceOf_append,balanceOf_append,balance_tables,balance_tables,List.map_set,set_map_eq slot w _ same]

end Air.Flat.TableSlot
