module

public import ToClean.Air.TableSlot
public import ToClean.Air.TableEvaluation

/-! # Evaluating a physically installed component on its generated rows

Clean stores component identities and arrays in separate parts of the ensemble witness.
This lemma recovers the evaluated channel ledger from a typed position and its actual
cells. Its intended upstream home is `Clean/Air/FlatEnsemble.lean`.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.TableSlot
open Circuit
variable {F : Type} [FiniteField F] {Public : TypeMap} [ProvableType Public]

/-- The ledger of an installed slot agrees with any generated table with the same component and cells. -/
theorem interactionsWith_generated {ens : Ensemble F Public} (w : EnsembleWitness ens) {i : Nat} {c : Component F}
    (placed : ens.tables[i]? = some c) (t : Table F) (same : t.component = c)
    (actual : (w.tables.map Table.table)[i]? = some t.table) (ch : RawChannel F) :
    ((TableSlot.ofGetElem? placed).table w).interactionsWith ch = t.interactionsWith ch := by
  let slot := TableSlot.ofGetElem? placed
  have inside : i < w.tables.length := w.same_length ▸ slot.index.isLt
  rw [List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some] at actual
  apply Table.interactionsWith_eq_of_rows (slot.table w) t ch (Option.some.inj actual)
  exact congrArg (fun c : Component F => c.operations.interactionsWith ch) ((slot.table_component w).trans same.symm)

end Clean.Air.Flat.TableSlot
