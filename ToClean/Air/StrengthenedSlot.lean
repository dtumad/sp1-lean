module

public import ToClean.Air.ComponentReplacement
public import ToClean.Air.LookupFreeBuild

/-! # Widen a registered component with local assertions

A strengthened component can append private witness cells to the original row. The narrow
row must satisfy its original constraints at the freshly derived data, and each retained
signed channel occurrence must still evaluate to the same message. These conditions lift one
physical replacement to a projection of the full witness, with its original public input,
heights and ordered ledgers. This addition belongs beside Clean's physical prefix projection.
-/

@[expose] public section
open Clean

namespace Clean.Air.Flat
open Circuit
variable {F : Type} [FiniteField F] {Public : TypeMap} [ProvableType Public]

/-- Physical obligations for erasing local assertion cells from the end of a row. -/
structure Component.Strengthening (before after : Component F)
    (keep : RawChannel F → Prop := fun _ => True) : Prop where
  width : before.width ≤ after.width
  fixed : before.FixedRowsMatch = after.FixedRowsMatch
  constraints : ∀ (row : Array F) (data data' : ProverData F), row.size = after.width →
    after.operations.ConstraintsHold (Environment.fromArray row data) →
    before.operations.ConstraintsHold (Environment.fromArray (row.extract 0 before.width) data')
  interactions : ∀ (ch : RawChannel F), keep ch → ∀ (row : Array F) (data data' : ProverData F), row.size = after.width →
    before.operations.interactionValuesWith ch (Environment.fromArray (row.extract 0 before.width) data') =
      after.operations.interactionValuesWith ch (Environment.fromArray row data)

theorem Component.Strengthening.refl (c : Component F) (free : c.operations.lookups = []) : c.Strengthening c :=
  ⟨le_rfl,rfl,fun row _ _ width checked => by rw [← width,Array.extract_size]; exact c.constraintsHold_setData free checked,
    fun _ _ row _ _ width => by rw [← width,Array.extract_size]; exact Operations.interactionValuesWith_congr rfl⟩

namespace TableSlot
variable {ens : Ensemble F Public} {before after : Component F} (slot : TableSlot ens.tables before)
  (name : after.circuit.name = before.circuit.name) (registered : after.circuit.channels ⊆ ens.channels)
  (free : LookupFree ens.tables) (strong : before.Strengthening after)

include free strong in
/-- The selected replacement gives pointwise strengthenings of the complete registry. -/
theorem strengthens (i : Fin ens.tables.length) : ens.tables[i.val].Strengthening
    ((ens.replaceComponent slot after name registered).tables[i.val]'(by simpa only [Ensemble.replaceComponent,List.length_set] using i.isLt)) := by
  have inside : i.val < (ens.tables.set slot.index.val after).length := by simpa only [List.length_set] using i.isLt
  change ens.tables[i.val].Strengthening ((ens.tables.set slot.index.val after)[i.val]'inside)
  rw [List.getElem_set inside]
  split
  next here =>
    have eq : i = slot.index := Fin.ext here.symm
    subst i
    rwa [slot.component_eq]
  next => exact .refl _ (free _ (List.getElem_mem i.isLt))

/-- Keep every slot and truncate the single strengthened table to its original width. -/
def eraseStrengthening (w : EnsembleWitness (ens.replaceComponent slot after name registered)) : EnsembleWitness ens :=
  w.projectPrefix ens (by simp [Ensemble.replaceComponent]) (fun i => (strengthens slot name registered free strong i).width)
    (fun i => (strengthens slot name registered free strong i).fixed)

theorem eraseStrengthening_rows (w : EnsembleWitness (ens.replaceComponent slot after name registered)) (i : Fin ens.tables.length) :
    ((eraseStrengthening slot name registered free strong w).tables[i.val]'(by rw [← EnsembleWitness.same_length]; exact i.isLt)).table =
      (w.tables[i.val]'(by rw [← w.same_length]; simpa only [Ensemble.replaceComponent,List.length_set] using i.isLt)).table.map
        (·.extract 0 ens.tables[i.val].width) :=
  w.projectPrefix_getElem_rows ..

/-- Original checked constraints hold on the new canonical projected data. -/
theorem eraseStrengthening_constraints (w : EnsembleWitness (ens.replaceComponent slot after name registered)) (checked : w.Constraints) :
    (eraseStrengthening slot name registered free strong w).Constraints :=
  w.projectPrefix_constraints_of _ _ _ (fun i row width checkedRow =>
    (strengthens slot name registered free strong i).constraints row _ _ width checkedRow) checked

/-- Projection preserves each occurrence at its actual multiplicity and original position. -/
theorem eraseStrengthening_ledger (w : EnsembleWitness (ens.replaceComponent slot after name registered)) (ch : RawChannel F) :
    (eraseStrengthening slot name registered free strong w).interactionsWith ch = w.interactionsWith ch := by
  apply w.projectPrefix_interactions (target := ens) _ _ _ rfl ch
  · exact fun i row width => (strengthens slot name registered free strong i).interactions ch trivial row _ _ width
  · have eq : ens.tables.length = w.tables.length := (List.length_set ..).symm.trans w.same_length
    simp [eq]

/-- Every earlier channel has the very same capacity and balance check at any balance scheme. -/
theorem eraseStrengthening_valid (w : EnsembleWitness (ens.replaceComponent slot after name registered))
    (balance : Balance F) (checked : w.Constraints) (fit : w.InteractionsFit balance) (paid : w.Balanced balance) :
    let old := eraseStrengthening slot name registered free strong w
    old.Constraints ∧ old.InteractionsFit balance ∧ old.Balanced balance := by
  let old := eraseStrengthening slot name registered free strong w
  have same (ch : RawChannel F) : old.interactionsWith ch = w.interactionsWith ch :=
    eraseStrengthening_ledger slot name registered free strong w ch
  exact ⟨eraseStrengthening_constraints slot name registered free strong w checked,
    fun ch member => Eq.mpr (congrArg (fun xs : List (Interaction F) => balance.fits xs.length = true) (same ch)) (fit ch member),
    fun ch member => Eq.mpr (congrArg balance.Balanced (same ch)) (paid ch member)⟩

/-- Install a concrete replacement table with its new private cells at the old slot. -/
def installTable (w : EnsembleWitness ens) (table : Table F) (component : table.component = after) :
    EnsembleWitness (ens.replaceComponent slot after name registered) :=
  EnsembleWitness.ofTables _ (w.tables.set slot.index.val table) w.publicInput (by
    simp only [List.map_set,w.tables_map_component,component,Ensemble.replaceComponent])

include free in
/-- Rebind every physical table to the new canonical data after successful local compilation. -/
theorem installTable_checked (w : EnsembleWitness ens) (table : Table F) (component : table.component = after)
    (noLookups : after.operations.lookups = []) (prior : w.Constraints) (valid : table.Constraints) :
    (installTable slot name registered w table component).Constraints := by
  apply EnsembleWitness.ofTables_constraints (free.set noLookups slot.index.val)
  intro t member
  exact (List.mem_or_eq_of_mem_set member).elim (prior _) fun eq => eq ▸ valid

/-- Replacing one table by a table with the same ordered channel ledger preserves that
channel on the complete ensemble, including all verifier occurrences. -/
theorem installTable_ledger (w : EnsembleWitness ens) (table : Table F) (component : table.component = after)
    (ch : RawChannel F) (paid : table.interactionsWith ch = (slot.table w).interactionsWith ch) :
    (installTable slot name registered w table component).interactionsWith ch = w.interactionsWith ch := by
  let new := installTable slot name registered w table component
  have verifier : new.verifierInteractionsWith ch = w.verifierInteractionsWith ch := Operations.interactionValuesWith_congr rfl
  change new.verifierInteractionsWith ch ++ new.tables.flatMap _ = _
  rw [verifier,show new.tables = _ from EnsembleWitness.ofTables_tables ..,withDerivedData_interactionsWith]
  apply congrArg (w.verifierInteractionsWith ch ++ ·)
  apply congrArg List.flatten
  rw [List.map_set,paid]
  have bound : slot.index.val < w.tables.length := w.same_length ▸ slot.index.isLt
  change (w.tables.map (·.interactionsWith ch)).set slot.index.val ((w.tables[slot.index.val]'bound).interactionsWith ch) = _
  rw [← List.getElem_map (f := fun t : Table F => t.interactionsWith ch) (l := w.tables),List.set_getElem_self]
  · rfl
  · simpa only [List.length_map] using bound

end TableSlot
end Clean.Air.Flat
