module

public import ToClean.Air.EnsembleBuild
public import ToClean.Air.LookupFree

/-! # Constraint preservation under canonical ensemble construction

Clean constructs a witness by replacing each table's prover data with the data derived
from the complete committed inventory. For lookup-free components all row assertions read
only row cells. This list-level rule belongs beside the upstream ensemble constructor.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.EnsembleWitness

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]

/-- Checked physical rows still satisfy all assertions in the final committed environment. -/
theorem ofTables_constraints {ens : Ensemble F P} {ts : List (Table F)} {header : P F}
    {registered : ts.map Table.component = ens.tables} (free : LookupFree ens.tables)
    (checked : ∀ t ∈ ts, t.Constraints) : (ofTables ens ts header registered).Constraints := by
  intro t member row included
  have noLookups := free _ (component_mem_tables_of_mem member)
  rw [ofTables_tables] at member
  have keep := List.mem_map_of_mem (f := fun t : Table F => (t.component,t.table)) member
  rw [withDerivedData_map] at keep
  obtain ⟨old,orig,same⟩ := List.mem_map.mp keep
  obtain ⟨component,rows⟩ := Prod.mk.inj same
  have holds := checked old orig row (rows ▸ included)
  rw [component] at holds
  exact t.component.constraintsHold_setData noLookups holds

end Clean.Air.Flat.EnsembleWitness
