module

public import ToClean.Air.EnsembleCheck
public import ToClean.Air.TableBuild

/-! # Reusing local table constraints when restoring an ensemble

An arithmetic provider can materialize a certified table before the structural assembler
installs its cells. In a lookup-free component those cells determine the local equations.
The raw checker may therefore omit certified local predicates while checking the complete
height vector and the original channel ledgers.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat
variable {F : Type} [FiniteField F]

/-- Copy a lookup-free table's local constraint proof to the same cells and component
under the assembled witness's own prover data. -/
theorem Table.constraints_of_same_cells (source target : Table F) (component : target.component = source.component)
    (cells : target.table = source.table) (free : source.component.operations.lookups = [])
    (checked : source.Constraints) : target.Constraints := by
  intro row mem
  have old := checked row (cells ▸ mem)
  change target.component.operations.ConstraintsHold (target.environment row)
  rw [component]
  exact Operations.constraintsHold_congr_of_lookups_nil (env := source.environment row) (env' := target.environment row)
    rfl free old

variable {P : TypeMap} [ProvableType P] {ens : Ensemble F P} [ComputableRingChar F]

/-- Retain a selected table unless its unique component name is certified. -/
def EnsembleCheck.exceptTables (selected : String → Bool) (certified : List (Table F)) (name : String) : Bool :=
  selected name && !(certified.any fun t => t.component.circuit.name == name)

/-- Removing installed certified rows from the local check preserves its verdict. -/
theorem EnsembleCheck.checkSelected_exceptTables (d : EnsembleCheck ens) (w : EnsembleWitness ens)
    (tables channels : String → Bool) (certified : List (Table F))
    (installed : ∀ t ∈ certified, t ∈ w.tables) (checked : ∀ t ∈ certified, t.Constraints) :
    d.checkSelected w tables channels = true ↔
      d.checkSelected w (exceptTables tables certified) channels = true := by
  rw [checkSelected_iff,checkSelected_iff]
  constructor
  · rintro ⟨fit,rows,balances⟩
    exact ⟨fit,fun t ht selected => rows t ht (Bool.and_eq_true_iff.mp selected).1,balances⟩
  · rintro ⟨fit,rows,balances⟩
    refine ⟨fit,?_,balances⟩
    intro t ht selected
    by_cases found : certified.any (fun u => u.component.circuit.name == t.component.circuit.name)
    · obtain ⟨u,hu,same⟩ := List.any_eq_true.mp found
      exact (List.inj_on_of_nodup_map w.tables_unique_names (installed u hu) ht (beq_iff_eq.mp same)) ▸ checked u hu
    · exact rows t ht (by simp [exceptTables,selected,found])

/-- Split a list of selected, installed local predicates out of the native checker.
The delegated predicates may subsequently be proved by a bounded arithmetic assertion. -/
theorem EnsembleCheck.checkSelected_splitTables (d : EnsembleCheck ens) (w : EnsembleWitness ens)
    (tables channels : String → Bool) (delegated : List (Table F))
    (installed : ∀ t ∈ delegated, t ∈ w.tables) (selected : ∀ t ∈ delegated, tables t.component.circuit.name = true) :
    d.checkSelected w tables channels = true ↔
      d.checkSelected w (exceptTables tables delegated) channels = true ∧ ∀ t ∈ delegated, t.Constraints := by
  constructor
  · intro full
    have valid := ((d.checkSelected_iff w tables channels).mp full).2.1
    have checked t (mem : t ∈ delegated) := valid t (installed t mem) (selected t mem)
    exact ⟨(d.checkSelected_exceptTables w tables channels delegated installed checked).mp full,checked⟩
  · rintro ⟨rest,checked⟩
    exact (d.checkSelected_exceptTables w tables channels delegated installed checked).mpr rest

end Clean.Air.Flat
