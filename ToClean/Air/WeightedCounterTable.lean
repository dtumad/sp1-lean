module

public import ToClean.Air.WeightedCounter
public import ToClean.Air.ChannelClosure
public import ToClean.Air.TableBuild
public import ToClean.Circuit.InteractionRecovery

/-! # Building and reading a single physical counter row

Clean's preallocated row builder supplies the field count to the bounded assertion. These
lemmas recover the one-row shape and exact signed contribution of an arbitrary constrained
table and construct the same row for an admissible total.
-/

@[expose] public section
open Clean

namespace Clean.Air.Flat.WeightedCounter
open Circuit WitnessGeneration

variable {p : ℕ} [Fact p.Prime] [Fact (2 < p)]

/-- Every physical counter row subtracts the count in its actual input field. -/
theorem row_occurrence (name : String) (limit : ℕ) (env : Environment (ZMod p)) :
    (component name limit).operations.interactionValuesWith (channel (ZMod p) name) env =
      [occurrence name .pull ((component name limit).rowInput env)] := by
  let input := varFromOffset field (F := ZMod p) 0
  let check := Gadgets.BoundedNatural.circuit (p := p) limit
  let ch := channel (ZMod p) name
  have quiet := InteractionRecovery.interactionsWith_main_eq_nil check.base ch input (size field) (by
    change ch ∉ []
    simp)
  rw [Operations.interactionValuesWith,Component.interactionsWith_eq]
  change ((((circuit name limit).main input).operations (size field)).interactionsWith ch).map _ = _
  simp only [circuit,circuit_norm,FormalAssertion.toSubcircuit_interactions,Operations.interactionsWith,
    List.filter_append,List.filter_cons,List.filter_nil,symbolic,ch,↓reduceIte] at quiet ⊢
  rw [quiet,List.nil_append,List.map_singleton]
  change [(symbolic name .pull input).eval env] = _
  rw [eval_symbolic]
  have fieldEq := eval_varFromOffset_valueFromOffset (F := ZMod p) field 0 env
  simp only [CircuitType.eval_expr] at fieldEq
  exact congrArg (fun value => [occurrence name .pull value]) fieldEq

/-- Every constrained preallocated table has exactly one row and a permitted count. -/
theorem read (name : String) (limit : ℕ) (table : Table (ZMod p))
    (same : table.component = component name limit) (checked : table.Constraints) :
    ∃ total : ZMod p, total.val ≤ limit ∧ table.interactionsWith (channel (ZMod p) name) = [occurrence name .pull total] := by
  have fixed := table.fixed_rows_match
  rw [same] at fixed
  have length : table.table.length = 1 := fixed.1
  obtain ⟨row,one⟩ := List.length_eq_one_iff.mp length
  have present : row ∈ table.table := one ▸ List.mem_cons_self
  have holds := checked row present
  rw [same] at holds
  let env := table.environment row
  have sound := (component (p := p) name limit).weakSoundness_of_no_guarantees rfl (env := env) trivial holds
  refine ⟨_,sound.1,?_⟩
  rw [Table.interactionsWith,one,List.flatMap_cons,List.flatMap_nil,List.append_nil,same,row_occurrence]
  rfl

/-- Build the single committed counter from its total and the usual row-builder data. -/
def table (name : String) (limit : ℕ) (total : ZMod p) (data : ProverData (ZMod p)) : Table (ZMod p) :=
  let c := component (p := p) name limit
  let inputs : List (c.Input (ZMod p)) := [total]
  let localData := c.inputData inputs data
  Table.build c inputs localData (.empty _) (by change 1 ≤ UInt64.size; decide) (by
    rw [c.fixedRowsMatch_buildRows _ _ _ (mode := generation (ZMod p) name) rfl]
    exact ⟨rfl,by intro i inside; exact List.Forall₂.cons trivial List.Forall₂.nil⟩)
    (c.inputData_consistent inputs data)

/-- The honest row builder proves constraints, including when the limit is zero. -/
theorem table_constraints (name : String) (limit : ℕ) (total : ZMod p) (within : total.val ≤ limit)
    (data : ProverData (ZMod p)) : (table name limit total data).Constraints := by
  unfold table
  refine Table.build_constraints _ _ _ _ _ _ _ ?_
  intro value member
  obtain rfl := List.mem_singleton.mp member
  exact within

/-- Witness generation debits the exact nominated field count. -/
theorem table_ledger (name : String) (limit : ℕ) (total : ZMod p) (data : ProverData (ZMod p)) :
    (table name limit total data).interactionsWith (channel (ZMod p) name) = [occurrence name .pull total] := by
  unfold table
  rw [Table.build_interactions]
  simp only [row_occurrence,Component.rowInput_buildRow]
  rfl

/-- A checked physical counter table exists exactly when the total contribution fits
the arbitrary public limit. This quantifies over the actual preallocated table, including
its fixed-row and committed-data invariants. -/
theorem physical_iff (name : String) (limit : ℕ) (counts : List (ZMod p)) :
    (∃ t : Table (ZMod p), t.component = component name limit ∧ t.Constraints ∧
      LogUpBalanced (counts.map (occurrence name .push) ++ t.interactionsWith (channel (ZMod p) name))) ↔
      counts.sum.val ≤ limit := by
  constructor
  · rintro ⟨t,same,checked,balanced⟩
    obtain ⟨total,within,ledger⟩ := read name limit t same checked
    rw [ledger,balanced_iff] at balanced
    exact balanced ▸ within
  · intro within
    exact ⟨table name limit counts.sum (.empty _),rfl,table_constraints name limit _ within _, by
      rw [table_ledger,balanced_iff]⟩

end Clean.Air.Flat.WeightedCounter
