module

public import ToClean.Air.LookupFreeBuild
public import ToClean.Air.TableLedgerSlices
public import ToClean.Air.MessageFilter

/-! # Reconstructing checked providers in an ensemble

An ensemble can replace any collection of physical tables while preserving their heights,
component identities and signed balances. The replacement proof accounts for every index
and the original public header when Clean derives the canonical prover data again.
-/

public section

open Clean

namespace Clean.Air.Flat

open Circuit

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P] {ens : Ensemble F P}

/-- A checked replacement at the same height that preserves every signed message balance. -/
structure Table.Replacement (old table : Table F) : Prop where
  component : table.component = old.component
  height : table.length = old.length
  checked : table.Constraints
  balance : ∀ ch key, balanceOf (table.interactionsWith ch) key = balanceOf (old.interactionsWith ch) key

/-- Retain a checked table at its original physical position. -/
theorem Table.Replacement.keep (t : Table F) (ok : t.Constraints) : t.Replacement t :=
  ⟨rfl,rfl,ok,fun _ _ => rfl⟩

namespace EnsembleWitness
variable (w : EnsembleWitness ens) (tables : Fin w.tables.length → Table F)
  (rs : ∀ i : Fin w.tables.length, (w.tables.get i).Replacement (tables i))

private theorem replacement_map {A : Type*} (f : Table F → A)
    (same : ∀ i, f (tables i) = f (w.tables.get i)) :
    (List.ofFn tables).map f = w.tables.map f := by
  calc
    _ = List.ofFn (fun i : Fin w.tables.length => f (w.tables.get i)) := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext same)
    _ = _ := (List.ofFn_getElem_eq_map w.tables f)

/-- Reassemble a whole registry after changing any number of certified providers. -/
def refillTables : EnsembleWitness ens := EnsembleWitness.ofTables ens (List.ofFn tables) w.publicInput
  (by exact (replacement_map w tables _ (fun i => (rs i).component)).trans w.tables_map_component)

/-- The resulting witness carries precisely the replacement cells in registry order. -/
theorem refillTables_arrays : (refillTables w tables rs).tables.map Table.table = List.ofFn fun i => (tables i).table := by
  rw [refillTables,ofTables_tables,withDerivedData_map_table,List.map_ofFn]
  rfl

/-- The public input is identical after the native ensemble rederives its prover data. -/
theorem refillTables_header : (refillTables w tables rs).publicInput = w.publicInput := ofTables_publicInput ..

/-- Original occurrence bounds apply verbatim to the replacement assembly. -/
theorem refillTables_heights : (refillTables w tables rs).heights = w.heights := by
  have eqn := congrArg (List.map List.length) (refillTables_arrays w tables rs)
  unfold EnsembleWitness.heights
  simpa only [List.map_map,Function.comp_def,List.map_ofFn,funext (fun i => (rs i).height),
    List.get_eq_getElem, List.ofFn_getElem_eq_map] using eqn

/-- Lookup-free rows keep their constraints in the replacement's canonical prover-data environment. -/
theorem refillTables_constraints (free : LookupFree ens.tables) : (refillTables w tables rs).Constraints := by
  apply ofTables_constraints free
  intro t mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact (rs i).checked

private theorem balance_flatMap (ts : List (Table F)) (ch : RawChannel F) (key : Array F) :
    balanceOf (ts.flatMap (·.interactionsWith ch)) key =
      (ts.map fun u => balanceOf (u.interactionsWith ch) key).sum := by
  induction ts with
  | nil => rfl
  | cons u us ih => simp only [List.flatMap_cons,balanceOf_append,ih,List.map_cons,List.sum_cons]

/-- Every channel retains its original net balance, including verifier occurrences. -/
theorem refillTables_balance (ch : RawChannel F) (key : Array F) :
    balanceOf ((refillTables w tables rs).interactionsWith ch) key = balanceOf (w.interactionsWith ch) key := by
  let new := refillTables w tables rs
  have verifier : new.verifierInteractionsWith ch = w.verifierInteractionsWith ch := Operations.interactionValuesWith_congr rfl
  change balanceOf (new.verifierInteractionsWith ch ++ new.tables.flatMap _) _ =
    balanceOf (w.verifierInteractionsWith ch ++ w.tables.flatMap _) _
  rw [verifier,show new.tables = _ from ofTables_tables ..,withDerivedData_interactionsWith,
    balanceOf_append,balanceOf_append,balance_flatMap,balance_flatMap,replacement_map w tables _ (fun i => (rs i).balance ch key)]

end EnsembleWitness
end Clean.Air.Flat
