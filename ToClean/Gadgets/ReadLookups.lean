module

public import ToClean.Circuit.SubcircuitProjection
public import ToClean.Gadgets.AssocRead

/-! # Lookup freedom of equality and associative reads

Clean's field comparisons and their fixed loops need only arithmetic
operations. Project their lookup lists without reducing the vector width.
-/

@[expose] public section

open Clean

open Circuit

/-- A fixed family of single operations has no lookups when each member has none. -/
theorem Clean.Operations.lookups_ofFn_nil {F : Type} [FiniteField F] {m : Nat} (f : Fin m → Operation F)
    (each : ∀ i, Operations.lookups [f i] = []) : Operations.lookups (List.ofFn f) = [] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ]
    change Operations.lookups ([f 0] ++ List.ofFn (fun i : Fin m => f i.succ)) = []
    rw [Operations.lookups_append, each, ih _ (fun i => each i.succ)]
    rfl

/-- Equality folds one arithmetic zero test per field without any fixed lookups. -/
theorem Gadgets.IsEqual.main_lookups {F : Type} [FiniteField F] [DecidableEq F]
    {I : TypeMap} [ProvableType I] [DecidableEq (I F)] (x : Var I F × Var I F) (n : Nat) :
    ((Gadgets.IsEqual.main (α := I) (F := F) x).operations n).lookups = [] := by
  rcases x with ⟨a, b⟩
  simp [Gadgets.IsEqual.main, Gadgets.IsZero.circuit, Gadgets.IsZero.main,
    Circuit.foldlDynamic.operations_eq, circuit_norm]
  apply Operations.lookups_ofFn_nil
  intro i
  simp [Gadgets.IsZeroField.circuit, Gadgets.Equality.circuit, Gadgets.Equality.main, circuit_norm]

/-- An associative read computes its match indicators with equality gates alone. -/
theorem Gadgets.AssocRead.main_lookups {F : Type} [FiniteField F] [DecidableEq F]
    {K : TypeMap} [ProvableType K] [DecidableEq (K F)] {width count : Nat}
    (x : Var (Gadgets.AssocRead.Input K width count) F) (offset : Nat) :
    ((Gadgets.AssocRead.main K width count x).operations offset).lookups = [] := by
  simp [Gadgets.AssocRead.main, Circuit.map.operations_eq, circuit_norm]
  apply Operations.lookups_ofFn_nil
  intro i
  simp [Gadgets.IsEqual.circuit, Gadgets.IsEqual.main_lookups, circuit_norm]
