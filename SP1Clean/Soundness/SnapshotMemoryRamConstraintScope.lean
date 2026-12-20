module

public import SP1Clean.Soundness.SnapshotMemoryConstraintScope

/-! # Constraint-column scope of the original RAM initializer

Each fixed interval read and each offset address addition uses columns inside the same
physical RAM row. The ordered Memory wrapper adds its two canonical boundary ranks.
-/

public section

open Clean

namespace SP1Clean.Soundness.SnapshotMemoryEnsemble
open Air.Flat Circuit Semantics
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

private abbrev Scoped (w : ℕ) (xs : List (Expression (ZMod p))) := ∀ e ∈ xs, Backends.expressionBadVariable w e = none

private abbrev Good (w : ℕ) (e : Expression (ZMod p)) := Backends.expressionBadVariable w e = none

omit [Fact p.Prime] [Fact (2^17 < p)] in
private theorem goodAdd (w : ℕ) (x y : Expression (ZMod p)) :
    Good w (x+y) ↔ Good w x ∧ Good w y := by
  change (Backends.expressionBadVariable w x).orElse _ = none ↔ _
  cases l : Backends.expressionBadVariable w x <;> simp [Good,l]
omit [Fact p.Prime] [Fact (2^17 < p)] in
private theorem goodMul (w : ℕ) (x y : Expression (ZMod p)) :
    Good w (x*y) ↔ Good w x ∧ Good w y := by
  change (Backends.expressionBadVariable w x).orElse _ = none ↔ _
  cases l : Backends.expressionBadVariable w x <;> simp [Good,l]
omit [Fact (2^17 < p)] in
private theorem goodSub (w : ℕ) (x y : Expression (ZMod p)) : Good w (x-y) ↔ Good w x ∧ Good w y := by
  change Good w (x + (.const (-1) : Expression (ZMod p)) * y) ↔ _
  rw [goodAdd,goodMul]
  exact and_congr_right (fun _ => and_iff_right rfl)

omit [Fact p.Prime] [Fact (2^17 < p)] in
private theorem goodVar (w j : ℕ) (fits : j < w) : Good (p := p) w (.var ⟨j⟩) := by
  simp [Good,Backends.expressionBadVariable,fits]

private theorem compare_scope (a b : Var Word (ZMod p)) (n w : ℕ)
    (left : ∀ j : Fin 4, Good w a[j.val]) (right : ∀ j : Fin 4, Good w b[j.val])
    (fit : n + 8 ≤ w) : Scoped w ((LtOperationUnsigned.compareCircuit.main (a,b)).operations n).constraints := by
  simp only [Scoped,LtOperationUnsigned.compareCircuit,LtOperationUnsigned.compareMain,LtOperationUnsigned.circuit,
    LtOperationUnsigned.main,U16CompareOperation.circuit,U16CompareOperation.main,
    FormalAssertion.toSubcircuit_constraints,circuit_norm]
  intro e used
  simp only [Gadgets.Equality.main,circuit_norm,List.ofFn_succ,List.ofFn_zero,Vector.getElem_zip] at used
  repeat' (have alternatives : _ ∨ _ := used
           clear used
           rcases alternatives with used | used)
  all_goals subst e
  all_goals change Good w _
  all_goals try simp only [goodAdd,goodMul,goodSub]
  all_goals repeat' constructor
  all_goals first
    | exact left 0 | exact left 1 | exact left 2 | exact left 3
    | exact right 0 | exact right 1 | exact right 2 | exact right 3
    | apply goodVar; omega

private theorem add_scope (args : Var AddOperation.Inputs (ZMod p)) (n w : ℕ)
    (a : ∀ j : Fin 4, Good w args.a[j.val]) (b : ∀ j : Fin 4, Good w args.b[j.val])
    (v : ∀ j : Fin 4, Good w args.cols.value[j.val]) (active : Good w args.is_real) :
    Scoped w ((AddOperation.circuit.main args).operations n).constraints := by
  simp only [Scoped,AddOperation.circuit,AddOperation.main,circuit_norm]
  rintro e (rfl | rfl | rfl | rfl | rfl)
  all_goals change Good w _
  all_goals simp only [goodAdd,goodMul,goodSub]
  all_goals repeat' constructor
  all_goals first
    | exact active
    | exact a 0 | exact a 1 | exact a 2 | exact a 3
    | exact b 0 | exact b 1 | exact b 2 | exact b 3
    | exact v 0 | exact v 1 | exact v 2 | exact v 3

omit [Fact p.Prime] [Fact (2^17 < p)] in
private theorem scoped_append (w : ℕ) (xs ys : List (Expression (ZMod p))) :
    Scoped w (xs ++ ys) ↔ Scoped w xs ∧ Scoped w ys := List.forall_mem_append

omit [Fact p.Prime] [Fact (2^17 < p)] in
private theorem scoped_cons (w : ℕ) (x : Expression (ZMod p)) (xs) :
    Scoped w (x :: xs) ↔ Good w x ∧ Scoped w xs := List.forall_mem_cons

omit [Fact p.Prime] [Fact (2^17 < p)] in
private theorem scoped_nil (w : ℕ) : Scoped (p := p) w [] := by simp [Scoped]

private theorem comparison_length (x : Var (ProvablePair Word Word) (ZMod p)) :
    LtOperationUnsigned.compareCircuit.localLength x = 8 := rfl

private theorem comparison_result (x : Var (ProvablePair Word Word) (ZMod p)) (n : ℕ) :
    LtOperationUnsigned.compareCircuit.output x n = .var ⟨n⟩ := by
  change ElaboratedCircuit.output (Output := field) LtOperationUnsigned.compareMain x n = _
  rw [← ElaboratedCircuit.output_eq]
  simp only [LtOperationUnsigned.compareMain,circuit_norm]

private theorem byte_scope (m : ByteMemory) (k : String) (a : Var Word (ZMod p)) (n w : ℕ)
    (input : ∀ j : Fin 4, Good w a[j.val]) (fit : n + 89 ≤ w) :
    Scoped w ((InitialMemoryLookup.main m (2^48) a k).operations n).constraints := by
  have word := word_constraint_scope a (n+9) w input (by omega)
  let digits (offset : ℕ) : Var Word (ZMod p) := Vector.mapRange 4 (fun i => .var ⟨offset + i⟩)
  have inRow (offset : ℕ) (bounds : offset + 4 ≤ w) (i : Fin 4) : Good w (digits offset)[i.val] := by
    fin_cases i <;> simp only [digits,circuit_norm] <;> apply goodVar <;> omega
  have lo := compare_scope a (digits n) (n+73) w input (inRow _ (by omega)) (by omega)
  have hi := compare_scope a (digits (n+4)) (n+81) w input (inRow _ (by omega)) (by omega)
  simp only [InitialMemoryLookup.main,circuit_norm,FormalCircuit.toSubcircuit_constraints,
    FormalAssertion.toSubcircuit_constraints,scoped_append,scoped_cons,comparison_length,comparison_result]
  exact ⟨word,lo,goodVar _ _ (by omega),hi,(goodSub ..).mpr ⟨goodVar _ _ (by omega),rfl⟩,scoped_nil _⟩

private abbrev address : Var Word (ZMod p) :=
  (varFromOffset (OrderedMemoryProvider.RowInput Word) 0 : Var (OrderedMemoryProvider.RowInput Word) (ZMod p)).1.payload

omit [Fact p.Prime] [Fact (2^17 < p)] in
private theorem address_in_row (i : Fin 4) : Good 893 (address (p := p))[i.val] := by
  fin_cases i <;> simp only [address,circuit_norm] <;> rfl

private theorem read_scope (m : ByteMemory) (k : String) :
    Scoped 893 ((InitialMemoryRead.main m (address (p := p)) k).operations 21).constraints := by
  simp only [InitialMemoryRead.main,↓Circuit.mapFinRange.operations_eq,Operations.constraints_flatten,List.map_ofFn,circuit_norm,
    GeneralFormalCircuit.toSubcircuit_constraints,InitialMemoryLookup.circuitNamed,scoped_append]
  refine ⟨byte_scope _ _ _ _ _ address_in_row (by decide),?_⟩
  intro e member
  obtain ⟨child,scheduled,member⟩ := List.mem_flatten.mp member
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp scheduled
  change e ∈ _ ++ _ at member
  have bound := j.isLt
  rcases List.mem_append.mp member with addition | lookup
  · rw [FormalAssertion.toSubcircuit_constraints] at addition
    apply add_scope _ _ 893 _ _ _ _ e addition
    · exact address_in_row
    · intro i
      fin_cases i <;> simp only [circuit_norm] <;> rfl
    · intro i
      fin_cases i <;> simp only [circuit_norm] <;> apply goodVar <;> omega
    · rfl
  · simp only [circuit_norm,GeneralFormalCircuit.toSubcircuit_constraints] at lookup
    apply byte_scope _ _ _ _ 893 _ (by omega) e lookup
    · intro i
      fin_cases i <;> simp only [circuit_norm] <;> apply goodVar <;> omega

private theorem address_check :
    Scoped 893 ((AddressOperation.circuit.main (SnapshotRamProvider.addressInput (address (p := p)))).operations 761).constraints := by
  apply List.findSome?_eq_none_iff.mp
  change Backends.expressionsBadVariable 893 _ = none
  simp only [AddressOperation.circuit,AddressOperation.main,AddrAddOperation.circuit,AddrAddOperation.main,
    FormalAssertion.toSubcircuit_constraints,Gadgets.Equality.main,List.ofFn_succ,List.ofFn_zero,
    SnapshotRamProvider.addressInput,address,circuit_norm,Vector.getElem_zip]
  rfl

private abbrev row : Var (OrderedMemoryProvider.RowInput Word) (ZMod p) :=
  varFromOffset (OrderedMemoryProvider.RowInput Word) 0

private theorem provider_scope (s : MemorySnapshot) :
    Scoped 893 (((SnapshotRamProvider.circuit s).main (address (p := p))).operations 21).constraints := by
  simp only [SnapshotRamProvider.circuit,SnapshotRamProvider.main,circuit_norm,GeneralFormalCircuit.toSubcircuit_constraints,scoped_append]
  exact ⟨read_scope s.memory _,address_check⟩

private theorem boundary_scope (k : String) :
    Scoped 893 ((OrderedBoundary.main k (row (p := p)).1.link).operations 765).constraints := by
  simp only [OrderedBoundary.main,circuit_norm,FormalAssertion.toSubcircuit_constraints,scoped_append,scoped_cons]
  refine ⟨word_constraint_scope _ _ _ ?_ (by decide),word_constraint_scope _ _ _ ?_ (by decide),?_,?_,scoped_nil _⟩
  · intro i
    fin_cases i <;> simp only [circuit_norm] <;> rfl
  · intro i
    fin_cases i <;> simp only [circuit_norm] <;> rfl
  · apply List.findSome?_eq_none_iff.mp
    change Backends.expressionsBadVariable 893 _ = none
    simp only [LtOperationUnsigned.circuit,LtOperationUnsigned.main,U16CompareOperation.circuit,U16CompareOperation.main,
      FormalAssertion.toSubcircuit_constraints,Gadgets.Equality.main,List.ofFn_succ,List.ofFn_zero,circuit_norm,Vector.getElem_zip]
    rfl
  · rfl

private theorem provider_length (s : MemorySnapshot) (x : Var Word (ZMod p)) :
    (SnapshotRamProvider.circuit s).localLength x = 744 := rfl

private theorem active_scope (s : MemorySnapshot) :
    Scoped 893 ((OrderedMemoryProvider.main SnapshotMemoryEnsemble.channelName (SnapshotRamProvider.circuit s)
      (row (p := p)).1).operations 21).constraints := by
  have child := provider_scope (p := p) s
  have boundary := boundary_scope (p := p) channelName
  simp only [address,circuit_norm] at child boundary
  simp only [OrderedMemoryProvider.main,circuit_norm,provider_length,GeneralFormalCircuit.toSubcircuit_constraints,
    FormalAssertion.toSubcircuit_constraints,scoped_append]
  refine ⟨child,boundary,?_⟩
  apply add_scope
  · intro i
    fin_cases i <;> simp only [SnapshotRamProvider.circuit,SnapshotRamProvider.addressInput,FormalCircuitBase.output,MemoryBoundary.address,circuit_norm] <;> rfl
  · intro i
    fin_cases i <;> simp only [circuit_norm] <;> rfl
  · intro i
    fin_cases i <;> simp only [circuit_norm] <;> rfl
  · rfl

private theorem ram_width (s : MemorySnapshot) : (viewFor (p := p) s .ram).component.width = 893 := by
  rw [Component.width,GeneralFormalCircuit.size_eq]
  rfl

/-- Every original RAM initializer assertion uses only columns of its own 893-cell guarded row. -/
theorem ram_constraint_scope (s : MemorySnapshot) :
    let c := (viewFor (p := p) s .ram).component
    Backends.expressionsBadVariable c.width c.operations.constraints = none := by
  intro c
  rw [show c.width = 893 from ram_width s,Component.constraints_eq]
  apply List.findSome?_eq_none_iff.mpr
  change Scoped 893 c.rowOperations.constraints
  simp only [c,viewFor,ramView,OrderedMemoryEnsemble.providerView,Component.rowOperations,OrderedMemoryProvider.circuit,
    Guarded.circuit]
  rw [Guarded.main_constraints,scoped_cons]
  have enable : Good 893 (row (p := p)).2 := by simp only [circuit_norm]; rfl
  refine ⟨(goodMul ..).mpr ⟨enable,(goodSub ..).mpr ⟨enable,rfl⟩⟩,?_⟩
  intro e member
  obtain ⟨x,occurs,rfl⟩ := List.mem_map.mp member
  exact (goodMul ..).mpr ⟨enable,active_scope s x occurs⟩

end SP1Clean.Soundness.SnapshotMemoryEnsemble
