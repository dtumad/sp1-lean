module

public import SP1Clean.Soundness.SnapshotMemoryScope
import ToClean.Circuit.SubcircuitProjection
import ToClean.Air.ExpressionScope

/-! # Constraint-column scope of the original incoming Memory rows

The original assertions read only their own columns when a spatial gap count is appended.
The bit and word decompositions use the witness offsets of their actual bundled subcircuits.
-/

public section

open Clean

namespace SP1Clean.Soundness.SnapshotMemoryEnsemble
open Air.Flat Circuit Semantics Gadgets
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

private def Scoped (w : ℕ) (xs : List (Expression (ZMod p))) := ∀ x ∈ xs, Backends.expressionBadVariable w x = none
omit [Fact (2^17 < p)] in
private theorem fieldFromBits_scope (w : ℕ) {n : ℕ} (xs : Vector (Expression (ZMod p)) n)
    (bounds : ∀ i : Fin n, Backends.expressionBadVariable w xs[i.val] = none) :
    Backends.expressionBadVariable w (Utils.Bits.fieldFromBitsExpr xs) = none := by
  unfold Utils.Bits.fieldFromBitsExpr
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih xs.pop (fun i => by simpa only [Vector.getElem_pop',Fin.val_castSucc] using bounds i.castSucc)
    simp only [Vector.getElem_pop'] at prev
    rw [Fin.foldl_succ_last]
    change Backends.expressionBadVariable w (.add _ (.mul _ (.const _))) = none
    have last : Backends.expressionBadVariable w xs[n] = none := bounds (Fin.last n)
    simp only [Backends.expressionBadVariable,Fin.val_castSucc,prev,last,Option.orElse_none]

omit [Fact (2^17 < p)] in
private theorem bits (x : Expression (ZMod p)) (n w : ℕ) (hx : Backends.expressionBadVariable w x = none) (fit : n + 16 ≤ w) :
    Scoped w ((Gadgets.ToBits.main 16 x).operations n).constraints := by
  simp only [Scoped,Gadgets.ToBits.main,Circuit.forEach_constraints,circuit_norm,FormalAssertion.toSubcircuit_constraints,
    Gadgets.Equality.main]
  rintro e (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · have h : n + i.val < w := by have := i.isLt; omega
    change Backends.expressionBadVariable w (.mul (.var _) (.add (.var _) (.mul (.const _) (.const _)))) = none
    simp [Backends.expressionBadVariable,h]
  · fin_cases i
    simp only [Vector.getElem_zip]
    change Backends.expressionBadVariable w (.add x (.mul (.const (-1)) _)) = none
    simp only [Backends.expressionBadVariable,hx,Option.orElse_none]
    apply fieldFromBits_scope
    intro i
    simp only [Vector.getElem_mapRange]
    have bound := i.isLt
    simp [Backends.expressionBadVariable,show n + i.val < w by omega]

/-- Each limb decomposition reads its supplied expression and its sixteen local bit columns. -/
theorem word_constraint_scope (x : Var Word (ZMod p)) (n w : ℕ)
    (input : ∀ i : Fin 4, Backends.expressionBadVariable w x[i.val] = none) (fit : n + 64 ≤ w) :
    ∀ e ∈ ((WordRangeCheck.circuit.main x).operations n).constraints, Backends.expressionBadVariable w e = none := by
  change Scoped w _
  simp only [Scoped,WordRangeCheck.circuit,WordRangeCheck.main,Gadgets.ToBits.rangeCheck,Gadgets.toBits,
    FormalAssertion.toSubcircuit_constraints,GeneralFormalCircuit.toSubcircuit_constraints,circuit_norm]
  rintro e (h | h | h | h)
  · exact bits _ n w (input 0) (by omega) _ h
  · exact bits _ (n+16) w (input 1) (by omega) _ h
  · exact bits _ (n+32) w (input 2) (by omega) _ h
  · exact bits _ (n+48) w (input 3) (by omega) _ h

private theorem boundary_scope (name : String) (r : Var OrderedBoundary.Inputs (ZMod p)) (n w : ℕ)
    (earlier : ∀ i : Fin 4, Backends.expressionBadVariable w r.previous[i.val] = none)
    (later : ∀ i : Fin 4, Backends.expressionBadVariable w r.current[i.val] = none) (fit : n+128 ≤ w)
    (compare : Scoped w ((LtOperationUnsigned.circuit.main ⟨r.previous,r.current,r.comparison,1⟩).operations (n+128)).constraints)
    (bit : Backends.expressionBadVariable w (r.comparison.u16_compare_operation.bit-1) = none) :
    Scoped w ((OrderedBoundary.main name r).operations n).constraints := by
  simp only [Scoped,OrderedBoundary.main,circuit_norm,FormalAssertion.toSubcircuit_constraints]
  rintro e (prior | next | comparison | rfl)
  · exact word_constraint_scope _ n w earlier (by omega) e prior
  · exact word_constraint_scope _ (n+64) w later (by omega) e next
  · exact compare e comparison
  · exact bit

/-- Every constraint of the fixed closing cursor reads its 140 physical row columns. -/
theorem terminal_constraint_scope (s : MemorySnapshot) :
    let c := (viewFor (p := p) s .terminal).component
    Backends.expressionsBadVariable c.width c.operations.constraints = none := by
  intro c
  rw [show c.width = 140 from rfl,Component.constraints_eq]
  apply List.findSome?_eq_none_iff.mpr
  change Scoped 140 c.rowOperations.constraints
  simp only [c,viewFor,terminalView,OrderedMemoryEnsemble.terminalView,Component.rowOperations,
    OrderedBoundaryEnd.circuit,OrderedBoundaryEnd.main,circuit_norm,GeneralFormalCircuit.toSubcircuit_constraints]
  apply boundary_scope
  · intro i
    fin_cases i <;> cbv
  · intro i
    fin_cases i <;> cbv
  · change 12+128 ≤ 140
    decide
  · apply List.findSome?_eq_none_iff.mp
    change Backends.expressionsBadVariable 140 _ = none
    simp only [LtOperationUnsigned.circuit,LtOperationUnsigned.main,U16CompareOperation.circuit,U16CompareOperation.main,
      FormalAssertion.toSubcircuit_constraints,Gadgets.Equality.main,List.ofFn_succ,List.ofFn_zero,circuit_norm,Vector.getElem_zip]
    cbv
  · cbv

private abbrev registerRow : Var (OrderedMemoryProvider.RowInput SnapshotRegisterProvider.Inputs) (ZMod p) :=
  varFromOffset (OrderedMemoryProvider.RowInput SnapshotRegisterProvider.Inputs) 0

private theorem register_link :
    Scoped 150 ((OrderedBoundary.main channelName (registerRow (p := p)).1.link).operations 22).constraints := by
  apply boundary_scope
  · intro i
    fin_cases i <;> simp only [circuit_norm] <;> rfl
  · intro i
    fin_cases i <;> simp only [circuit_norm] <;> rfl
  · decide
  · apply List.findSome?_eq_none_iff.mp
    change Backends.expressionsBadVariable 150 _ = none
    simp only [LtOperationUnsigned.circuit,LtOperationUnsigned.main,U16CompareOperation.circuit,U16CompareOperation.main,
      FormalAssertion.toSubcircuit_constraints,Gadgets.Equality.main,List.ofFn_succ,List.ofFn_zero,circuit_norm,Vector.getElem_zip]
    rfl
  · cbv

private theorem register_active (s : MemorySnapshot) :
    Scoped 150 ((OrderedMemoryProvider.main channelName (SnapshotRegisterProvider.circuit s)
      (registerRow (p := p)).1).operations 22).constraints := by
  have link := register_link (p := p)
  simp only [circuit_norm] at link
  simp only [OrderedMemoryProvider.main,SnapshotRegisterProvider.circuit,SnapshotRegisterProvider.main,
    SnapshotRegisterProvider.elaborated,circuit_norm,GeneralFormalCircuit.toSubcircuit_constraints,
    FormalAssertion.toSubcircuit_constraints,List.nil_append]
  intro e member
  rcases List.mem_append.mp member with boundary | add
  · exact link e boundary
  · apply List.findSome?_eq_none_iff.mp _ e add
    change Backends.expressionsBadVariable 150 _ = none
    simp only [AddOperation.circuit,AddOperation.main,SnapshotRegisterProvider.message,
      MemoryBoundary.address,circuit_norm]
    rfl

/-- All assertions of the guarded 150-column register initializer use its original row. -/
theorem register_constraint_scope (s : MemorySnapshot) :
    let c := (viewFor (p := p) s .registers).component
    Backends.expressionsBadVariable c.width c.operations.constraints = none := by
  intro c
  rw [show c.width = 150 from rfl,Component.constraints_eq]
  apply List.findSome?_eq_none_iff.mpr
  change Scoped 150 c.rowOperations.constraints
  simp only [c,viewFor,registerView,OrderedMemoryEnsemble.providerView,Component.rowOperations,
    OrderedMemoryProvider.circuit,Guarded.circuit]
  rw [Guarded.main_constraints]
  have gate : Backends.expressionBadVariable 150 (registerRow (p := p)).2 = none := by
    simp only [circuit_norm]; rfl
  intro e member
  rcases List.mem_cons.mp member with rfl | child
  · change Backends.expressionBadVariable 150 (registerRow.2 * (registerRow.2 - 1) : Expression (ZMod p)) = none
    cbv
  · obtain ⟨x,uses,rfl⟩ := List.mem_map.mp child
    change (Backends.expressionBadVariable 150 registerRow.2).orElse (fun _ => Backends.expressionBadVariable 150 x) = none
    rw [gate,Option.orElse_none,register_active s x uses]

end SP1Clean.Soundness.SnapshotMemoryEnsemble
