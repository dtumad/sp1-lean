/-
Authors: Devon Tuma
-/
module

public import ToClean.Backends.Circom.ProductWitness
public import Clean.Backends.Circom.R1CS
import all Clean.Backends.Circom.R1CS
import all Clean.Backends.Circom.Compile

/-! # Signal bounds for Clean's arithmetic operation compiler

The R1CS compiler recognizes signed products and uses special rank-one equations.
Its allocation counter agrees with witness generation even when the optimized equation
it emits differs from the original flattened expression. -/

@[expose] public section
namespace Backends.Circom.ProductWitness
variable {F : Type} [FiniteField F]

/-- All coefficients in this rank-one equation refer to allocated signals. -/
def RowBefore (n : Nat) (row : Constraint F) := Before n row.1 ∧ Before n row.2.1 ∧ Before n row.2.2

omit [FiniteField F] in
private theorem RowBefore.mono {n m : Nat} {row : Constraint F} (h : RowBefore n row) (le : n ≤ m) : RowBefore m row :=
  ⟨h.1.mono le, h.2.1.mono le, h.2.2.mono le⟩

private theorem Ordered.bounded {n : Nat} {rows : List (Constraint F)} (h : Ordered n rows) :
    ∀ row ∈ rows, RowBefore (n + rows.length) row := by
  induction rows generalizing n with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨l, r, o⟩ := x
    obtain ⟨left, right, rfl, tail⟩ := h
    intro row mem
    change RowBefore (n + (xs.length + 1)) row
    rcases List.mem_cons.mp mem with rfl | member
    · have le : n ≤ n + (xs.length + 1) := by simp
      exact ⟨left.mono le, right.mono le, by simp [Before]⟩
    · simpa only [List.length_cons, Nat.add_right_comm n 1, Nat.add_assoc] using ih tail row member

/-- An accumulator whose emitted triples refer to signals below its allocation counter. -/
def Bounded (s : FlattenState F) := ∀ row ∈ s.constraints, RowBefore s.nextSignal row

private theorem Allocates.bounded {s t : FlattenState F} (layout : Allocates s t) (h : Bounded s) : Bounded t := by
  obtain ⟨rows, placed, count, ordered⟩ := layout
  intro row mem
  rw [placed, List.mem_append] at mem
  rcases mem with fresh | old
  · exact count ▸ ordered.bounded row (List.mem_reverse.mp fresh)
  · exact (h row old).mono (by omega)

omit [FiniteField F] in
private theorem Bounded.cons {s : FlattenState F} (h : Bounded s) {row : Constraint F} (ok : RowBefore s.nextSignal row) :
    Bounded { s with constraints := row :: s.constraints} := by
  intro q mem
  exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ ok) (h q)

private theorem Bounded.zero {s : FlattenState F} (h : Bounded s) (one : 0 < s.nextSignal)
    {lc : List (Nat × F)} (ok : Before s.nextSignal lc) : Bounded { s with constraints := (lc,[(0, 1)],[]) :: s.constraints} :=
  h.cons ⟨ok, by simpa [Before] using one, by simp [Before]⟩

private theorem flatten_ready {vm : VarMap} {s t : FlattenState F} {e : Expression F} {lc : List (Nat × F)}
    (ready : InputsBefore vm s.nextSignal e) (h : Bounded s) (one : 0 < s.nextSignal) (compiled : flattenExpr vm e s = (lc, t)) :
    Bounded t ∧ Before t.nextSignal lc ∧ s.nextSignal ≤ t.nextSignal := by
  obtain ⟨layout, terms⟩ := compiled ▸ flattenExpr_layout vm e s one ready
  exact ⟨layout.bounded h, terms, layout.le⟩

private theorem discover_next (vm : VarMap) (ops : List (FlatOperation F)) (s : FlattenState F) (r : Constraint F) :
    (discover vm { s with constraints := r :: s.constraints} ops).nextSignal = (discover vm s ops).nextSignal := by
  let initial : FlattenState F := { nextSignal := s.nextSignal}
  have aux (rows : List (Constraint F)) : (discover vm { s with constraints := rows} ops).nextSignal =
      (discover vm initial ops).nextSignal := by
    have count := congrArg (fun st : FlattenState F => st.nextSignal) (discover_withPrior vm ops initial rows)
    exact count
  exact (aux _).trans (aux s.constraints).symm

omit [FiniteField F] in
private theorem const_single (c : F) : isConstant [(0, c)] = true := rfl

private theorem Before.signed {n : Nat} {lc : List (Nat × F)} (ok : Before n lc) (c : F) :
    Before n (if c = -1 then lc else scaleLinComb (-1) lc) ∧
    Before n (if c = -1 then scaleLinComb (-1) lc else lc) := by
  by_cases neg : c = -1 <;> simp only [neg, ↓reduceIte] <;> constructor <;> first | exact ok | exact ok.scale _

omit [FiniteField F] in
private theorem tailInputs {vm : VarMap} {n m : Nat} {e : Expression F} {rest : List (FlatOperation F)}
    (inputs : ∀ t, FlatOperation.assert t ∈ .assert e :: rest → InputsBefore vm n t) (le : n ≤ m) :
    ∀ t, .assert t ∈ rest → InputsBefore vm m t := fun t mem => InputsBefore.mono le t (inputs t (.tail _ mem))

/-- The rank-one compiler introduces exactly the signals discovered by the witness
compiler. All three sides of every emitted equation refer to allocated signals. -/
theorem processOps_layout (vm : VarMap) (ops : List (FlatOperation F)) (s : FlattenState F) :
    ∀ output, processOps vm ops s = .ok output → Bounded s → 0 < s.nextSignal →
      (∀ e, .assert e ∈ ops → InputsBefore vm s.nextSignal e) →
      (∀ row ∈ output.1, RowBefore output.2 row) ∧ output.2 = (discover vm s ops).nextSignal := by
  fun_induction processOps vm ops s
  case case1 => intro output built h _ _; cases built; exact ⟨h, rfl⟩
  case case2 =>
    rename_i ih
    intro out built h one inputs
    exact ih out built h one (fun e mem => inputs e (.tail _ mem))
  case case10 | case11 => intro _ built; contradiction
  all_goals
    rename_i ih
    intro out built h one inputs
    have head := inputs _ (List.mem_cons_self ..)
  case case5 | case8 | case9 =>
    rename_i lc st compiled
    obtain ⟨bounded, terms, le⟩ := flatten_ready head h one compiled
    obtain ⟨bounds, count⟩ := ih out built (bounded.zero (one.trans_le le) terms) (one.trans_le le) (tailInputs inputs le)
    exact ⟨bounds, by simpa only [discover, compiled] using count.trans (discover_next ..)⟩
  case case3 =>
    rename_i c e rest sign la sa ea lb sb eb scalar lc sc ec signed
    obtain ⟨ha, left, a⟩ := flatten_ready head.1.1 h one ea
    obtain ⟨hb, right, b⟩ := flatten_ready (InputsBefore.mono a _ head.1.2) ha (one.trans_le a) eb
    obtain ⟨hc, term, d⟩ := flatten_ready (InputsBefore.mono (a.trans b) _ head.2.2) hb (one.trans_le (a.trans b)) ec
    have le := (a.trans b).trans d
    have row := hc.cons (row := (la, lb, signed)) ⟨left.mono (b.trans d), right.mono d, (term.signed c).1⟩
    obtain ⟨bounds, count⟩ := ih out built row (one.trans_le le) (tailInputs inputs le)
    refine ⟨bounds, (count.trans (discover_next ..)).trans ?_⟩
    by_cases lhs : isConstant la
    · simp [discover, flattenExpr, ea, eb, ec, const_single, lhs]
    · simp [discover, flattenExpr, ea, eb, ec, const_single, lhs, scalar.resolve_left lhs]
  case case6 =>
    rename_i c e a b rest overlap sign lc sc ec la sa ea lb sb eb scalar signed
    obtain ⟨hc, term, d⟩ := flatten_ready head.1.2 h one ec
    obtain ⟨ha, left, i⟩ := flatten_ready (InputsBefore.mono d _ head.2.1) hc (one.trans_le d) ea
    obtain ⟨hb, right, j⟩ := flatten_ready (InputsBefore.mono (d.trans i) _ head.2.2) ha (one.trans_le (d.trans i)) eb
    have le := (d.trans i).trans j
    have row := hb.cons (row := (la, lb, signed)) ⟨left.mono j, right, ((term.mono (i.trans j)).signed c).1⟩
    obtain ⟨bounds, count⟩ := ih out built row (one.trans_le le) (tailInputs inputs le)
    refine ⟨bounds, (count.trans (discover_next ..)).trans ?_⟩
    by_cases lhs : isConstant la
    · simp [discover, flattenExpr, ea, eb, ec, const_single, lhs]
    · simp [discover, flattenExpr, ea, eb, ec, const_single, lhs, scalar.resolve_left lhs]
  case case4 =>
    rename_i c e rest sign la sa ea lb sb eb scalar k product lc sc ec signed sum
    obtain ⟨ha, left, a⟩ := flatten_ready head.1.1 h one ea
    obtain ⟨hb, right, b⟩ := flatten_ready (InputsBefore.mono a _ head.1.2) ha (one.trans_le a) eb
    have fresh : Allocates sb product := .product sb (left.mono b) right
    have le := (a.trans b).trans fresh.le
    obtain ⟨hc, term, d⟩ := flatten_ready (InputsBefore.mono le _ head.2.2) (fresh.bounded hb) (one.trans_le le) ec
    have single : Before product.nextSignal [(k, (1 : F))] := by simp [Before, product]
    have ok := hc.zero (one.trans_le (le.trans d)) (Before.add _ _ (single.mono d) (term.signed c).2)
    obtain ⟨bounds, count⟩ := ih out built ok (one.trans_le (le.trans d)) (tailInputs inputs (le.trans d))
    refine ⟨bounds, (count.trans (discover_next ..)).trans ?_⟩
    dsimp only [product, k] at ec
    simp [discover, flattenExpr, ea, eb, ec, const_single, (not_or.mp scalar).1, (not_or.mp scalar).2]
  case case7 =>
    rename_i c e a b rest overlap sign lc sc ec la sa ea lb sb eb scalar k product signed sum
    obtain ⟨hc, term, d⟩ := flatten_ready head.1.2 h one ec
    obtain ⟨ha, left, i⟩ := flatten_ready (InputsBefore.mono d _ head.2.1) hc (one.trans_le d) ea
    obtain ⟨hb, right, j⟩ := flatten_ready (InputsBefore.mono (d.trans i) _ head.2.2) ha (one.trans_le (d.trans i)) eb
    have fresh : Allocates sb product := .product sb (left.mono j) right
    have le := ((d.trans i).trans j).trans fresh.le
    have single : Before product.nextSignal [(k, (1 : F))] := by simp [Before, product]
    have signedTerm := ((term.mono ((i.trans j).trans fresh.le)).signed c).2
    have ok := (fresh.bounded hb).zero (one.trans_le le) (Before.add _ _ single signedTerm)
    obtain ⟨bounds, count⟩ := ih out built ok (one.trans_le le) (tailInputs inputs le)
    refine ⟨bounds, (count.trans (discover_next ..)).trans ?_⟩
    simp [discover, flattenExpr, ea, eb, ec, const_single, (not_or.mp scalar).1, (not_or.mp scalar).2, product, k]

end Backends.Circom.ProductWitness
