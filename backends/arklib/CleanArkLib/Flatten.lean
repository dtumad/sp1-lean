module

public import CleanArkLib
public import ToClean.Backends.Circom.ProductLayout
import all Clean.Backends.Circom.Compile
public import Clean.Backends.Circom.R1CS
public import Clean.Circuit.Subcircuit
import all Clean.Backends.Circom.R1CS

/-! # Correctness of Clean's arithmetic lowering to ArkLib R1CS

An assignment satisfying the emitted rank-one equations satisfies each original Clean
operation in the environment induced by the backend's outputs-first signal map. For a
bundled formal assertion this gives its semantic specification under its source assumptions.
Conversely, a satisfying base assignment extends to an ArkLib witness at any public cut
within the base signals. Both directions use the actual operation compiler.
-/

@[expose] public section

namespace CleanArkLib
open Backends.Circom
variable {F : Type} [FiniteField F] {n : Nat} (z : Fin n → F)

/-- Read a signal with the same zero extension as the sparse evaluator. -/
def readSignal (i : Nat) : F := if h : i < n then z ⟨i, h⟩ else 0

private theorem eval_nil : evalLinear z [] = 0 := rfl

private theorem eval_cons (i : Nat) (c : F) (tail : List (Nat × F)) :
    evalLinear z ((i, c) :: tail) = c * readSignal z i + evalLinear z tail := by
  by_cases h : i < n <;> simp [evalLinear, readSignal, h]

private theorem eval_scale (c : F) (terms : List (Nat × F)) :
    evalLinear z (scaleLinComb c terms) = c * evalLinear z terms := by
  induction terms with
  | nil => simp [scaleLinComb, evalLinear]
  | cons t rest ih =>
    obtain ⟨j, a⟩ := t
    simp only [scaleLinComb, List.map_cons] at *
    rw [eval_cons, eval_cons]
    rw [ih]
    ring

private theorem eval_add (a b : List (Nat × F)) :
    evalLinear z (addLinCombs a b) = evalLinear z a + evalLinear z b := by
  fun_induction addLinCombs a b <;> simp_all +zetaDelta [eval_cons, eval_nil]
  case case4 =>
    rename_i c xs j d ys sum zero ih
    have eq : c = -d := eq_neg_of_add_eq_zero_left zero
    rw [eq]
    ring
  all_goals ring

private theorem eval_constant (one : readSignal z 0 = 1) (terms : List (Nat × F))
    (constant : isConstant terms = true) :
    evalLinear z terms = (terms.head?.getD (0, 0)).2 := by
  obtain ⟨c, rfl⟩ : ∃ c, terms = [(0, c)] := by
    cases terms with
    | nil => simp [isConstant] at constant
    | cons t tail =>
      obtain ⟨i, c⟩ := t
      cases i <;> cases tail <;> simp_all [isConstant]
  rw [eval_cons, one]
  simp [evalLinear]

/-- Every row equation accumulated so far holds on this assignment. -/
def equationsHold (rows : List (Constraint F)) : Prop :=
  ∀ row ∈ rows, evalLinear z row.1 * evalLinear z row.2.1 = evalLinear z row.2.2

private theorem flatten_step (vm : VarMap) (env : Environment F)
    (inputs : ∀ i, readSignal z (signalOfVar vm i) = env.get i) (one : readSignal z 0 = 1)
    (e : Expression F) (s : FlattenState F) :
    let result := flattenExpr vm e s
    equationsHold z result.2.constraints →
      evalLinear z result.1 = e.eval env ∧ equationsHold z s.constraints := by
  induction e generalizing s with
  | var v => simp [flattenExpr, eval_cons, eval_nil, inputs, Expression.eval]
  | const c => simp [flattenExpr, eval_cons, eval_nil, one, Expression.eval]
  | add a b ha hb =>
    obtain ⟨la, sa, ea⟩ : ∃ la sa, flattenExpr vm a s = (la, sa) := ⟨_, _, rfl⟩
    obtain ⟨lb, sb, eb⟩ : ∃ lb sb, flattenExpr vm b sa = (lb, sb) := ⟨_, _, rfl⟩
    specialize ha s
    specialize hb sa
    simp only [ea, eb] at ha hb
    simp only [flattenExpr, ea, eb, eval_add, Expression.eval]
    intro ok
    exact ⟨congrArg₂ (· + ·) (ha (hb ok).2).1 (hb ok).1, (ha (hb ok).2).2⟩
  | mul a b ha hb =>
    obtain ⟨la, sa, ea⟩ : ∃ la sa, flattenExpr vm a s = (la, sa) := ⟨_, _, rfl⟩
    obtain ⟨lb, sb, eb⟩ : ∃ lb sb, flattenExpr vm b sa = (lb, sb) := ⟨_, _, rfl⟩
    specialize ha s
    specialize hb sa
    simp only [ea, eb] at ha hb
    have prev (ok : equationsHold z sb.constraints) :
        evalLinear z la * evalLinear z lb = a.eval env * b.eval env ∧ equationsHold z s.constraints :=
      ⟨congrArg₂ (· * ·) (ha (hb ok).2).1 (hb ok).1, (ha (hb ok).2).2⟩
    simp only [flattenExpr, ea, eb, Expression.eval]
    split
    next scalar =>
      intro ok
      exact ⟨by rw [eval_scale, ← eval_constant z one la scalar]; exact (prev ok).1, (prev ok).2⟩
    next =>
      split
      next scalar =>
        intro ok
        exact ⟨by rw [eval_scale, ← eval_constant z one lb scalar, mul_comm]; exact (prev ok).1, (prev ok).2⟩
      next =>
        intro ok
        have head := ok _ (List.mem_cons_self ..)
        have prev' := prev (fun r hr => ok r (List.mem_cons_of_mem _ hr))
        exact ⟨head.symm.trans prev'.1, prev'.2⟩

/-- Satisfaction of the emitted equations implies correct evaluation of the flattened
expression on the assignment used by ArkLib. -/
theorem flattenExpr_sound (vm : VarMap) (env : Environment F)
    (inputs : ∀ i, readSignal z (signalOfVar vm i) = env.get i) (one : readSignal z 0 = 1)
    (e : Expression F) (s : FlattenState F) (ok : equationsHold z (flattenExpr vm e s).2.constraints) :
    evalLinear z (flattenExpr vm e s).1 = e.eval env :=
  (flatten_step z vm env inputs one e s ok).1

private theorem flattened {vm : VarMap} {env : Environment F}
    (same : ∀ i, readSignal z (signalOfVar vm i) = env.get i) (one : readSignal z 0 = 1)
    {e : Expression F} {s t : FlattenState F} {lc : List (Nat × F)}
    (ran : flattenExpr vm e s = (lc, t)) (ok : equationsHold z t.constraints) :
    evalLinear z lc = e.eval env ∧ equationsHold z s.constraints := by
  have h := flatten_step z vm env same one e s
  rw [ran] at h
  exact h ok

private theorem equations_cons_iff (row : Constraint F) (rest : List (Constraint F)) :
    equationsHold z (row :: rest) ↔
      (evalLinear z row.1 * evalLinear z row.2.1 = evalLinear z row.2.2) ∧ equationsHold z rest := by
  simp [equationsHold]

private theorem assertZero_iff (one : readSignal z 0 = 1) (lc : List (Nat × F)) (rest : List (Constraint F)) :
    equationsHold z ((lc, [(0, 1)], []) :: rest) ↔ evalLinear z lc = 0 ∧ equationsHold z rest := by
  rw [equations_cons_iff z (lc, [(0, 1)], []) rest]
  change (evalLinear z lc * evalLinear z [(0, 1)] = 0 ∧ _) ↔ _
  simp [eval_cons, eval_nil, one]

private theorem signed_linear (c : F) (sign : c = -1 ∨ c = 1) (lc : List (Nat × F)) :
    evalLinear z (if c = -1 then scaleLinComb (-1) lc else lc) = c * evalLinear z lc ∧
    evalLinear z (if c = -1 then lc else scaleLinComb (-1) lc) = -(c * evalLinear z lc) := by
  by_cases neg : c = -1
  · simp [neg, eval_scale]
  · simp only [ite_eq_right neg, eval_scale]
    rw [sign.resolve_left neg]
    simp

/-- Any accepted assignment to the triples emitted by the original arithmetic
operation compiler satisfies every flat Clean constraint in the source environment. -/
theorem processOps_sound (vm : VarMap) (env : Environment F)
    (same : ∀ i, readSignal z (signalOfVar vm i) = env.get i) (one : readSignal z 0 = 1)
    (ops : List (FlatOperation F)) (s : FlattenState F) :
    ∀ output, processOps vm ops s = .ok output → equationsHold z output.1 →
      FlatOperation.ConstraintsHoldFlat env ops ∧ equationsHold z s.constraints := by
  fun_induction processOps vm ops s
  case case1 => rintro output built valid; cases built; exact ⟨trivial, valid⟩
  case case2 => assumption
  case case10 => intro _ built; contradiction
  case case11 => intro _ built; contradiction
  all_goals
    rename_i ih
    intro output built valid
    obtain ⟨tail, accumulated⟩ := ih output built valid
    change (_ ∧ FlatOperation.ConstraintsHoldFlat env _) ∧ _
  case case5 | case8 | case9 =>
    rename_i lc st compiled
    obtain ⟨zero, previous⟩ := (assertZero_iff z one lc _).mp accumulated
    obtain ⟨value, original⟩ := flattened z same one compiled previous
    exact ⟨⟨value.symm.trans zero, tail⟩, original⟩
  case case3 =>
    rename_i c e rest sign la sa ea lb sb eb scalar lc sc ec signed
    obtain ⟨constraint, previous⟩ := (equations_cons_iff z (la, lb, signed) sc.constraints).mp accumulated
    obtain ⟨vc, hc⟩ := flattened z same one ec previous
    obtain ⟨vb, hb⟩ := flattened z same one eb hc
    obtain ⟨va, ha⟩ := flattened z same one ea hb
    change evalLinear z la * evalLinear z lb = evalLinear z signed at constraint
    rw [(signed_linear z c sign lc).2, va, vb, vc] at constraint
    exact ⟨⟨add_eq_zero_iff_eq_neg.mpr constraint, tail⟩, ha⟩
  case case6 =>
    rename_i c e a b rest overlap sign lc sc ec la sa ea lb sb eb scalar signed
    obtain ⟨constraint, previous⟩ := (equations_cons_iff z (la, lb, signed) sb.constraints).mp accumulated
    obtain ⟨vb, hb⟩ := flattened z same one eb previous
    obtain ⟨va, ha⟩ := flattened z same one ea hb
    obtain ⟨vc, hc⟩ := flattened z same one ec ha
    change evalLinear z la * evalLinear z lb = evalLinear z signed at constraint
    rw [(signed_linear z c sign lc).2, va, vb, vc] at constraint
    exact ⟨⟨(add_comm ..).trans (add_eq_zero_iff_eq_neg.mpr constraint), tail⟩, hc⟩
  case case4 =>
    rename_i c e rest sign la sa ea lb sb eb scalar k product lc sc ec signed sum
    obtain ⟨zero, prev⟩ := (assertZero_iff z one sum _).mp accumulated
    obtain ⟨vc, hc⟩ := flattened z same one ec prev
    obtain ⟨mulEq, rest⟩ := (equations_cons_iff z (la, lb, [(k, 1)]) sb.constraints).mp hc
    obtain ⟨vb, hb⟩ := flattened z same one eb rest
    obtain ⟨va, ha⟩ := flattened z same one ea hb
    change evalLinear z la * evalLinear z lb = evalLinear z [(k, 1)] at mulEq
    change evalLinear z (addLinCombs [(k, 1)] _) = 0 at zero
    rw [eval_add, ← mulEq, (signed_linear z c sign lc).1, va, vb, vc] at zero
    exact ⟨⟨zero, tail⟩, ha⟩
  case case7 =>
    rename_i c e a b rest overlap sign lc sc ec la sa ea lb sb eb scalar k product signed sum
    obtain ⟨zero, prev⟩ := (assertZero_iff z one sum _).mp accumulated
    obtain ⟨mulEq, rest⟩ := (equations_cons_iff z (la, lb, [(k, 1)]) sb.constraints).mp prev
    obtain ⟨vb, hb⟩ := flattened z same one eb rest
    obtain ⟨va, ha⟩ := flattened z same one ea hb
    obtain ⟨vc, hc⟩ := flattened z same one ec ha
    change evalLinear z la * evalLinear z lb = evalLinear z [(k, 1)] at mulEq
    change evalLinear z (addLinCombs [(k, 1)] _) = 0 at zero
    rw [eval_add, ← mulEq, (signed_linear z c sign lc).1, va, vb, vc] at zero
    exact ⟨⟨(add_comm ..).trans zero, tail⟩, hc⟩

private theorem constant_one {m x w : Nat} (pub : Fin x → F) (wit : Fin w → F) :
    readSignal (R1CS.𝕫 (sz := size m x w) (statement pub) wit) 0 = 1 := by
  have pos : 0 < (size m x w).n := by simp only [size]; omega
  let k : Fin (size m x w).n_x := ⟨0, by simp [size, R1CS.Size.n_x]⟩
  rw [readSignal, dite_eq_left pos]
  change Fin.append (statement pub) wit (Fin.castAdd w k) = 1
  rw [Fin.append_left]
  exact Fin.cons_zero ..

private theorem noInteractions (vm : VarMap) (ops : List (FlatOperation F)) (s : FlattenState F) :
    ∀ output, processOps vm ops s = .ok output → FlatOperation.interactions ops = [] := by
  fun_induction processOps vm ops s <;> simp_all [FlatOperation.interactions] <;> assumption

/-- Source environment for a full R1CS assignment, in Clean's outputs-first wire numbering. -/
def sourceEnvironment {x w : Nat} (vm : VarMap) (m : Nat) (pub : Fin x → F) (wit : Fin w → F) : Environment F :=
  let signals := R1CS.𝕫 (sz := size m x w) (statement pub) wit
  ⟨fun i => readSignal signals (signalOfVar vm i), .empty F⟩

/-- An ArkLib sparse check of the actual lowered triples enforces the original
nested Clean operations. Clean emits the reverse of the compiler accumulator. -/
theorem constraints_of_check {x w : Nat} (vm : VarMap) (ops : Operations F)
    (s : FlattenState F) (rows : List (Constraint F)) (next : Nat)
    (built : processOps vm ops.toFlat s = .ok (rows.reverse, next)) (pub : Fin x → F) (wit : Fin w → F)
    (ok : check rows pub wit = true) :
    ops.ConstraintsHold (sourceEnvironment vm rows.length pub wit) := by
  let signals := R1CS.𝕫 (sz := size rows.length x w) (statement pub) wit
  have valid : equationsHold signals rows := ((relation_iff rows pub wit).mp ((check_iff rows pub wit).mp ok)).2
  have reverse : equationsHold signals rows.reverse := fun row mem => valid row (List.mem_reverse.mp mem)
  apply Circuit.constraintsHold_toFlat_iff.mp
  exact (processOps_sound signals vm _ (fun _ => rfl) (constant_one pub wit) _ s _ built reverse).1

/-- Acceptance by the sparse backend implies a bundled Clean assertion's semantic
specification at its actual inputs. Successful arithmetic lowering rules out channel
obligations, including those nested in subcircuits. -/
theorem assertion_of_check {x w : Nat} {Input : TypeMap} [ProvableType Input]
    (c : FormalAssertion F Input) (input : Var Input F) (offset : Nat) (vm : VarMap)
    (s : FlattenState F) (rows : List (Constraint F)) (next : Nat)
    (built : processOps vm ((c.main input).operations offset).toFlat s = .ok (rows.reverse, next))
    (pub : Fin x → F) (wit : Fin w → F) (ok : check rows pub wit = true) :
    let env := sourceEnvironment vm rows.length pub wit
    c.Assumptions (eval env input) → c.Spec (eval env input) := by
  intro env assumptions
  have empty := noInteractions vm _ s _ built
  have sound := constraints_of_check vm _ s rows next built pub wit ok
  have guarantees : ((c.main input).operations offset).FullGuarantees env := by
    rw [← FlatOperation.guarantees_toFlat, FlatOperation.guarantees_iff_forall_mem, empty]
    simp
  exact (c.soundness offset env input _ rfl assumptions (Circuit.can_replace_soundness sound guarantees)).1

open ProductWitness

private theorem discover_split (vm : VarMap) (s : FlattenState F) (ops : List (FlatOperation F)) :
    equationsHold z (discover vm s ops).constraints ↔
    equationsHold z (discover vm { nextSignal := s.nextSignal } ops).constraints ∧ equationsHold z s.constraints := by
  have state : s = withPrior { nextSignal := s.nextSignal} s.constraints := by cases s; rfl
  conv_lhs => rw [state, discover_withPrior]
  simp [withPrior, equationsHold]
  grind

private theorem discover_add_assert {vm : VarMap} {s : FlattenState F} {ops : List (FlatOperation F)}
    {row : Constraint F} (ready : equationsHold z (discover vm s ops).constraints)
    (holds : evalLinear z row.1 * evalLinear z row.2.1 = evalLinear z row.2.2) :
    equationsHold z (discover vm { s with constraints := row :: s.constraints} ops).constraints := by
  obtain ⟨tail, past⟩ := (discover_split z vm s ops).mp ready
  exact (discover_split z ..).mpr ⟨tail, (equations_cons_iff z ..).mpr ⟨holds, past⟩⟩

omit [FiniteField F] in
private theorem const_term (c : F) : isConstant [(0, c)] = true := rfl

private theorem assertZero_row (lc : List (Nat × F)) (zero : evalLinear z lc = 0) :
    evalLinear z lc * evalLinear z [(0, 1)] = evalLinear z [] := by simp [zero, eval_nil]

/-- Satisfaction of the source constraints and the generated intermediate products
implies satisfaction of all rows emitted by Clean's arithmetic operation compiler. -/
theorem processOps_complete (vm : VarMap) (env : Environment F)
    (same : ∀ i, readSignal z (signalOfVar vm i) = env.get i) (one : readSignal z 0 = 1)
    (ops : List (FlatOperation F)) (s : FlattenState F) :
    ∀ output, processOps vm ops s = .ok output → FlatOperation.ConstraintsHoldFlat env ops →
      equationsHold z (discover vm s ops).constraints → equationsHold z output.1 := by
  fun_induction processOps vm ops s
  case case1 => intro output built _ valid; cases built; exact valid
  case case2 => assumption
  case case10 => intro _ built; contradiction
  case case11 => intro _ built; contradiction
  all_goals
    rename_i ih
    intro output built holds valid
    obtain ⟨head, tail⟩ := holds
    apply ih output built tail
  case case5 | case8 | case9 =>
    rename_i lc st compiled
    simp only [discover, compiled] at valid
    have previous := ((discover_split z _ _ _).mp valid).2
    exact discover_add_assert z valid (assertZero_row z lc ((flattened z same one compiled previous).1.trans head))
  case case3 =>
    rename_i c e rest sign la sa ea lb sb eb scalar lc sc ec signed
    have ready : equationsHold z (discover vm sc rest).constraints := by
      by_cases h : isConstant la
      · simpa [discover, flattenExpr, ea, eb, ec, const_term, h] using valid
      · simpa [discover, flattenExpr, ea, eb, ec, const_term, h, scalar.resolve_left h] using valid
    have past := ((discover_split z _ _ _).mp ready).2
    obtain ⟨vc, hc⟩ := flattened z same one ec past
    obtain ⟨vb, hb⟩ := flattened z same one eb hc
    obtain ⟨va, _⟩ := flattened z same one ea hb
    apply discover_add_assert z ready
    change evalLinear z la * evalLinear z lb = evalLinear z signed
    rw [(signed_linear z c sign lc).2, va, vb, vc]
    exact add_eq_zero_iff_eq_neg.mp head
  case case6 =>
    rename_i c e a b rest overlap sign lc sc ec la sa ea lb sb eb scalar signed
    have ready : equationsHold z (discover vm sb rest).constraints := by
      by_cases h : isConstant la
      · simpa [discover, flattenExpr, ea, eb, ec, const_term, h] using valid
      · simpa [discover, flattenExpr, ea, eb, ec, const_term, h, scalar.resolve_left h] using valid
    have past := ((discover_split z _ _ _).mp ready).2
    obtain ⟨vb, hb⟩ := flattened z same one eb past
    obtain ⟨va, ha⟩ := flattened z same one ea hb
    obtain ⟨vc, _⟩ := flattened z same one ec ha
    apply discover_add_assert z ready
    change evalLinear z la * evalLinear z lb = evalLinear z signed
    rw [(signed_linear z c sign lc).2, va, vb, vc]
    exact add_eq_zero_iff_eq_neg.mp ((add_comm ..).trans head)
  case case4 =>
    rename_i c e rest sign la sa ea lb sb eb scalar k product lc sc ec signed sum
    have ready : equationsHold z (discover vm sc rest).constraints := by
      dsimp only [product, k] at ec
      simpa [discover, flattenExpr, ea, eb, ec, const_term, (not_or.mp scalar).1,
        (not_or.mp scalar).2] using valid
    have past := ((discover_split z _ _ _).mp ready).2
    obtain ⟨vc, hc⟩ := flattened z same one ec past
    obtain ⟨mulEq, prev⟩ := (equations_cons_iff z (la, lb,[(k, 1)]) sb.constraints).mp hc
    obtain ⟨vb, hb⟩ := flattened z same one eb prev
    obtain ⟨va, _⟩ := flattened z same one ea hb
    change evalLinear z la * evalLinear z lb = evalLinear z [(k, 1)] at mulEq
    refine discover_add_assert z ready (assertZero_row z sum ?_)
    rw [show sum = addLinCombs [(k, 1)] signed from rfl, eval_add, ← mulEq, (signed_linear z c sign lc).1, va, vb, vc]
    exact head
  case case7 =>
    rename_i c e a b rest overlap sign lc sc ec la sa ea lb sb eb scalar k product signed sum
    have ready : equationsHold z (discover vm product rest).constraints := by
      simpa [discover, flattenExpr, ea, eb, ec, const_term, not_or.mp scalar |>.1,
        not_or.mp scalar |>.2, product, k] using valid
    have past := ((discover_split z _ _ _).mp ready).2
    obtain ⟨mulEq, prev⟩ := (equations_cons_iff z (la, lb,[(k, 1)]) sb.constraints).mp past
    obtain ⟨vb, hb⟩ := flattened z same one eb prev
    obtain ⟨va, ha⟩ := flattened z same one ea hb
    obtain ⟨vc, _⟩ := flattened z same one ec ha
    change evalLinear z la * evalLinear z lb = evalLinear z [(k, 1)] at mulEq
    refine discover_add_assert z ready (assertZero_row z sum ?_)
    rw [show sum = addLinCombs [(k, 1)] signed from rfl, eval_add, ← mulEq, (signed_linear z c sign lc).1, va, vb, vc]
    exact (add_comm ..).trans head

/-- Interpret the source variables in Clean's outputs-first base assignment. -/
def arrayEnvironment (vm : VarMap) (values : Array F) : Environment F :=
  ⟨fun i => values[signalOfVar vm i]?.getD 0, .empty F⟩

private theorem eval_extends {base out : Array F} (vm : VarMap) (preserves : Extends base out)
    (e : Expression F) (bounded : InputsBefore vm base.size e) :
    e.eval (arrayEnvironment vm out) = e.eval (arrayEnvironment vm base) := by
  induction e with
  | var i =>
    change out[signalOfVar vm i.index]?.getD 0 = base[signalOfVar vm i.index]?.getD 0
    rw [preserves _ bounded, Array.getElem?_eq_getElem bounded]
  | const _ => rfl
  | add _ _ a b => exact congrArg₂ (· + ·) (a bounded.1) (b bounded.2)
  | mul _ _ a b => exact congrArg₂ (· * ·) (a bounded.1) (b bounded.2)

private theorem noLookups (vm : VarMap) (ops : List (FlatOperation F)) (s : FlattenState F) :
    ∀ output, processOps vm ops s = .ok output → FlatOperation.lookups ops = [] := by
  fun_induction processOps vm ops s <;> simp_all [FlatOperation.lookups] <;> assumption

omit [FiniteField F] in
private theorem mem_assert_iff (e : Expression F) (ops : List (FlatOperation F)) :
    .assert e ∈ ops ↔ e ∈ FlatOperation.constraints ops := by
  induction ops with
  | nil => simp [FlatOperation.constraints]
  | cons op rest ih => cases op <;> simp [FlatOperation.constraints, ih]

private theorem eval_of_linear? {out : Array F} {terms : List (Nat × F)} {v : F}
    (ok : linear? out terms = some v) :
    evalLinear (fun i : Fin out.size => out[i]) terms = v := by
  induction terms generalizing v with
  | nil => simpa [evalLinear, linear?] using ok
  | cons term terms ih =>
    obtain ⟨i, k⟩ := term
    simp only [linear?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ok
    obtain ⟨x, atI, y, tail, rfl⟩ := ok
    obtain ⟨bound, rfl⟩ := Array.getElem?_eq_some_iff.mp atI
    rw [eval_cons, ih tail]
    simp [readSignal, bound]

private theorem array_read (a : Array F) (i : Nat) :
    readSignal (fun j : Fin a.size => a[j]) i = a[i]?.getD 0 := by
  by_cases h : i < a.size <;> simp [readSignal, h]

/-- A satisfying assignment to the ordinary Clean signals extends constructively to
a solution of the compiler's full row system. The caller supplies only base signals. -/
theorem extend_satisfies (vm : VarMap) (ops : Operations F) (base : Array F) (one : base[0]? = some 1)
    (inputs : ∀ e, .assert e ∈ ops.toFlat → InputsBefore vm base.size e)
    (holds : ops.ConstraintsHold (arrayEnvironment vm base)) (rows : List (Constraint F)) (next : Nat)
    (built : processOps vm ops.toFlat { nextSignal := base.size} = .ok (rows.reverse, next)) :
    ∃ out, extend? vm ops.toFlat base = some out ∧ Extends base out ∧
      out.size = (discover vm { nextSignal := base.size} ops.toFlat).nextSignal ∧
      equationsHold (fun i : Fin out.size => out[i]) rows := by
  obtain ⟨pos, first⟩ := Array.getElem?_eq_some_iff.mp one
  obtain ⟨out, filled, preserves, length, products⟩ := extend?_complete vm ops.toFlat base pos inputs
  let z := fun i : Fin out.size => out[i]
  have unit : readSignal z 0 = 1 := by
    rw [array_read, preserves 0 pos, first, Option.getD_some]
  have aux : equationsHold z (discover vm { nextSignal := base.size} ops.toFlat).constraints := by
    intro row mem
    obtain ⟨l, r, left, right, result⟩ := products row mem
    exact (congrArg₂ (· * ·) (eval_of_linear? left) (eval_of_linear? right)).trans (eval_of_linear? result).symm
  have source := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp (Circuit.constraintsHold_toFlat_iff.mpr holds)).1
  have flat : FlatOperation.ConstraintsHoldFlat (arrayEnvironment vm out) ops.toFlat := by
    apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
    refine ⟨fun e mem => (eval_extends vm preserves e (inputs e ((mem_assert_iff e _).mpr mem))).trans (source e mem), ?_⟩
    simp [noLookups vm _ _ _ built]
  have complete := processOps_complete z vm (arrayEnvironment vm out) (fun i => array_read out _) unit _ _ _ built flat aux
  exact ⟨out, filled, preserves, length, fun row mem => complete row (List.mem_reverse.mpr mem)⟩

omit [FiniteField F] in
private theorem size_le_of_extends {base out : Array F} (preserves : Extends base out) : base.size ≤ out.size := by
  by_contra! smaller
  have bound := (Array.getElem?_eq_some_iff.mp (preserves out.size smaller)).1
  exact Nat.lt_irrefl _ bound

/-- Well-scoped source variables suffice for every emitted row to be in range at
the exact signal count returned by the witness compiler. -/
theorem compiled_layout (vm : VarMap) (ops : List (FlatOperation F)) (n : Nat)
    (one : 0 < n) (inputs : ∀ e, .assert e ∈ ops → InputsBefore vm n e) (rows : List (Constraint F)) (next : Nat)
    (built : processOps vm ops { nextSignal := n } = .ok (rows.reverse, next)) :
    inRange next rows = true ∧ next = (discover vm { nextSignal := n } ops).nextSignal := by
  obtain ⟨bounds, count⟩ := processOps_layout vm ops { nextSignal := n } _ built (by intro _ h; cases h) one inputs
  refine ⟨List.all_eq_true.mpr ?_, count⟩
  intro row mem
  obtain ⟨l, r, o⟩ := row
  obtain ⟨left, right, result⟩ := bounds _ (List.mem_reverse.mpr mem)
  apply List.all_eq_true.mpr
  intro term member
  rw [List.mem_append, List.mem_append] at member
  rcases member with (hl | hr) | ho
  · exact decide_eq_true (left _ hl)
  · exact decide_eq_true (right _ hr)
  · exact decide_eq_true (result _ ho)

/-- The constructive extension passes ArkLib's executable sparse check at any public
prefix within the base assignment. Lean proves the matrix's index check from the source layout.
Public inputs are read from the original base before any auxiliary signals are chosen. -/
theorem check_of_constraints (vm : VarMap) (ops : Operations F) (base : Array F) (one : base[0]? = some 1)
    (inputs : ∀ e, .assert e ∈ ops.toFlat → InputsBefore vm base.size e)
    (holds : ops.ConstraintsHold (arrayEnvironment vm base)) (rows : List (Constraint F)) (next x : Nat)
    (built : processOps vm ops.toFlat { nextSignal := base.size} = .ok (rows.reverse, next)) (within : x < base.size) :
    ∃ out, extend? vm ops.toFlat base = some out ∧ Extends base out ∧ out.size = next ∧
      check rows (fun i : Fin x => base[i.val + 1]?.getD 0)
        (fun i : Fin (out.size - (x + 1)) => out[x + i.val + 1]?.getD 0) = true := by
  obtain ⟨out, filled, preserves, length, equations⟩ := extend_satisfies vm ops base one inputs holds rows next built
  obtain ⟨setup, count⟩ := compiled_layout vm ops.toFlat base.size (Array.getElem?_eq_some_iff.mp one).1 inputs rows next built
  have sizeEq := length.trans count.symm
  refine ⟨out, filled, preserves, sizeEq, ?_⟩
  let w := out.size - (x + 1)
  let values (i : Nat) := out[i + 1]?.getD 0
  have grows := size_le_of_extends preserves
  have dim : (size rows.length x w).n = out.size := by simp only [size, w]; omega
  have pub : (fun i : Fin x => base[i.val + 1]?.getD 0) = (fun i : Fin x => values i.val) := by
    funext i
    have bound : i.val + 1 < base.size := by omega
    simp [values, preserves _ bound, Array.getElem?_eq_getElem bound]
  rw [pub]
  let pubSignals := fun i : Fin x => values i.val
  let privSignals := fun i : Fin w => values (x + i.val)
  apply (check_iff rows pubSignals privSignals).mpr
  apply (relation_iff rows pubSignals privSignals).mpr
  refine ⟨(congrArg (fun n => inRange n rows) (dim.trans sizeEq)).trans setup, ?_⟩
  let z := R1CS.𝕫 (sz := size rows.length x w) (statement (fun i : Fin x => values i.val))
    (fun i : Fin w => values (x + i.val))
  have eq (terms : List (Nat × F)) : evalLinear z terms = evalLinear (fun i : Fin out.size => out[i]) terms := by
    induction terms with
    | nil => rfl
    | cons term terms ih =>
      obtain ⟨i, c⟩ := term
      rw [eval_cons, eval_cons, ih]
      congr 2
      by_cases h : i < out.size
      · have h' : i < (size rows.length x w).n := dim ▸ h
        rw [readSignal, dite_eq_left h', readSignal, dite_eq_left h]
        apply (assignment_at (m := rows.length) (x := x) (w := w) values ⟨i, h'⟩).trans
        change (if i = 0 then 1 else values (i - 1)) = out[i]
        obtain rfl | pos := Nat.eq_zero_or_pos i
        · simp only [ite_true]
          have first := (Array.getElem?_eq_some_iff.mp one)
          exact (Array.getElem?_eq_some_iff.mp (preserves 0 first.1)).2.trans first.2 |>.symm
        · simp [Nat.ne_of_gt pos, values, Nat.sub_add_cancel pos, Array.getElem?_eq_getElem h]
      · simp [readSignal, dim, h]
  intro row mem
  change evalLinear z row.1 * evalLinear z row.2.1 = evalLinear z row.2.2
  simpa only [eq] using equations row mem

end CleanArkLib
