module

public import CleanArkLib
import all Clean.Backends.Circom.Compile
public import Clean.Backends.Circom.R1CS
public import Clean.Circuit.Subcircuit
import all Clean.Backends.Circom.R1CS

/-! # Soundness of Clean's arithmetic lowering to ArkLib R1CS

An assignment satisfying the emitted rank-one equations satisfies each original Clean
operation in the environment induced by the backend's outputs-first signal map. For a
bundled formal assertion this gives its semantic specification under its source assumptions.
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

end CleanArkLib
