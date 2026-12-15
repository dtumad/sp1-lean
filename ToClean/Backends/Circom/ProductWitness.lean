/-
Authors: Devon Tuma
-/
module

public import Clean.Backends.Circom.Compile
public import Clean.Circuit.WitnessGeneration
import all Clean.Backends.Circom.Compile

/-! # Witnesses for intermediate multiplication signals in Clean's R1CS backend

The expression flattener records products in reverse allocation order. The evaluator
extends the existing input and local witness signals in that order. It accepts only a
unit-coefficient assignment to the next fresh signal from already available operands.
Clean supplies the variable map, expression compiler and local witness generator.
-/

@[expose] public section

namespace Backends.Circom.ProductWitness
variable {F : Type} [FiniteField F]

/-- Evaluate one linear combination, rejecting references outside the current signal array. -/
def linear? (signals : Array F) : List (Nat × F) → Option F
  | [] => some 0
  | (i, k) :: rest => signals[i]?.bind fun x => (linear? signals rest).map (fun tail => k * x + tail)

/-- Evaluate Clean's intermediate product definitions in forward allocation order. -/
def fill? (signals : Array F) : List (Constraint F) → Option (Array F)
  | [] => some signals
  | (left, right, out) :: rows =>
    if out = [(signals.size, 1)] then
      (linear? signals left).bind fun a =>
      (linear? signals right).bind fun b => fill? (signals.push (a * b)) rows
    else none

/-- The complete array retains the values assigned to its initial signals. -/
def Extends (first last : Array F) : Prop := ∀ i (h : i < first.size), last[i]? = some first[i]

omit [FiniteField F] in
private theorem extends_refl (a : Array F) : Extends a a := fun _ h => Array.getElem?_eq_getElem h

omit [FiniteField F] in
private theorem extends_push (a : Array F) (x : F) : Extends a (a.push x) := by
  intro i hi
  simp [Array.getElem?_eq_getElem (show i < (a.push x).size by simpa using Nat.lt_succ_of_lt hi), Array.getElem_push_lt hi]

omit [FiniteField F] in
private theorem Extends.trans {a b c : Array F} (ab : Extends a b) (bc : Extends b c) : Extends a c := by
  intro i hi
  obtain ⟨inside, same⟩ := Array.getElem?_eq_some_iff.mp (ab i hi)
  rw [bc i inside, same]

theorem linear?_extends {a b : Array F} (prefixOk : Extends a b) (ts : List (Nat × F)) {v : F}
    (ok : linear? a ts = some v) : linear? b ts = some v := by
  induction ts generalizing v with
  | nil => exact ok
  | cons term rest ih =>
    obtain ⟨i, k⟩ := term
    simp only [linear?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ok ⊢
    obtain ⟨x, atI, y, tail, rfl⟩ := ok
    obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp atI
    exact ⟨_, prefixOk i inside, _, ih tail, rfl⟩

/-- Each recorded equation holds on the completed array at its own signal indices. -/
def Satisfies (signals : Array F) (r : Constraint F) : Prop :=
  ∃ a b, linear? signals r.1 = some a ∧ linear? signals r.2.1 = some b ∧ linear? signals r.2.2 = some (a * b)

private theorem satisfies_extends {a b : Array F} {r : Constraint F} (extendsAB : Extends a b)
    (ok : Satisfies a r) : Satisfies b r := by
  obtain ⟨l, r, hl, hr, out⟩ := ok
  exact ⟨l, r, linear?_extends extendsAB _ hl, linear?_extends extendsAB _ hr, linear?_extends extendsAB _ out⟩

/-- A successful product extension preserves the supplied signals, adds exactly one
signal per definition, and satisfies every definition simultaneously. -/
theorem fill?_sound {base out : Array F} (rows : List (Constraint F)) (ok : fill? base rows = some out) :
    Extends base out ∧ out.size = base.size + rows.length ∧ ∀ r ∈ rows, Satisfies out r := by
  induction rows generalizing base with
  | nil =>
    have : base = out := by simpa [fill?] using ok
    subst out
    exact ⟨extends_refl _, by simp, by simp⟩
  | cons row rest ih =>
    obtain ⟨l, r, o⟩ := row
    simp only [fill?] at ok
    split at ok
    next good =>
      subst o
      obtain ⟨a, hl, intermediate⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨b, hr, next⟩ := Option.bind_eq_some_iff.mp intermediate
      obtain ⟨extendsLast, size, tail⟩ := ih next
      have grows := extends_push base (a * b)
      have length : out.size = base.size + (rest.length + 1) := by
        simp only [Array.size_push] at size
        omega
      refine ⟨grows.trans extendsLast, length, ?_⟩
      intro row mem
      rcases List.mem_cons.mp mem with rfl | old
      · apply satisfies_extends extendsLast
        refine ⟨a, b, linear?_extends grows _ hl, linear?_extends grows _ hr, ?_⟩
        simp [linear?]
      · exact tail row old
    next => contradiction

/-- Every term refers to a signal strictly before the next allocation. -/
def Before (n : Nat) (terms : List (Nat × F)) := ∀ t ∈ terms, t.1 < n

/-- Products are ordered when both operands already exist and the destination is the next signal. -/
def Ordered (n : Nat) : List (Constraint F) → Prop
  | [] => True
  | (l, r, o) :: rest => Before n l ∧ Before n r ∧ o = [(n, 1)] ∧ Ordered (n + 1) rest

private theorem linear?_exists (a : Array F) {ts : List (Nat × F)} (bound : Before a.size ts) :
    ∃ v, linear? a ts = some v := by
  induction ts with
  | nil => exact ⟨0, rfl⟩
  | cons term rest ih =>
    obtain ⟨i, k⟩ := term
    have inside := bound (i, k) (by simp)
    obtain ⟨v, hv⟩ := ih (fun t mem => bound t (.tail _ mem))
    exact ⟨k * a[i] + v, by simp [linear?, Array.getElem?_eq_getElem inside, hv]⟩

/-- Forward evaluation always succeeds on an ordered sequence of products. -/
theorem fill?_complete (base : Array F) (rows : List (Constraint F)) (ready : Ordered base.size rows) :
    ∃ out, fill? base rows = some out := by
  induction rows generalizing base with
  | nil => exact ⟨base, rfl⟩
  | cons row rest ih =>
    obtain ⟨l, r, o⟩ := row
    obtain ⟨left, right, rfl, tail⟩ := ready
    obtain ⟨a, ha⟩ := linear?_exists base left
    obtain ⟨b, hb⟩ := linear?_exists base right
    obtain ⟨out, ho⟩ := ih (base.push (a * b)) (by simpa using tail)
    exact ⟨out, by simp [fill?, ha, hb, ho]⟩

/-- Inputs of an expression resolve to signals already supplied by the caller. -/
def InputsBefore (vm : VarMap) (n : Nat) : Expression F → Prop
  | .var i => signalOfVar vm i.index < n
  | .const _ => True
  | .add a b | .mul a b => InputsBefore vm n a ∧ InputsBefore vm n b

omit [FiniteField F] in
theorem InputsBefore.mono {vm : VarMap} {m n : Nat} (le : m ≤ n) (e : Expression F)
    (h : InputsBefore vm m e) : InputsBefore vm n e := by
  induction e with
  | var _ => exact Nat.lt_of_lt_of_le h le
  | const _ => trivial
  | add _ _ ia ib | mul _ _ ia ib => exact ⟨ia h.1, ib h.2⟩

omit [FiniteField F] in
theorem Before.mono {m n : Nat} {xs : List (Nat × F)} (h : Before m xs) (le : m ≤ n) :
    Before n xs := fun t mem => (h t mem).trans_le le

theorem Before.scale {n : Nat} {xs : List (Nat × F)} (h : Before n xs) (c : F) :
    Before n (scaleLinComb c xs) := by
  intro t mem
  unfold scaleLinComb at mem
  obtain ⟨⟨i, k⟩, member, rfl⟩ := List.mem_map.mp mem
  exact h (i, k) member

theorem Before.add {n : Nat} (xs ys : List (Nat × F)) (l : Before n xs) (r : Before n ys) :
    Before n (addLinCombs xs ys) := by
  fun_induction addLinCombs xs ys <;> simp_all [Before] <;> grind

private theorem Ordered.append {m : Nat} {xs ys : List (Constraint F)} (a : Ordered m xs)
    (b : Ordered (m + xs.length) ys) : Ordered m (xs ++ ys) := by
  induction xs generalizing m with
  | nil => simpa using b
  | cons x xs ih =>
    obtain ⟨l, r, o⟩ := x
    obtain ⟨left, right, dest, rest⟩ := a
    change Ordered (m + (xs.length + 1)) ys at b
    refine ⟨left, right, dest, ih rest ?_⟩
    simpa only [Nat.add_right_comm m 1, Nat.add_assoc] using b

/-- The compiler prepends exactly a sequence of fresh product equations to its accumulator. -/
def Allocates (s t : FlattenState F) : Prop :=
  ∃ rows, t.constraints = rows.reverse ++ s.constraints ∧
    t.nextSignal = s.nextSignal + rows.length ∧ Ordered s.nextSignal rows

private theorem Allocates.refl (s : FlattenState F) : Allocates s s := ⟨[], by simp, by simp, trivial⟩

theorem Allocates.le {s t : FlattenState F} (h : Allocates s t) : s.nextSignal ≤ t.nextSignal := by
  obtain ⟨rows, _, size, _⟩ := h
  omega

private theorem Allocates.trans {s t u : FlattenState F} (a : Allocates s t) (b : Allocates t u) : Allocates s u := by
  obtain ⟨xs, first, mid, left⟩ := a
  obtain ⟨ys, last, finish, right⟩ := b
  exact ⟨xs ++ ys, by simp only [last, first, List.reverse_append, List.append_assoc],
    by simp only [finish, mid, List.length_append, Nat.add_assoc], left.append (mid ▸ right)⟩

theorem Allocates.product (s : FlattenState F) {l r : List (Nat × F)} (hl : Before s.nextSignal l)
    (hr : Before s.nextSignal r) : Allocates s
      {nextSignal := s.nextSignal + 1, constraints := (l, r,[(s.nextSignal, 1)]) :: s.constraints} :=
  ⟨[(l, r,[(s.nextSignal, 1)])], rfl, rfl, hl, hr, rfl, trivial⟩

/-- Every expression compiled by Clean emits ordered intermediate definitions and returns
a linear combination whose terms are present in the extended assignment. -/
theorem flattenExpr_layout (vm : VarMap) (e : Expression F) (s : FlattenState F)
    (one : 0 < s.nextSignal) (inputs : InputsBefore vm s.nextSignal e) :
    let result := flattenExpr vm e s
    Allocates s result.2 ∧ Before result.2.nextSignal result.1 := by
  induction e generalizing s with
  | var i => exact ⟨.refl _, by simpa [flattenExpr, Before, InputsBefore] using inputs⟩
  | const c => exact ⟨.refl _, by simpa [flattenExpr, Before] using one⟩
  | add a b ha hb =>
    obtain ⟨la, sa, ea⟩ : ∃ la sa, flattenExpr vm a s = (la, sa) := ⟨_, _, rfl⟩
    obtain ⟨lb, sb, eb⟩ : ∃ lb sb, flattenExpr vm b sa = (lb, sb) := ⟨_, _, rfl⟩
    obtain ⟨first, left⟩ := (ea ▸ ha s one inputs.1)
    obtain ⟨second, right⟩ := (eb ▸ hb sa (one.trans_le first.le) (InputsBefore.mono first.le b inputs.2))
    simp only [flattenExpr, ea, eb]
    exact ⟨first.trans second, Before.add la lb (left.mono second.le) right⟩
  | mul a b ha hb =>
    obtain ⟨la, sa, ea⟩ : ∃ la sa, flattenExpr vm a s = (la, sa) := ⟨_, _, rfl⟩
    obtain ⟨lb, sb, eb⟩ : ∃ lb sb, flattenExpr vm b sa = (lb, sb) := ⟨_, _, rfl⟩
    obtain ⟨first, left⟩ := (ea ▸ ha s one inputs.1)
    obtain ⟨second, right⟩ := (eb ▸ hb sa (one.trans_le first.le) (InputsBefore.mono first.le b inputs.2))
    have both := first.trans second
    have lhs := left.mono second.le
    simp only [flattenExpr, ea, eb]
    split
    · exact ⟨both, right.scale _⟩
    · split
      · exact ⟨both, lhs.scale _⟩
      · exact ⟨both.trans (.product sb lhs right), by simp [Before]⟩

/-- Collect the multiplication definitions from Clean's expression flattener in the same
order as its witness backend. Original assertions are checked separately on the completed array. -/
def discover (vm : VarMap) (s : FlattenState F) : List (FlatOperation F) → FlattenState F
  | [] => s
  | .assert e :: rest => discover vm (flattenExpr vm e s).2 rest
  | _ :: rest => discover vm s rest

private theorem discover_allocates (vm : VarMap) (ops : List (FlatOperation F)) (s : FlattenState F)
    (one : 0 < s.nextSignal) (inputs : ∀ e, .assert e ∈ ops → InputsBefore vm s.nextSignal e) :
    Allocates s (discover vm s ops) := by
  induction ops generalizing s with
  | nil => exact .refl s
  | cons op rest ih =>
    have tail (e) (mem : .assert e ∈ rest) := inputs e (List.mem_cons_of_mem op mem)
    cases op with
    | assert e =>
      have step := (flattenExpr_layout vm e s one (inputs e (by simp))).1
      exact step.trans (ih _ (one.trans_le step.le) (fun t mem => InputsBefore.mono step.le t (tail t mem)))
    | witness _ _ | lookup _ | interact _ => exact ih s one tail

/-- Complete an outputs-first R1CS signal vector starting from its constant, ordinary
inputs, outputs and local witnesses in the ordering specified by the upstream variable map. -/
def extend? (vm : VarMap) (ops : List (FlatOperation F)) (base : Array F) : Option (Array F) :=
  fill? base (discover vm { nextSignal := base.size } ops).constraints.reverse

/-- Every well-indexed arithmetic expression gets all its intermediate products. The
length is the compiler's final signal count and all base values are preserved. -/
theorem extend?_complete (vm : VarMap) (ops : List (FlatOperation F)) (base : Array F)
    (one : 0 < base.size) (inputs : ∀ e, .assert e ∈ ops → InputsBefore vm base.size e) :
    let s := discover vm { nextSignal := base.size } ops
    ∃ out, extend? vm ops base = some out ∧ Extends base out ∧ out.size = s.nextSignal ∧
      ∀ row ∈ s.constraints, Satisfies out row := by
  intro s
  obtain ⟨rows, placed, size, ordered⟩ := discover_allocates vm ops { nextSignal := base.size } one inputs
  change s.constraints = rows.reverse ++ [] at placed
  change s.nextSignal = base.size + rows.length at size
  rw [List.append_nil] at placed
  obtain ⟨out, filled⟩ := fill?_complete base rows ordered
  obtain ⟨extendsBase, length, valid⟩ := fill?_sound rows filled
  refine ⟨out, ?_, extendsBase, length.trans size.symm, ?_⟩
  · change fill? base s.constraints.reverse = some out
    rwa [placed, List.reverse_reverse]
  · intro row mem
    exact valid row (List.mem_reverse.mp (placed ▸ mem))

/-- Append previously emitted equations without changing the signal allocation. -/
def withPrior (s : FlattenState F) (prior : List (Constraint F)) : FlattenState F :=
  { s with constraints := s.constraints ++ prior}

/-- The compiler reads its counter and only prepends to its stored equations. -/
theorem flattenExpr_withPrior (vm : VarMap) (e : Expression F) (s : FlattenState F) (prior : List (Constraint F)) :
    flattenExpr vm e (withPrior s prior) =
      let (lc, t) := flattenExpr vm e s
      (lc, withPrior t prior) := by
  induction e generalizing s with
  | var | const => rfl
  | add a b ha hb | mul a b ha hb =>
    obtain ⟨la, sa, ea⟩ : ∃ la sa, flattenExpr vm a s = (la, sa) := ⟨_, _, rfl⟩
    obtain ⟨lb, sb, eb⟩ : ∃ lb sb, flattenExpr vm b sa = (lb, sb) := ⟨_, _, rfl⟩
    simp only [flattenExpr, ha, hb, ea, eb]
    all_goals repeat' first | rfl | split

theorem discover_withPrior (vm : VarMap) (ops : List (FlatOperation F)) (s : FlattenState F)
    (prior : List (Constraint F)) : discover vm (withPrior s prior) ops = withPrior (discover vm s ops) prior := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | assert e =>
      obtain ⟨lc, t, eqn⟩ : ∃ lc t, flattenExpr vm e s = (lc, t) := ⟨_, _, rfl⟩
      simp only [discover, flattenExpr_withPrior, eqn, ih]
    | witness _ _ | lookup _ | interact _ => exact ih s

/-- Construct the full signal vector of an assertion with no output wires. Clean's
local witness generator accepts the same prover data and hints as the source circuit. -/
def assertionAssignment? (fieldPrime numWords : Nat) (ops : List (FlatOperation F)) (inputs : Array F)
    (data : ProverData F := .empty F) (hint : ProverHint F := .empty F) : Option (Array F) :=
  extend? (VarMap.init inputs.size numWords fieldPrime) ops (#[1] ++ FlatOperation.witgen data hint ops inputs)

end Backends.Circom.ProductWitness
