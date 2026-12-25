module

public import Clean.Gadgets.IsEqual

/-! # Reading an association list in a circuit

The keys, values, query and fallback can all be private. The first matching key
determines every output limb. A caller can prepend an overlay to public ROM or
include an occupancy bit in the key. This extends Clean's equality gadget with
a functional read that also specifies missing keys and repeated writes.
-/

@[expose] public section

open Clean

namespace Gadgets.AssocRead
open Circuit
variable {F : Type} [FiniteField F] [DecidableEq F]
variable (K : TypeMap) [ProvableType K] [DecidableEq (K F)]

/-- Candidate key/value rows, followed by the query and the value for a missing key. -/
abbrev Input (width count : Nat) :=
  ProvablePair (ProvableVector (ProvablePair K (fields width)) count) (ProvablePair K (fields width))

/-- The two branches use a single copy of the remaining read expression. -/
def select (rows : List (Expression F × Expression F)) (fallback : Expression F) : Expression F :=
  rows.foldr (fun (hit, value) rest => hit * value + (1 - hit) * rest) fallback

/-- Compare keys once per row, sharing the resulting flags between all output limbs. -/
def main (width count : Nat) (x : Var (Input K width count) F) : Circuit F (Var (fields width) F) := do
  let hits ← Circuit.map x.1 fun row => IsEqual.circuit (α := K) (x.2.1,row.1)
  return Vector.ofFn fun j : Fin width =>
    select ((List.finRange count).map fun i => (hits[i],x.1[i].2[j])) x.2.2[j]

variable {K} {width count : Nat}

omit [DecidableEq F] [ProvableType K] in
private theorem eval_select (env : Environment F) (q : K F) (es : Fin count → K F × Vector F width)
    (signals : Fin count → Expression F) (values : Fin count → Expression F) (fallback : Expression F)
    (d : Vector F width) (j : Fin width) (indices : List (Fin count))
    (flags : ∀ i, env (signals i) = if q = (es i).1 then 1 else 0)
    (data : ∀ i, env (values i) = (es i).2[j]) (base : env fallback = d[j]) :
    env (select (indices.map fun i => (signals i,values i)) fallback) =
      (((indices.map es).lookup q).getD d)[j] := by
  induction indices with
  | nil => exact base
  | cons i rest ih =>
    obtain ⟨a,b,e⟩ : ∃ a b, es i = (a,b) := ⟨_,_,rfl⟩
    by_cases same : q = a
    · simp [select, circuit_norm, flags, data, e, same]
    · simpa [select, circuit_norm, flags, e, same, List.lookup_cons, beq_eq_false_iff_ne.mpr same] using ih

omit [DecidableEq F] in
private theorem eval_select_congr {ι : Type} (env env' : Environment F) (indices : List ι)
    (hits values : ι → Expression F) (fallback : Expression F)
    (flags : ∀ i, env (hits i) = env' (hits i))
    (data : ∀ i, env (values i) = env' (values i)) (base : env fallback = env' fallback) :
    env (select (indices.map fun i => (hits i, values i)) fallback) =
    env' (select (indices.map fun i => (hits i, values i)) fallback) := by
  induction indices with
  | nil => exact base
  | cons i rest ih =>
    simpa only [select, List.map_cons, List.foldr_cons, circuit_norm, flags, data] using
      congrArg (fun v => env' (hits i) * env' (values i) + (1 - env' (hits i)) * v) ih

/-- A private-key read has no precondition on key uniqueness, field size or fallback. -/
def circuit (K : TypeMap) [ProvableType K] [DecidableEq (K F)] (width count : Nat) :
    FormalCircuit F (Input K width count) (fields width) where
  main := main K width count
  computableWitnesses := by
    intro n ⟨rows,q,d⟩ env env'
    simp only [main, circuit_norm, Nat.add_zero, Prod.mk.injEq]
    have row {i : Fin count} (h : eval env.toEnvironment rows = eval env'.toEnvironment rows) :=
      (getElem_eval_vector env.toEnvironment rows i.val i.isLt).trans
        ((congrArg (fun xs => xs[i.val]) h).trans (getElem_eval_vector env'.toEnvironment rows i.val i.isLt).symm)
    constructor
    · intro i h
      apply FormalCircuit.toSubcircuit_computableWitnesses _ rfl
      intro _
      simpa only [circuit_norm, Prod.mk.injEq] using And.intro h.2.1 (congrArg Prod.fst (row (i := i) h.1))
    · intro h agrees
      apply Vector.ext
      intro j hj
      simp only [Vector.getElem_ofFn, Vector.getElem_mapIdx]
      apply eval_select_congr
      · intro i
        apply FormalCircuitBase.eval_output_congr_field
        · apply agrees.of_le
          let m := (IsEqual.circuit (F := F) (α := K)).localLength (q, rows[i.val].1)
          change n + i.val * m + m ≤ n + count * m
          rw [Nat.add_assoc, ← Nat.succ_mul]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right m i.isLt) n
        · simpa only [CircuitType.eval_var_prover_to_verifier, circuit_norm, Prod.mk.injEq] using
            And.intro h.2.1 (congrArg Prod.fst (row (i := i) h.1))
      · intro i
        simpa only [circuit_norm, ProvableType.Clean.getElem_eval_fields] using
          congrArg (fun x => x.2[j]) (row (i := i) h.1)
      · simpa only [ProvableType.Clean.getElem_eval_fields] using congrArg (fun xs => xs[j]) h.2.2
  Spec x y := y = (x.1.toList.lookup x.2.1).getD x.2.2
  soundness := by
    circuit_proof_start [IsEqual.circuit, IsEqual.Spec, IsEqual.Assumptions]
    subst input
    apply Vector.ext
    intro j hj
    let k : Fin width := ⟨j,hj⟩
    simp only [Vector.getElem_ofFn, Vector.getElem_mapIdx]
    let rows := eval env input_var.1
    have same : (List.finRange count).map (fun i => rows[i.val]) = rows.toList := by
      rw [← List.ofFn_eq_map, ← Vector.toList_ofFn, Vector.ofFn_getElem]
    rw [← same]
    apply eval_select env _ _ _ _ _ _ k
    · intro i
      dsimp only [rows]
      rw [← getElem_eval_vector (α := ProvablePair K (fields width))]
      simpa only [circuit_norm] using h_holds i
    · intro i
      dsimp only [rows]
      rw [← getElem_eval_vector (α := ProvablePair K (fields width))]
      simp [k, circuit_norm, ProvableType.Clean.getElem_eval_fields]
    · simp [k, circuit_norm, ProvableType.Clean.getElem_eval_fields]
  completeness := by
    circuit_proof_start [IsEqual.circuit, IsEqual.Spec, IsEqual.Assumptions]

/-- Check an observed value at any nonzero weight. Disabled physical slots may carry arbitrary cells. -/
def check (K : TypeMap) [ProvableType K] [DecidableEq (K F)] (width count : Nat) :
    FormalAssertion F (ProvablePair (Input K width count) (ProvablePair (fields width) field)) where
  main x := do
    let actual ← circuit K width count x.1
    forEach (Vector.ofFn fun i : Fin width => x.2.2 * (actual[i] - x.2.1[i])) assertZero
  Spec x := x.2.2 ≠ 0 → (x.1.1.toList.lookup x.1.2.1).getD x.1.2.2 = x.2.1
  soundness := by
    circuit_proof_start [circuit]
    subst input
    obtain ⟨read, checks⟩ := h_holds
    intro active
    apply Vector.ext
    intro i hi
    have eq := (mul_eq_zero.mp (checks ⟨i,hi⟩)).resolve_left active
    simpa only [← read, Vector.getElem_ofFn, ProvableType.Clean.getElem_eval_fields] using sub_eq_zero.mp eq
  completeness := by
    circuit_proof_start [circuit]
    subst input
    intro i
    by_cases active : env input_var.2.2 = 0
    · simp only [active, zero_mul]
    · have same := h_env.trans (h_spec active)
      have eq := congrArg (fun v : Vector F width => v[i.val]) same
      simp only [Vector.getElem_ofFn] at eq
      exact mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr eq))

end Gadgets.AssocRead
