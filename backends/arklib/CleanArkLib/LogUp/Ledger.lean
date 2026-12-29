module

public import ToClean.Air.ChannelSource
public import ArkLib.Data.Polynomial.LogDerivative
public import Mathlib.Algebra.Polynomial.OfFn

/-! # Clean channels as ArkLib weighted lists

The list contains the signed field multiplicities of all physical sites.
ArkLib groups these by the original tuple before we choose any scalar
projection or compute quotients. A scalar encoding that separates the
observed tuples also gives an exact rational-function check. Random
compression need not separate them. The interactive protocol bounds its
error independently.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open Clean.Air.Flat.LogUpCircuit

private theorem netMult_ofFn {K R : Type*} [DecidableEq K] [AddCommMonoid R]
    {n : ℕ} (rows : Fin n → K × R) (key : K) :
    List.netMult (List.ofFn rows) key =
      ∑ i : Fin n, if (rows i).1 = key then (rows i).2 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.netMult_cons, Fin.sum_univ_succ, ih]

variable {F : Type} [FiniteField F] {w k : ℕ}

/-- Keep the original physical order, including repeated keys and zero weights. -/
def entries (x : Input w k F) : List (Vector F w × F) :=
  List.ofFn fun i : Fin k => (x.1[i], x.2[i])

/-- The exact balance predicates agree over the original field. -/
theorem balanced_iff_entries (x : Input w k F) : Balanced x ↔ List.Balanced (entries x) := by
  simp only [entries, List.Balanced, netMult_ofFn]
  constructor
  · intro good key
    by_cases present : ∃ i : Fin k, x.1[i] = key
    · obtain ⟨i, rfl⟩ := present
      exact good i
    · exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => present ⟨j, h⟩
  · exact fun good i => good x.1[i]

/-- A balanced ledger cancels under every projection additive in the signed
weight. In particular this covers evaluation at poles, where division is zero. -/
theorem weighted_sum_eq_zero {M : Type*} [AddCommMonoid M] {x : Input w k F}
    (good : Balanced x) (g : Vector F w → F →+ M) :
    ∑ i : Fin k, g x.1[i] x.2[i] = 0 := by
  have grouped := List.sum_map_eq_sum_netMult g (entries x) ((entries x).map Prod.fst).toFinset
    (fun p hp => List.mem_toFinset.mpr (List.mem_map_of_mem hp))
  rw [Finset.sum_eq_zero fun key _ => by rw [(balanced_iff_entries x).mp good key, map_zero]] at grouped
  simpa only [entries, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using grouped

section
variable {E : Type*} [Field E] (embed : F →+* E) (key : Vector F w → E)

/-- Interpret the terms in a field extension after choosing a scalar encoding. -/
def terms (x : Input w k F) : List (E × E) :=
  List.ofFn fun i : Fin k => (key x.1[i], embed x.2[i])

/-- Even a projection with collisions preserves exact balance in this direction. -/
theorem logDerivSum_eq_zero {x : Input w k F} (good : Balanced x) :
    RatFunc.logDerivSum (terms embed key x) = 0 := by
  classical
  rw [RatFunc.logDerivSum_eq_zero_iff]
  intro a
  rw [terms, netMult_ofFn]
  let g (v : Vector F w) : F →+ E := if key v = a then embed.toAddMonoidHom else 0
  refine (Finset.sum_congr rfl ?_).trans (weighted_sum_eq_zero good g)
  intro i _
  dsimp only [g]
  split <;> rfl

/-- The converse needs only separation of tuples actually present. -/
theorem logDerivSum_eq_zero_iff (x : Input w k F)
    (separates : ∀ i j : Fin k, key x.1[i] = key x.1[j] → x.1[i] = x.1[j]) :
    RatFunc.logDerivSum (terms embed key x) = 0 ↔ Balanced x := by
  classical
  refine ⟨fun h i => ?_, logDerivSum_eq_zero _ _⟩
  have eq (j : Fin k) : key x.1[j] = key x.1[i] ↔ x.1[j] = x.1[i] :=
    ⟨separates j i, congrArg key⟩
  have zero := (RatFunc.logDerivSum_eq_zero_iff _).mp h (key x.1[i])
  apply embed.injective
  simpa only [terms, netMult_ofFn, eq, map_sum, apply_ite embed, map_zero] using zero

end

/-- Store the tuple as coefficients in a fresh indeterminate, without
specializing it to a random field element. -/
noncomputable def tupleKey (v : Vector F w) : RatFunc F :=
  algebraMap (Polynomial F) (RatFunc F) (Polynomial.ofFn w fun i => v[i])

/-- Fixed width makes the formal tuple encoding injective even with trailing zeros. -/
theorem tupleKey_injective : Function.Injective (tupleKey (F := F) (w := w)) := by
  intro v u h
  have eq := Polynomial.injective_ofFn w (RatFunc.algebraMap_injective F h)
  exact Vector.ext fun i hi => congrFun eq ⟨i, hi⟩

/-- ArkLib's logarithmic derivative with two formal variables, one to encode
the tuple and one for the poles. No field element is sampled here. -/
noncomputable def logDerivative (x : Input w k F) : RatFunc (RatFunc F) :=
  RatFunc.logDerivSum (terms (algebraMap F (RatFunc F)) tupleKey x)

/-- Exact characterization of the original signed tuple ledger. The interactive
check uses a separate bound for specializing its challenges to field elements. -/
theorem logDerivative_eq_zero_iff (x : Input w k F) : logDerivative x = 0 ↔ Balanced x :=
  logDerivSum_eq_zero_iff _ _ x fun _ _ eq => tupleKey_injective eq

/-- A single opening determines every formal identity. The local checks,
including any bounds needed to interpret field sums as counts, remain explicit. -/
theorem valid_iff_logDerivative {I M : Type*} {d : ℕ}
    (s : Clean.Air.Flat.ChannelSource F I M d) (localOK : M → Prop) (m : M) :
    s.Valid localOK m ↔ localOK m ∧ ∀ i, logDerivative (s.read i m) = 0 := by
  simp only [Clean.Air.Flat.ChannelSource.Valid, logDerivative_eq_zero_iff]

end CleanArkLib.LogUp
