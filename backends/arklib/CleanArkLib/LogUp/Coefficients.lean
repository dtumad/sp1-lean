module

public import CleanArkLib.LogUp.Claim
public import CompPoly.Univariate.ToPoly.Degree
import CompPoly.Univariate.ToPoly.RingHom

/-! # Accumulating a degree-five round message

The inner loop reads one affine restriction of each column. Its six
coefficients accumulate directly in the base field, so we normalize a
`CPolynomial` only once per round. `sumLines_eq` checks the result as a
formal polynomial over every finite field, including fields too small
for six-point interpolation.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open CompPoly

variable {F : Type} [FiniteField F] {n : ℕ}

/-- Intercept and slope of one adjacent pair in a Boolean column. -/
@[inline] def Column.segment (v : Column F (n + 1)) (j : Fin (2 ^ n)) : F × F :=
  let a := v[2 * j.val]'(by omega)
  let b := v[2 * j.val + 1]'(by omega)
  (a, b - a)

/-- Degree-one polynomial determined by an intercept and a slope. -/
def Column.affine (d : F × F) : CPolynomial F :=
  CPolynomial.C d.2 * CPolynomial.X + CPolynomial.C d.1

/-- The affine polynomial through each consecutive pair of Boolean values. -/
def Column.line (v : Column F (n + 1)) (j : Fin (2 ^ n)) : CPolynomial F :=
  Column.affine (v.segment j)

/-- Coefficients of the degree-five contribution to the current message. -/
structure Coefficients (F : Type) where
  c0 : F
  c1 : F
  c2 : F
  c3 : F
  c4 : F
  c5 : F

def Coefficients.empty (F : Type) [Zero F] : Coefficients F := ⟨0, 0, 0, 0, 0, 0⟩

@[inline] def Coefficients.add (a b : Coefficients F) : Coefficients F :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩

def Coefficients.poly (a : Coefficients F) : CPolynomial F :=
  let c := CPolynomial.C (R := F)
  let x := CPolynomial.X (R := F)
  c a.c0 + x * (c a.c1 + x * (c a.c2 + x * (c a.c3 + x * (c a.c4 + x * c a.c5))))

/-- Form `a + c * b` with `a = d * u`, `b = d * a - w`, `c = scale * e * d`.
The degree of each factor determines the small convolution below. -/
@[inline] def Coefficients.contribution (scale : F) (d w u e : F × F) : Coefficients F :=
  let a₀ := d.1 * u.1
  let a₁ := d.1 * u.2 + d.2 * u.1
  let a₂ := d.2 * u.2
  let b₀ := d.1 * a₀ - w.1
  let b₁ := d.1 * a₁ + d.2 * a₀ - w.2
  let b₂ := d.1 * a₂ + d.2 * a₁
  let b₃ := d.2 * a₂
  let e₀ := scale * e.1
  let e₁ := scale * e.2
  let c₀ := e₀ * d.1
  let c₁ := e₀ * d.2 + e₁ * d.1
  let c₂ := e₁ * d.2
  ⟨a₀ + c₀ * b₀, a₁ + c₀ * b₁ + c₁ * b₀, a₂ + c₀ * b₂ + c₁ * b₁ + c₂ * b₀,
    c₀ * b₃ + c₁ * b₂ + c₂ * b₁, c₁ * b₃ + c₂ * b₂, c₂ * b₃⟩

private theorem Coefficients.poly_empty : (Coefficients.empty F).poly = 0 := by
  apply CPolynomial.toPoly_injective
  simp [poly, empty]

private theorem Coefficients.poly_add (a b : Coefficients F) :
    (a.add b).poly = a.poly + b.poly := by
  apply CPolynomial.toPoly_injective
  simp only [poly, add, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.X_toPoly,
    CPolynomial.C_toPoly, map_add]
  ring

private theorem poly_coefficients (a : F) (d w u e : F × F) :
    (Coefficients.contribution a d w u e).poly =
      combine (Column.affine d) (Column.affine w) (Column.affine u)
        (CPolynomial.C a * Column.affine e) := by
  apply CPolynomial.toPoly_injective
  simp only [Coefficients.contribution, Coefficients.poly, Column.affine, combine,
    CPolynomial.toPoly_add, CPolynomial.toPoly_sub, CPolynomial.toPoly_pow, CPolynomial.toPoly_mul, CPolynomial.X_toPoly,
    CPolynomial.C_toPoly, map_add, map_sub, map_mul]
  ring

private theorem fold_poly (m : ℕ) (f : Fin m → Coefficients F) :
    (Fin.foldl m (fun a i => a.add (f i)) (Coefficients.empty F)).poly =
      ∑ i, (f i).poly := by
  induction m with
  | zero => simp [Coefficients.poly_empty]
  | succ m ih => rw [Fin.foldl_succ_last, Coefficients.poly_add, Fin.sum_univ_castSucc, ih]

/-- Accumulate every pair's contribution in one traversal. -/
def sumLines (d w u e : Column F (n + 1)) (scale : F) : CPolynomial F :=
  (Fin.foldl (2 ^ n) (fun p j => p.add (Coefficients.contribution scale
    (d.segment j) (w.segment j) (u.segment j) (e.segment j))) (Coefficients.empty F)).poly

/-- The coefficient loop computes exactly the formal sum of restrictions. -/
theorem sumLines_eq (d w u e : Column F (n + 1)) (scale : F) :
    sumLines d w u e scale =
      ∑ j, combine (d.line j) (w.line j) (u.line j) (CPolynomial.C scale * e.line j) := by
  rw [sumLines, fold_poly]
  simp only [poly_coefficients, Column.line]

end CleanArkLib.LogUp
