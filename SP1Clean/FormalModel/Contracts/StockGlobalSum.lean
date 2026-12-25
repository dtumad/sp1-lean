module

public import SP1Clean.FormalModel.Contracts.CoreProofValues
public import SP1Clean.Math.SepticField
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! # The released Core verifier's global cumulative sum

The verifying key opens the initial digest. Each shard contributes an affine point over
the degree-seven KoalaBear extension. SP1 checks six incomplete additions per shard and
requires the final digest to equal its published offset point.
-/

public section

namespace SP1Clean.FormalModel.StockGlobalSum

open Septic
/-- Two affine coordinates in the released degree-seven extension. -/
abbrev Coords := K × K

/-- SP1's short Weierstrass equation has coefficients 45 and 41·z³. -/
@[expose] def curve : WeierstrassCurve.Affine K :=
  ⟨0,0,0,45,CompPoly.Extension.Ext.ofVector #v[0,0,0,41,0,0,0]⟩

/-- Decode the two seven-limb coordinates without changing their basis. -/
@[expose] def coords (d : SP1SepticDigest KoalaBear.Field) : Coords := (⟨d.x⟩,⟨d.y⟩)

/-- Wire representation of the group identity used by the SP1 digest scheme. -/
@[expose] def offset : Coords :=
  (⟨#v[0x1414213,0x5623730,0x9504880,0x1688724,0x2096980,0x7856967,0x1875376]⟩,
   ⟨#v[2020310104,1513506566,1843922297,2003644209,805967281,1882435203,1623804682]⟩)

/-- Auxiliary starting point used by released checked addition. -/
@[expose] def start : Coords :=
  (⟨#v[0x1732050,0x8075688,0x7729352,0x7446341,0x5058723,0x6694280,0x5253810]⟩,
   ⟨#v[1095433104,7540207,1124564165,2035506693,11121645,102781365,398772161]⟩)

private theorem nonsingular_of_square (p : Coords) (xx : K)
    (square : CompPoly.Extension.Ext.mulTbl p.1 p.1 = xx)
    (equation : CompPoly.Extension.Ext.mulTbl p.2 p.2 =
      CompPoly.Extension.Ext.mulTbl xx p.1 + CompPoly.Extension.Ext.mulTbl (45 : K) p.1 + curve.a₆)
    (regular : p.2 + p.2 ≠ 0) : curve.Nonsingular p.1 p.2 := by
  rw [curve.nonsingular_iff',curve.equation_iff]
  have mul_eq (a b : K) : a * b = CompPoly.Extension.Ext.mulTbl a b := by
    change CompPoly.Extension.Ext.mul a b = _
    rw [CompPoly.Extension.Ext.mul_eq_mulTbl]
  constructor
  · simp only [curve,zero_mul,add_zero,pow_succ,pow_zero,one_mul]
    simpa only [mul_eq,square,curve] using equation
  · right
    simpa only [curve,zero_mul,add_zero,two_mul] using regular

/-- The published digest offset is a nonsingular point of the released curve. -/
theorem offset_nonsingular : curve.Nonsingular offset.1 offset.2 := by
  apply nonsingular_of_square offset ⟨#v[117897610, 227660724, 1877443178, 526671222, 1632263916, 258702224, 1938103395]⟩
  · decide +kernel
  · decide +kernel
  · decide

/-- The auxiliary point used in the incomplete addition formula is nonsingular. -/
theorem start_nonsingular : curve.Nonsingular start.1 start.2 := by
  apply nonsingular_of_square start ⟨#v[790307522, 1298185214, 1419886444, 1210844372, 1795303279, 280418229, 1866327570]⟩
  · decide +kernel
  · decide +kernel
  · decide

/-- The on-wire zero interpreted as a point of Mathlib's curve group. -/
@[expose] def offsetPoint : curve.Point := .some _ _ offset_nonsingular

private def startPoint : curve.Point := .some _ _ start_nonsingular

/-- Negate an encoded point in the released curve model. -/
@[expose] def neg (p : Coords) : Coords := (p.1,curve.negY p.1 p.2)

/-- Released incomplete addition rejects equal x-coordinates, including a doubling.
Mathlib supplies both coordinates of the ordinary group law on the secant branch. -/
@[expose] def add? (p q : Coords) : Option Coords :=
  if p.1 = q.1 then none else
    let m := curve.slope p.1 q.1 p.2 q.2
    some (curve.addX p.1 q.1 m,curve.addY p.1 q.1 p.2 m)

/-- Coordinates of a genuine affine point in Mathlib's complete curve group. -/
@[expose] def Represents (p : Coords) (P : curve.Point) : Prop :=
  ∃ h : curve.Nonsingular p.1 p.2, P = .some _ _ h

theorem Represents.neg {p : Coords} {P : curve.Point} (rep : Represents p P) :
    Represents (neg p) (-P) := by
  obtain ⟨h,rfl⟩ := rep
  exact ⟨(curve.nonsingular_neg ..).mpr h,rfl⟩

theorem add?_eq_none (p q : Coords) : add? p q = none ↔ p.1 = q.1 := by
  simp [add?]

private theorem add?_represents {p q r : Coords} {P Q : curve.Point} (left : Represents p P) (right : Represents q Q)
    (ok : add? p q = some r) : Represents r (P + Q) := by
  obtain ⟨hp,rfl⟩ := left
  obtain ⟨hq,rfl⟩ := right
  unfold add? at ok
  split at ok
  next => contradiction
  next different =>
    cases ok
    have secant : ¬(p.1 = q.1 ∧ p.2 = curve.negY q.1 q.2) := fun eq => different eq.1
    exact ⟨WeierstrassCurve.Affine.nonsingular_add hp hq secant,
      WeierstrassCurve.Affine.Point.add_some secant⟩

/-- Preserve all six exceptional cases in `SepticDigest::checked_add`. -/
@[expose] def checkedAdd (a b : Coords) : Option Coords := do
  let p ← add? start a
  let p ← add? p (neg offset)
  let p ← add? p b
  let p ← add? p (neg offset)
  let p ← add? p offset
  add? p (neg start)

/-- For genuine points every successful released operation adds one contribution relative
to the digest offset. The six denominator checks stay inside the executable verifier. -/
theorem checkedAdd_represents {a b c : Coords} {A B : curve.Point} (ha : Represents a A)
    (hb : Represents b B) (ok : checkedAdd a b = some c) : Represents c (A + B - offsetPoint) := by
  have ho : Represents offset offsetPoint := ⟨offset_nonsingular,rfl⟩
  have hs : Represents start startPoint := ⟨start_nonsingular,rfl⟩
  obtain ⟨_,h₁,t₁⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,h₂,t₂⟩ := Option.bind_eq_some_iff.mp t₁
  obtain ⟨_,h₃,t₃⟩ := Option.bind_eq_some_iff.mp t₂
  obtain ⟨_,h₄,t₄⟩ := Option.bind_eq_some_iff.mp t₃
  obtain ⟨_,h₅,h₆⟩ := Option.bind_eq_some_iff.mp t₄
  have r₁ := add?_represents hs ha h₁
  have r₂ := add?_represents r₁ ho.neg h₂
  have r₃ := add?_represents r₂ hb h₃
  have r₄ := add?_represents r₃ ho.neg h₄
  have r₅ := add?_represents r₄ ho h₅
  convert add?_represents r₅ hs.neg h₆ using 1
  abel

/-- Accumulate the decoded shard digests starting at the actual key field. -/
@[expose] def scan (initial : Coords) (records : List (SP1PublicValues KoalaBear.Field)) : Option Coords :=
  records.foldlM (fun acc v => checkedAdd acc (coords v.global_cumulative_sum)) initial

theorem scan_append (initial : Coords) (first second : List (SP1PublicValues KoalaBear.Field)) :
    scan initial (first ++ second) = (scan initial first).bind (fun mid => scan mid second) :=
  List.foldlM_append

/-- Across any list of real curve points the verifier accumulates their sum relative to the
offset, while preserving all intermediate checks in the original record order. -/
theorem scan_represents {initial final : Coords} {I : curve.Point}
    {records : List (SP1PublicValues KoalaBear.Field)} {points : List curve.Point}
    (aligned : List.Forall₂ (fun v P => Represents (coords v.global_cumulative_sum) P) records points)
    (initialPoint : Represents initial I) (ok : scan initial records = some final) :
    Represents final (I + (points.map (· - offsetPoint)).sum) := by
  induction aligned generalizing initial I with
  | nil =>
    have eq : initial = final := Option.some.inj ok
    simpa [← eq] using initialPoint
  | cons h _ ih =>
    obtain ⟨mid,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    have next := checkedAdd_represents initialPoint h step
    have done := ih next rest
    convert done using 1
    simp only [List.map_cons,List.sum_cons]
    abel

/-- The released terminal check also enforces the strict shard-count limit of 2²⁴. -/
@[expose] def check {D : Type} (key : SP1MachineVerifyingKey KoalaBear.Field D)
    (records : List (SP1PublicValues KoalaBear.Field)) : Bool :=
  decide (records.length < 2^24) && decide (scan (coords key.initial_global_cumulative_sum) records = some offset)

/-- Exact acceptance for arbitrary submitted coordinates. -/
theorem check_iff {D : Type} (key : SP1MachineVerifyingKey KoalaBear.Field D)
    (records : List (SP1PublicValues KoalaBear.Field)) :
    check key records = true ↔ records.length < 2^24 ∧ scan (coords key.initial_global_cumulative_sum) records = some offset := by
  simp [check]

/-- For curve-point inputs, acceptance is equivalent to a defined released computation
and cancellation of the mathematical group sum relative to the encoded identity. -/
theorem check_iff_group {D : Type} (key : SP1MachineVerifyingKey KoalaBear.Field D)
    {records : List (SP1PublicValues KoalaBear.Field)} {points : List curve.Point} {I : curve.Point}
    (initial : Represents (coords key.initial_global_cumulative_sum) I)
    (aligned : List.Forall₂ (fun v P => Represents (coords v.global_cumulative_sum) P) records points) :
    check key records = true ↔ records.length < 2^24 ∧
      (scan (coords key.initial_global_cumulative_sum) records).isSome ∧
      I + (points.map (· - offsetPoint)).sum = offsetPoint := by
  rw [check_iff]
  cases found : scan (coords key.initial_global_cumulative_sum) records with
  | none => simp
  | some p =>
    obtain ⟨h,rep⟩ := scan_represents aligned initial found
    constructor
    · rintro ⟨bound,last⟩
      cases Option.some.inj last
      exact ⟨bound,rfl,rep⟩
    · rintro ⟨bound,_,equal⟩
      have same := rep.symm.trans equal
      change WeierstrassCurve.Affine.Point.some _ _ h = .some _ _ offset_nonsingular at same
      injection same with x y
      exact ⟨bound,congrArg some (Prod.ext x y)⟩

end SP1Clean.FormalModel.StockGlobalSum
