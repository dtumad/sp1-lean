import SP1Clean.FormalModel.Contracts.StockGlobalSum
import SP1Clean.FormalModel.Contracts.StockMemoryLedger
import SP1Clean.Math.SepticRoot
import SP1Clean.Math.StockPoseidon2
import SP1Clean.Semantics.Execution.LoadedWords

/-! # The released program's initial global digest

Program setup absorbs every loaded word and, for untrusted programs, each mapped page.
SP1 tries offsets in increasing order, lifts the first admissible hash to a receive point,
and subtracts it from the digest offset using the complete elliptic-curve group law.
-/

namespace SP1Clean.FormalModel.StockProgramSetup

open Septic StockGlobalSum StockMemoryLedger
/-- The released base field. -/
abbrev F := KoalaBear.Field
/-- Eight KoalaBear elements absorbed by a global interaction. -/
abbrev Message := Vector F 8

/-- Word initialization with the released 16/16/16 address and interleaved value limbs. -/
def memoryMessage (address : Nat) (word : BitVec 64) : Message :=
  let k := Lane.init.encode address
  let v := word.toNat
  #v[2^24,0,k[0],k[1],k[2],
    ((v % 65536 + 65536 * (v / 2^32 % 256) : Nat) : F),
    ((v / 65536 % 65536 + 65536 * (v / 2^40 % 256) : Nat) : F),
    ((v / 2^48 : Nat) : F)]

/-- Page-protection initialization with released 4/16/16 page-index limbs. -/
def pageMessage (page : Nat) (mask : BitVec 8) : Message :=
  let k := Lane.pageInit.encode page
  #v[19 * 2^24,0,k[0],k[1],k[2],(mask.toNat : F),0,0]

/-- The first seven output coordinates of the padded, domain-separated hash trial. -/
def trialX (message : Message) (i : Nat) : K :=
  let m := message.set 7 (message[7] + (2^16 : F) * (i : F))
  let hash := StockPoseidon2.permute (m ++ Vector.replicate 8 (0 : F))
  CompPoly.Extension.Ext.ofFn fun j => hash[j.val]'(by have := j.isLt; change j.val < 7 at this; omega)

/-- Right side of the released short Weierstrass equation. -/
def rhs (x : K) : K := x ^ 3 + 45 * x + curve.a₆

private theorem regular {x y : K} (eqn : y ^ 2 = rhs x) (sign : Receive y) : curve.Nonsingular x y := by
  rw [curve.nonsingular_iff',curve.equation_iff]
  constructor
  · simpa [curve,rhs] using eqn
  · right
    have nz : y ≠ 0 := by
      rintro rfl
      simp [Receive,CompPoly.Extension.Ext.coeff_zero] at sign
    have two : (2 : K) ≠ 0 := by
      simpa only [map_ofNat,map_zero] using
        (algebraMap F K).injective.ne (by decide : (2 : F) ≠ 0)
    simpa [curve] using mul_ne_zero two nz

private def pointAt? (x : K) : Option curve.Point :=
  match h : receiveRoot? (rhs x) with
  | none => none
  | some y =>
    let valid := (receiveRoot?_eq_some_iff _ _).mp h
    some (.some x y (regular valid.1 valid.2))

private theorem pointAt?_eq_some_iff (x : K) (p : curve.Point) :
    pointAt? x = some p ↔ ∃ y, y ^ 2 = rhs x ∧ Receive y ∧ Represents (x,y) p := by
  unfold pointAt?
  split
  next h =>
    constructor
    · simp
    · rintro ⟨y,sq,sign,_⟩
      have := (receiveRoot?_eq_some_iff _ _).mpr ⟨sq,sign⟩
      simp_all
  next y h =>
    obtain ⟨sq,sign⟩ := (receiveRoot?_eq_some_iff _ _).mp h
    constructor
    · rintro ⟨⟩
      exact ⟨y,sq,sign,_,rfl⟩
    · rintro ⟨z,sz,rz,_,rfl⟩
      obtain rfl := Option.some.inj (h.symm.trans ((receiveRoot?_eq_some_iff _ _).mpr ⟨sz,rz⟩))
      rfl

/-- A trial succeeds exactly when its hash admits a root in the released receive interval. -/
def trial? (message : Message) (i : Nat) : Option curve.Point := pointAt? (trialX message i)

/-- The mathematical meaning of a successful trial, independent of the root algorithm. -/
def ValidTrial (message : Message) (i : Nat) (p : curve.Point) : Prop :=
  ∃ y, y ^ 2 = rhs (trialX message i) ∧ Receive y ∧ Represents (trialX message i,y) p

theorem trial?_eq_some_iff (message : Message) (i : Nat) (p : curve.Point) :
    trial? message i = some p ↔ ValidTrial message i p := pointAt?_eq_some_iff _ _

/-- Search all 256 released offsets in their prescribed order. -/
def lift? (message : Message) : Option curve.Point := (List.range 256).findSome? (trial? message)

/-- A lifted point belongs to the first admissible trial: every offset in the prefix fails. -/
theorem lift?_eq_some_iff (message : Message) (p : curve.Point) :
    lift? message = some p ↔ ∃ before i after, List.range 256 = before ++ i :: after ∧
      ValidTrial message i p ∧ ∀ j ∈ before, ¬ ∃ q, ValidTrial message j q := by
  simp only [lift?,List.findSome?_eq_some_iff,← trial?_eq_some_iff,← Option.isSome_iff_exists,
    Option.not_isSome_iff_eq_none]

private def affine? : curve.Point → Option Coords
  | .zero => none
  | .some x y _ => some (x,y)

private theorem affine?_eq_some_iff (p : curve.Point) (d : Coords) : affine? p = some d ↔ Represents d p := by
  rcases p with _ | ⟨x,y,h⟩
  · simp [affine?,Represents]
  · constructor
    · rintro ⟨⟩
      exact ⟨h,rfl⟩
    · rintro ⟨_,same⟩
      injection same with a b
      exact congrArg some (Prod.ext a b)

private def liftedSum? (xs : List Message) : Option curve.Point := (xs.mapM lift?).map List.sum

private theorem liftedSum?_cons (x : Message) (xs : List Message) :
    liftedSum? (x::xs) = (lift? x).bind (fun a => (liftedSum? xs).map (a + ·)) := by
  unfold liftedSum?
  rw [List.mapM_cons]
  cases lift? x <;> cases xs.mapM lift? <;> rfl

private theorem liftedSum?_perm {xs ys : List Message} (p : xs.Perm ys) : liftedSum? xs = liftedSum? ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [liftedSum?_cons,ih]
  | swap x y xs =>
    simp only [liftedSum?_cons]
    cases lift? x <;> cases lift? y <;> cases liftedSum? xs <;> simp [add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Complete setup addition starts at the offset and subtracts every lifted contribution.
A failed lift or a final point at infinity has no affine key encoding. -/
def initial? (messages : List Message) : Option Coords :=
  (liftedSum? messages).bind fun total => affine? (offsetPoint - total)

/-- Parallel iteration of the two Rust hash maps can enumerate entries in any order. -/
theorem initial?_perm {xs ys : List Message} (h : xs.Perm ys) : initial? xs = initial? ys := by
  simp only [initial?,liftedSum?_perm h]

theorem initial?_eq_some_iff (messages : List Message) (d : Coords) :
    initial? messages = some d ↔ ∃ points, messages.mapM lift? = some points ∧
      Represents d (offsetPoint - points.sum) := by
  unfold initial? liftedSum?
  cases h : messages.mapM lift? <;> simp [affine?_eq_some_iff]

/-- The loader supplies a page map exactly when untrusted execution is enabled.
An enabled program can have an empty map. Keys use the released 36-bit page-index space. -/
abbrev ProtectionImage := Option (Std.TreeMap (BitVec 36) (BitVec 8))

/-- Hash inputs read by the released program setup, including occupied zero words. -/
def messages (image : Semantics.ProgramImage) (pages : ProtectionImage) : List Message :=
  let words := image.loadedWordMap.map fun (address,word) => memoryMessage address word
  words ++ (pages.toList.flatMap fun t => t.toList.map fun (page,mask) => pageMessage page.toNat mask)

/-- Open the program-dependent global fields of a machine key on the supplied loader data. -/
def opensSetup {D : Type} (image : Semantics.ProgramImage) (pages : ProtectionImage)
    (key : SP1MachineVerifyingKey F D) : Bool :=
  key.untrusted_config.enable_untrusted_programs == (if pages.isSome then 1 else 0) &&
    decide (initial? (messages image pages) = some (coords key.initial_global_cumulative_sum))

theorem opensSetup_iff {D : Type} (image : Semantics.ProgramImage) (pages : ProtectionImage)
    (key : SP1MachineVerifyingKey F D) :
    opensSetup image pages key = true ↔
      key.untrusted_config.enable_untrusted_programs = (if pages.isSome then 1 else 0) ∧
      ∃ points, (messages image pages).mapM lift? = some points ∧
        Represents (coords key.initial_global_cumulative_sum) (offsetPoint - points.sum) := by
  simp only [opensSetup,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,initial?_eq_some_iff]

end SP1Clean.FormalModel.StockProgramSetup
