module

public import SP1Clean.FormalModel.Contracts.StockGlobalSum
public import SP1Clean.FormalModel.Contracts.StockMemoryLedger
public import SP1Clean.Math.SepticRoot
public import SP1Clean.Math.StockPoseidon2

/-! # Count and digest of a released Global table

MemoryLocal receives the first word at an address and sends the last word in the
same shard. Global initialization sends a word at time zero and finalization
receives its last value. The released chip counts every occurrence and starts
its signed curve sum at the digest offset.
-/

public section

namespace SP1Clean.FormalModel.StockGlobalInteraction

open Septic StockGlobalSum StockMemoryLedger

/-- The released base field. -/
abbrev F := KoalaBear.Field
/-- Eight KoalaBear elements absorbed by a global interaction. -/
abbrev Message := Vector F 8

/-- Memory interaction with the released clock, 16/16/16 address and interleaved value limbs. -/
@[expose] def memoryMessage (address : Nat) (word : BitVec 64) (clock : Nat := 0) : Message :=
  let k := Lane.init.encode address
  let v := word.toNat
  #v[2^24 + (clock / 2^24 : Nat),(clock % 2^24 : Nat),k[0],k[1],k[2],
    ((v % 65536 + 65536 * (v / 2^32 % 256) : Nat) : F),
    ((v / 65536 % 65536 + 65536 * (v / 2^40 % 256) : Nat) : F),
    ((v / 2^48 : Nat) : F)]

/-- Page-protection interaction with released 4/16/16 page-index limbs. -/
@[expose] def pageMessage (page : Nat) (mask : BitVec 8) (clock : Nat := 0) : Message :=
  let k := Lane.pageInit.encode page
  #v[19 * 2^24 + (clock / 2^24 : Nat),(clock % 2^24 : Nat),k[0],k[1],k[2],(mask.toNat : F),0,0]

/-- The first seven output coordinates of the padded, domain-separated hash trial. -/
@[expose] def trialX (message : Message) (i : Nat) : K :=
  let m := message.set 7 (message[7] + (2^16 : F) * (i : F))
  let hash := StockPoseidon2.permute (m ++ Vector.replicate 8 (0 : F))
  CompPoly.Extension.Ext.ofFn fun j => hash[j.val]'(by have := j.isLt; change j.val < 7 at this; omega)

/-- Right side of the released short Weierstrass equation. -/
@[expose] def rhs (x : K) : K := x ^ 3 + 45 * x + curve.a₆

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

/-- Select the signed point on the fixed curve when the receive predicate has a solution. -/
def pointAt? (x : K) : Option curve.Point :=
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
@[expose] def trial? (message : Message) (i : Nat) : Option curve.Point := pointAt? (trialX message i)

/-- The mathematical meaning of a successful trial, independent of the root algorithm. -/
@[expose] def ValidTrial (message : Message) (i : Nat) (p : curve.Point) : Prop :=
  ∃ y, y ^ 2 = rhs (trialX message i) ∧ Receive y ∧ Represents (trialX message i,y) p

theorem trial?_eq_some_iff (message : Message) (i : Nat) (p : curve.Point) :
    trial? message i = some p ↔ ValidTrial message i p := pointAt?_eq_some_iff _ _

/-- Search all 256 released offsets in their prescribed order. -/
@[expose] def lift? (message : Message) : Option curve.Point := (List.range 256).findSome? (trial? message)

/-- A lifted point belongs to the first admissible trial: every offset in the prefix fails. -/
theorem lift?_eq_some_iff (message : Message) (p : curve.Point) :
    lift? message = some p ↔ ∃ before i after, List.range 256 = before ++ i :: after ∧
      ValidTrial message i p ∧ ∀ j ∈ before, ¬ ∃ q, ValidTrial message j q := by
  simp only [lift?,List.findSome?_eq_some_iff,← trial?_eq_some_iff,← Option.isSome_iff_exists,
    Option.not_isSome_iff_eq_none]

/-- Encode an affine curve point in the two public septic coordinates. -/
@[expose] def affine? : curve.Point → Option Coords
  | .zero => none
  | .some x y _ => some (x,y)

theorem affine?_eq_some_iff (p : curve.Point) (d : Coords) : affine? p = some d ↔ Represents d p := by
  rcases p with _ | ⟨x,y,h⟩
  · simp [affine?,Represents]
  · constructor
    · rintro ⟨⟩
      exact ⟨h,rfl⟩
    · rintro ⟨_,same⟩
      injection same with a b
      exact congrArg some (Prod.ext a b)

/-- Sum the receive points of all messages, retaining repeated occurrences. -/
@[expose] def liftedSum? (xs : List Message) : Option curve.Point := (xs.mapM lift?).map List.sum

private theorem liftedSum?_cons (x : Message) (xs : List Message) :
    liftedSum? (x::xs) = (lift? x).bind (fun a => (liftedSum? xs).map (a + ·)) := by
  unfold liftedSum?
  rw [List.mapM_cons]
  cases lift? x <;> cases xs.mapM lift? <;> rfl

theorem liftedSum?_perm {xs ys : List Message} (p : xs.Perm ys) : liftedSum? xs = liftedSum? ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [liftedSum?_cons,ih]
  | swap x y xs =>
    simp only [liftedSum?_cons]
    cases lift? x <;> cases lift? y <;> cases liftedSum? xs <;> simp [add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The eight domain-separated Poseidon2 inputs of one memory or page event. -/
@[expose] def message (lane : Lane) (e : Event) : Message :=
  match lane with
  | .init => memoryMessage e.key (BitVec.ofNat 64 e.value)
  | .finalize => memoryMessage e.key (BitVec.ofNat 64 e.value) e.clock
  | .pageInit => pageMessage e.key (BitVec.ofNat 8 e.value)
  | .pageFinalize => pageMessage e.key (BitVec.ofNat 8 e.value) e.clock

/-- Receive and send streams of a single released shard. Order within either stream
does not affect the result. Equal messages on opposite sides still count twice. -/
structure Interactions where
  /-- Inputs lifted with the positive receive sign. -/
  received : List Message
  /-- Inputs whose lifted points are negated on the send side. -/
  sent : List Message

/-- One MemoryLocal pair per accessed address, followed by the four global tables. -/
@[expose] def ofMemory (localRows : List (Event × Event)) (rows : Rows) : Interactions :=
  ⟨localRows.map (fun e => message .finalize e.1) ++ (rows .finalize).map (message .finalize) ++
      (rows .pageFinalize).map (message .pageFinalize),
   localRows.map (fun e => message .finalize e.2) ++ (rows .init).map (message .init) ++
      (rows .pageInit).map (message .pageInit)⟩

/-- The Global chip counts active messages before curve accumulation or padding. -/
@[expose] def Interactions.count (i : Interactions) : Nat := i.received.length + i.sent.length

theorem ofMemory_count (localRows : List (Event × Event)) (rows : Rows) :
    (ofMemory localRows rows).count = 2 * localRows.length + (rows .init).length +
      (rows .finalize).length + (rows .pageInit).length + (rows .pageFinalize).length := by
  simp only [Interactions.count,ofMemory,List.length_append,List.length_map]
  omega

/-- Lift every original occurrence using ArkLib's permutation and the released sign rule. -/
@[expose] def Interactions.digest? (i : Interactions) : Option Coords := do
  let incoming ← liftedSum? i.received
  let outgoing ← liftedSum? i.sent
  affine? (offsetPoint + incoming - outgoing)

/-- The parallel enumeration order of either source stream is immaterial. -/
theorem Interactions.digest?_perm {i j : Interactions} (hr : i.received.Perm j.received)
    (hs : i.sent.Perm j.sent) : i.digest? = j.digest? := by
  simp only [digest?,liftedSum?_perm hr,liftedSum?_perm hs]

/-- Use the canonical representative of the public count, so field wraparound cannot
identify a longer stream with a shorter one. -/
@[expose] def Interactions.opens (i : Interactions) (v : SP1PublicValues F) : Bool :=
  i.count == v.global_count.val && decide (i.digest? = some (coords v.global_cumulative_sum))

/-- The public digest represents the signed mathematical group sum of these exact
message lifts, and the public count is their natural-number cardinality. -/
@[expose] def Interactions.Realizes (i : Interactions) (v : SP1PublicValues F) : Prop :=
  i.count = v.global_count.val ∧ ∃ incoming outgoing,
    i.received.mapM lift? = some incoming ∧ i.sent.mapM lift? = some outgoing ∧
    Represents (coords v.global_cumulative_sum) (offsetPoint + incoming.sum - outgoing.sum)

theorem Interactions.opens_iff (i : Interactions) (v : SP1PublicValues F) :
    i.opens v = true ↔ i.Realizes v := by
  simp only [opens,Realizes,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  unfold digest? liftedSum?
  cases i.received.mapM lift? <;> cases i.sent.mapM lift? <;> simp [affine?_eq_some_iff]

/-- Populate both public fields from the shard. An unrepresentable length or curve
point prevents publication. The other public fields come from the same input record. -/
@[expose] def Interactions.publish? (i : Interactions) (v : SP1PublicValues F) : Option (SP1PublicValues F) := do
  guard (i.count < SP1Prime)
  let (x,y) ← i.digest?
  return {v with global_count := (i.count : F), global_cumulative_sum := ⟨x.coeffs,y.coeffs⟩}

theorem Interactions.publish?_sound (i : Interactions) {v w : SP1PublicValues F}
    (built : i.publish? v = some w) : i.Realizes w := by
  apply (i.opens_iff w).mp
  unfold publish? at built
  by_cases size : i.count < SP1Prime
  · cases h : i.digest? with
    | none => simp [size,h] at built
    | some xy =>
      rcases xy with ⟨x,y⟩
      simp [size,h] at built
      subst w
      simp [opens,h,coords,ZMod.val_natCast_of_lt size]
  · simp [size] at built

/-- The Global contribution writer preserves every field outside its count and digest. -/
theorem Interactions.publish?_fields (i : Interactions) {v w : SP1PublicValues F}
    (built : i.publish? v = some w) :
    w = { v with global_count := w.global_count, global_cumulative_sum := w.global_cumulative_sum } := by
  by_cases size : i.count < SP1Prime
  · cases h : i.digest? <;> simp [publish?,size,h] at built
    subst w
    rfl
  · simp [publish?,size] at built

/-- Recomputing the fields of any correctly opened record reproduces that record exactly. -/
theorem Interactions.publish?_self_iff (i : Interactions) (v : SP1PublicValues F) :
    i.publish? v = some v ↔ i.Realizes v := by
  refine ⟨i.publish?_sound, fun good => ?_⟩
  have accepted := (i.opens_iff v).mpr good
  obtain ⟨count,digest⟩ : i.count = v.global_count.val ∧ i.digest? = some (coords v.global_cumulative_sum) := by
    simpa only [opens,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using accepted
  have size : i.count < SP1Prime := count ▸ v.global_count.val_lt
  unfold publish?
  rw [show guard (i.count < SP1Prime) = (some ⟨⟩ : Option Unit) by simp [size]]
  simp [digest,count,coords]

end SP1Clean.FormalModel.StockGlobalInteraction
