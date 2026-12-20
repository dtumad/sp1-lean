module

public import SP1Clean.Native.Operations.CumulativeBudget
public import SP1Clean.Native.Operations.AddressSum
import Mathlib.Tactic.IntervalCases

/-! # Exact boundary-payload change at an atomic retirement

The host and RAM receipts supply the amounts removed and installed at one semantic
cut. Their signed difference advances the full payload by the same amount. Orienting
both unsigned additions with one sign bit avoids an artificial width limit on their
common sum. Only the completed retirement is compared with the public ceiling.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit

/-- All four amounts name complete cuts or activity of the same retirement. -/
structure Amounts (F : Type) where
  /-- Size of the complete boundary immediately before retirement. -/
  before : fields 3 F
  /-- Size of the complete boundary immediately after retirement. -/
  after : fields 3 F
  /-- Total encoded bytes consumed by this retirement. -/
  consumed : fields 3 F
  /-- Total encoded bytes produced by this retirement. -/
  produced : fields 3 F
deriving ProvableStruct
provable_struct_eval_lemmas Amounts

/-- The chosen orientation makes a decreasing step an unsigned addition too. -/
@[expose] def Amounts.reverse {F} (a : Amounts F) : Amounts F := ⟨a.after,a.before,a.produced,a.consumed⟩

/-- A signed change can be witnessed without writing any out-of-range sum. -/
structure Step (F : Type) where
  /-- The two complete cut sizes and both sides of the authenticated change. -/
  amounts : Amounts F
  /-- One selects an increasing update and zero selects the reverse orientation. -/
  grows : F
  /-- Unsigned magnitude of the change in complete boundary size. -/
  magnitude : fields 3 F
deriving ProvableStruct
provable_struct_eval_lemmas Step

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- The signed difference in complete payload agrees exactly with the authenticated delta. -/
structure Spec (limit : ℕ) (s : Step (ZMod p)) : Prop where
  binary : IsBool s.grows
  before : Address.Bounded s.amounts.before
  after : Address.Bounded s.amounts.after
  consumed : Address.Bounded s.amounts.consumed
  produced : Address.Bounded s.amounts.produced
  magnitude : Address.Bounded s.magnitude
  step : (Address.toNat s.amounts.after : ℤ) - Address.toNat s.amounts.before =
    if s.grows = 1 then (Address.toNat s.magnitude : ℤ) else -(Address.toNat s.magnitude : ℤ)
  delta : (Address.toNat s.amounts.produced : ℤ) - Address.toNat s.amounts.consumed =
    if s.grows = 1 then (Address.toNat s.magnitude : ℤ) else -(Address.toNat s.magnitude : ℤ)
  within : Address.toNat s.amounts.after ≤ limit

omit [Fact (2^17 < p)] in
/-- The proved step implies conservation of the full natural payload on either orientation. -/
theorem Spec.conservation {limit : ℕ} {s : Step (ZMod p)} (valid : Spec limit s) :
    Address.toNat s.amounts.after + Address.toNat s.amounts.consumed =
      Address.toNat s.amounts.before + Address.toNat s.amounts.produced := by
  have same := valid.step.trans valid.delta.symm
  omega

/-- Select a three-limb amount according to the orientation of a payload change. -/
@[expose] def pick {K : Type} [Add K] [Sub K] [Mul K] (gate : K) (a b : fields 3 K) : fields 3 K :=
  #v[gate*(a[0]-b[0])+b[0],gate*(a[1]-b[1])+b[1],gate*(a[2]-b[2])+b[2]]

omit [Fact (2^17 < p)] in
private theorem pick_if (g : ZMod p) (a b : fields 3 (ZMod p)) (bit : IsBool g) :
    pick g a b = if g = 1 then a else b := by
  rcases bit with rfl | rfl <;> ext i h <;> interval_cases i <;> simp [pick,circuit_norm]

omit [Fact (2^17 < p)] in
private theorem eval_pick (env : Environment (ZMod p)) (g : Expression (ZMod p)) (a b : Var (fields 3) (ZMod p)) :
    eval env (pick g a b) = pick (env g) (eval env a) (eval env b) := by simp only [pick,circuit_norm]

/-- Check the signed byte change and the public size ceiling after retirement. -/
@[expose] def main (limit : ℕ) (s : Var Step (ZMod p)) : Circuit (ZMod p) Unit := do
  assertBool s.grows
  let a := s.amounts
  assertion AddressSum.circuit ⟨pick s.grows a.before a.after,s.magnitude,pick s.grows a.after a.before⟩
  assertion AddressSum.circuit ⟨pick s.grows a.consumed a.produced,s.magnitude,pick s.grows a.produced a.consumed⟩
  assertion (CumulativeBudget.circuit limit) a.after

instance elaborated (limit : ℕ) : ElaboratedCircuit (ZMod p) Step unit (main limit) := by
  unfold main
  elaborate_circuit

omit [Fact (2^17 < p)] in
private theorem natural_iff (limit : ℕ) (s : Step (ZMod p)) (binary : IsBool s.grows) :
    let a := if s.grows = 1 then s.amounts else s.amounts.reverse
    AddressSum.Spec ⟨a.before,s.magnitude,a.after⟩ ∧ AddressSum.Spec ⟨a.consumed,s.magnitude,a.produced⟩ ∧
      CumulativeBudget.Spec limit s.amounts.after ↔ Spec limit s := by
  intro a
  rcases binary with neg | pos
  · simp only [a,neg,zero_ne_one,ite_false,Amounts.reverse,AddressSum.Spec,CumulativeBudget.Spec]
    constructor
    · rintro ⟨⟨ha,hm,hb,step⟩,⟨hp,_,hc,delta⟩,_,bound⟩
      exact ⟨Or.inl neg,hb,ha,hc,hp,hm,by rw [neg]; simp; omega,by rw [neg]; simp; omega,bound⟩
    · intro ok
      have step := ok.step
      have delta := ok.delta
      simp only [neg,zero_ne_one,ite_false] at step delta
      exact ⟨⟨ok.after,ok.magnitude,ok.before,by omega⟩,⟨ok.produced,ok.magnitude,ok.consumed,by omega⟩,ok.after,ok.within⟩
  · simp only [a,pos,ite_true,AddressSum.Spec,CumulativeBudget.Spec]
    constructor
    · rintro ⟨⟨hb,hm,ha,step⟩,⟨hc,_,hp,delta⟩,_,bound⟩
      exact ⟨Or.inr pos,hb,ha,hc,hp,hm,by rw [pos]; simp; omega,by rw [pos]; simp; omega,bound⟩
    · intro ok
      have step := ok.step
      have delta := ok.delta
      simp only [pos,ite_true] at step delta
      exact ⟨⟨ok.before,ok.magnitude,ok.after,by omega⟩,⟨ok.consumed,ok.magnitude,ok.produced,by omega⟩,ok.after,ok.within⟩

omit [Fact (2^17 < p)] in
private theorem physical_iff (limit : ℕ) (s : Step (ZMod p)) :
    (IsBool s.grows ∧
      AddressSum.Spec ⟨pick s.grows s.amounts.before s.amounts.after,s.magnitude,pick s.grows s.amounts.after s.amounts.before⟩ ∧
      AddressSum.Spec ⟨pick s.grows s.amounts.consumed s.amounts.produced,s.magnitude,pick s.grows s.amounts.produced s.amounts.consumed⟩ ∧
      CumulativeBudget.Spec limit s.amounts.after) ↔ Spec limit s := by
  have orient (bit : IsBool s.grows) := pick_if s.grows (p := p) (bit := bit)
  have one (a b : fields 3 (ZMod p)) : pick 1 a b = a := (pick_if 1 a b (Or.inr rfl)).trans (ite_eq_left rfl)

  constructor
  · rintro ⟨bit,selected⟩
    apply (natural_iff limit s bit).mp
    by_cases pos : s.grows = 1
    · simpa only [pos,one,ite_true] using selected
    · simpa only [orient bit,pos,ite_false,Amounts.reverse] using selected
  · intro good
    refine ⟨good.binary,?_⟩
    have selected := (natural_iff limit s good.binary).mpr good
    by_cases pos : s.grows = 1
    · simpa only [pos,one,ite_true] using selected
    · simpa only [orient good.binary,pos,ite_false,Amounts.reverse] using selected

/-- A closed local assertion with constructive witnesses for exact signed change and its ceiling. -/
@[expose] def circuit (limit : ℕ) : FormalAssertion (ZMod p) Step where
  main := main limit
  elaborated := elaborated limit
  computableWitnesses := by computable_witnesses [pick]
  Spec := Spec limit
  soundness := by
    circuit_proof_start [main,AddressSum.circuit,CumulativeBudget.circuit,eval_pick]
    exact (physical_iff limit _).mp h_holds
  completeness := by
    circuit_proof_start [main,AddressSum.circuit,CumulativeBudget.circuit,eval_pick]
    exact (physical_iff limit _).mpr h_spec

/-- Canonical sign and magnitude from the actual amounts before and after an event. -/
@[expose] def encode (p before after consumed produced : ℕ) : Step (ZMod p) :=
  ⟨⟨Address.ofNat before,Address.ofNat after,Address.ofNat consumed,Address.ofNat produced⟩,
    if before ≤ after then 1 else 0,Address.ofNat (after-before + (before-after))⟩

/-- All representable natural transfers admit this row, even if both sides of the
conservation equality exceed the largest representable individual amount. -/
theorem encode_valid (limit before after consumed produced : ℕ)
    (b : before < 2^48) (a : after < 2^48) (c : consumed < 2^48) (d : produced < 2^48)
    (balance : after+consumed=before+produced) (bound : after ≤ limit) :
    Spec limit (encode p before after consumed produced) := by
  have mag : after-before + (before-after) < 2^48 := by omega
  unfold encode
  by_cases growth : before ≤ after
  · simp only [growth,ite_true]
    refine ⟨Or.inr rfl,Address.bounded_ofNat _,Address.bounded_ofNat _,Address.bounded_ofNat _,Address.bounded_ofNat _,Address.bounded_ofNat _,?_,?_,?_⟩ <;>
      simp only [Address.toNat_ofNat _ b,Address.toNat_ofNat _ a,Address.toNat_ofNat _ c,Address.toNat_ofNat _ d,Address.toNat_ofNat _ mag,ite_true] <;> omega
  · simp only [growth,ite_false]
    refine ⟨Or.inl rfl,Address.bounded_ofNat _,Address.bounded_ofNat _,Address.bounded_ofNat _,Address.bounded_ofNat _,Address.bounded_ofNat _,?_,?_,?_⟩ <;>
      simp only [Address.toNat_ofNat _ b,Address.toNat_ofNat _ a,Address.toNat_ofNat _ c,Address.toNat_ofNat _ d,Address.toNat_ofNat _ mag,zero_ne_one,ite_false] <;> omega

end SP1Clean.BoundaryPayload
