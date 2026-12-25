module

public import SP1Clean.Native.Operations.BoundaryPayloadClock
public import ToClean.Air.FixedPrefix

/-! # Fixed starting and ending payload for the retirement cursor

The target payload and the initial payload are the verifier's actual finite
boundary measurements. The last contributing clock can precede the final CPU
clock, so its rank is private. The singleton closes that exact rank and starts
the unique zero-rank path, including when the segment has no contributions.
-/

public section

open Clean hiding Table

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat WitnessGeneration

/-- Private outgoing rank and the generator-owned count of the unique initial state. -/
abbrev Endpoints := ProvablePair (fields 3) field

/-- Reject unrepresentable public measurements before passing their encodings to the ledger. -/
@[expose] def EndpointsFit (limit initial final : ℕ) : Prop :=
  initial < 2^48 ∧ final < 2^48 ∧ initial ≤ limit ∧ final ≤ limit

instance (limit initial final : ℕ) : Decidable (EndpointsFit limit initial final) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- A compile-time constant gate authentically binds the two natural measurements. -/
@[expose] def endpointsMain (limit initial final : ℕ) (r : Var Endpoints (ZMod p)) : Circuit (ZMod p) Unit := do
  assertZero (.const (if EndpointsFit limit initial final then 0 else 1))
  assertZero (r.2-1)
  assertion WordRangeCheck.circuit (Address.asWord r.1)
  cutChannel.pull (r.1,const (Address.ofNat final))
  cutChannel.pushIf r.2 (const (Address.ofNat 0),const (Address.ofNat initial))

instance endpointsElaborated (limit initial final : ℕ) :
    ElaboratedCircuit (ZMod p) Endpoints unit (endpointsMain limit initial final) := by elaborate_circuit

omit [Fact (2^17 < p)] in
private theorem eval_word (env : Environment (ZMod p)) (a : fields 3 (Expression (ZMod p))) :
    eval env (Address.asWord a) = Address.asWord (eval env a) := by simp only [Address.asWord,circuit_norm]

omit [Fact (2^17 < p)] in
private theorem fitted (limit initial final : ℕ) :
    ((if EndpointsFit limit initial final then (0 : ZMod p) else 1) = 0) ↔ EndpointsFit limit initial final := by
  by_cases ok : EndpointsFit limit initial final <;> simp [ok]

/-- Public endpoints, a bounded private final rank, and exactly one outgoing unit. -/
@[expose] def endpointsCircuit (limit initial final : ℕ) : GeneralFormalCircuit (ZMod p) Endpoints unit where
  name := (cutChannel (p := p)).name
  main := endpointsMain limit initial final
  elaborated := endpointsElaborated limit initial final
  computableWitnesses := by computable_witnesses [Address.asWord]
  Spec r _ _ := EndpointsFit limit initial final ∧ r.2 = 1 ∧ Address.Bounded r.1
  ProverAssumptions r _ _ := EndpointsFit limit initial final ∧ r.2 = 1 ∧ Address.Bounded r.1
  channelsWithRequirements := [cutChannel.toRaw]
  soundness := by
    circuit_proof_start [endpointsMain,WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,eval_word,cutChannel]
    subst input
    obtain ⟨values,unit,word⟩ := h_holds
    have one := sub_eq_zero.mp unit
    exact ⟨(fitted _ _ _).mp values,one,Address.bounded_of_isU64_asWord word⟩
  completeness := by
    circuit_proof_start [endpointsMain,WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,eval_word,cutChannel]
    subst input
    obtain ⟨values,one,bounded⟩ := h_assumptions
    exact ⟨(fitted _ _ _).mpr values,sub_eq_zero.mpr one,Address.isU64_asWord bounded⟩

/-- Every table has one compulsory starting occurrence and one private terminal occurrence. -/
@[expose] def endpointsComponent (limit initial final : ℕ) : Component (ZMod p) where
  circuit := endpointsCircuit limit initial final
  generation := .preallocated {
    channel := cutChannel
    trigger := .pull
    height := 1
    rowOf _ := 0
    input _ := pure (privateWithMultiplicity (Private := fields 3)
      (Vector.ofFn fun i => .hintGet (cutChannel (p := p)).name 3 0 i)) }

/-- Raw acceptance gives exactly one terminal row at any declared verifier height. -/
theorem one_endpoint (limit initial final : ℕ) (t : Table (ZMod p))
    (same : t.component = endpointsComponent limit initial final) : ∃ r, t.table = [r] := by
  have fixed := t.fixed_rows_match
  rw [same] at fixed
  exact List.length_eq_one_iff.mp fixed.1

end SP1Clean.BoundaryPayload
