module

public import SP1Clean.Native.Chips.Keccak.Flags
public import SP1Clean.Native.Chips.Keccak.Theta
public import SP1Clean.Native.Chips.Keccak.RhoPiChi
public import SP1Clean.Native.Chips.Keccak.Iota

/-! # A local round of SP1's Keccak-f permutation

All rows, including inactive padding, satisfy the round equations. The selected round and
normalized input determine the output independently of any neighboring physical rows.
-/

@[expose] public section

open Clean

namespace SP1Clean.Native.Keccak

open Specs.Keccak256
variable {p : ℕ}

lemma lanesOf_injective (hp : 2 ^ 16 < p) {lane lane' : BitVec 64}
    (h : (limbsOfLane lane : Vector (F p) 4) = limbsOfLane lane') : lane = lane' := by
  rw [← laneOf_limbsOfLane hp lane, h, laneOf_limbsOfLane hp]

variable [Fact p.Prime]

lemma aPrimePrimePrimeLane_eq {α : Type} (row : Row α) (y x : Fin 5) :
    row.aPrimePrimePrimeLane y x =
      if y = 0 ∧ x = 0 then row.aPrimePrimePrime00Limbs else row.aPrimePrimeLane y x := by
  ext l hl
  simp only [Row.aPrimePrimePrimeLane, Row.aPrimePrimePrimeLimb, Row.aPrimePrimeLane,
    Vector.getElem_ofFn]
  split <;> simp

/-- The lanes of a row whose cells hold the steps of a round: its output is `Lanes.round` of its
input, and both are 16-bit. -/
theorem round_of_specs (hp : 2 ^ 16 < p) {row : Row (F p)} {r : Fin 24}
    (hr : row.stepFlags = oneHot r) (htheta : Theta.Spec row)
    (hchi : RhoPiChi.Spec row) (hiota : Iota.Spec row) :
    (∀ y x l, (row.aLimb y x l).val < 2 ^ 16) ∧
      (∀ y x l, (row.aPrimePrimePrimeLimb y x l).val < 2 ^ 16) ∧
      lanesOf row.aPrimePrimePrimeLane =
        Lanes.round (lanesOf row.aLane) roundConstants[r] := by
  set state := lanesOf row.aLane with hstate
  obtain ⟨hA, -, -, haPrime⟩ := htheta
  have hchi' := hchi (Lanes.theta state) haPrime
  obtain ⟨lane, -, h00, hout⟩ := hiota r hr
  have hlane : lane = Lanes.chi (Lanes.rhoPi (Lanes.theta state)) 0 0 :=
    lanesOf_injective hp (h00.symm.trans (hchi' 0 0))
  have houtLane (y x : Fin 5) : row.aPrimePrimePrimeLane y x =
      limbsOfLane (Lanes.round state roundConstants[r] x y) := by
    rw [aPrimePrimePrimeLane_eq, Lanes.round, Lanes.iota]
    by_cases h0 : y = 0 ∧ x = 0
    · obtain ⟨rfl, rfl⟩ := h0
      simp only [and_self, ↓reduceIte, hout, hlane]
    · simp only [h0, show ¬(x = 0 ∧ y = 0) by tauto, ↓reduceIte, hchi']
  refine ⟨fun y x l => ?_, fun y x l => ?_, ?_⟩
  · have := val_lt_of_limbsOfLane hp (hA y x) l
    simpa [Row.aLane] using this
  · have := val_lt_of_limbsOfLane hp (houtLane y x) l
    simpa [Row.aPrimePrimePrimeLane] using this
  · funext x y
    simp only [lanesOf, houtLane, laneOf_limbsOfLane hp]


namespace Round

variable [large : Fact (2 ^ 16 < p)]

/-- Compose the round selector and the θ, ρ, π, χ and ι checks. -/
def main (row : Var Row (F p)) : Circuit (F p) Unit := do
  Flags.circuit row.stepFlags
  Theta.circuit row
  RhoPiChi.circuit row
  Iota.circuit row

/-- The contracts of the five round transformations with a unique selected round. -/
def Spec (row : Row (F p)) : Prop :=
  (∃ r : Fin 24, row.stepFlags = oneHot r) ∧ Theta.Spec row ∧ RhoPiChi.Spec row ∧ Iota.Spec row

@[reducible]
instance elaborated : ElaboratedCircuit (F p) Row unit main := by elaborate_circuit

/-- Verified Keccak-f round in the embedded Plonky3 column layout. -/
def circuit : FormalAssertion (F p) Row where
  main
  elaborated
  Spec
  computableWitnesses := FormalCircuitBase.computableWitnesses_unit_of_localLength_zero elaborated (fun _ => by rfl)
  soundness := by
    intro offset env row_var row h_input _ h_holds
    simp only [main, circuit_norm, Flags.circuit, Theta.circuit, RhoPiChi.circuit, Iota.circuit] at h_holds ⊢
    rw [← h_input, eval_row]
    rw [provableStructEval_row] at h_holds
    obtain ⟨flags, theta, chi, iota⟩ := h_holds
    exact ⟨flags, theta, chi ⟨_, theta.2.2.2⟩, iota flags⟩
  completeness := by
    intro offset env row_var _ row h_input _ h_spec
    obtain ⟨flags, theta, chi, iota⟩ := h_spec
    rw [← h_input, CircuitType.eval_var_prover_to_verifier, eval_row] at flags theta chi iota
    simp only [main, circuit_norm, Flags.circuit, Theta.circuit, RhoPiChi.circuit, Iota.circuit,
      provableStructEval_row]
    exact ⟨flags, theta, ⟨⟨_, theta.2.2.2⟩, chi⟩, flags, iota⟩

end Round
end SP1Clean.Native.Keccak
