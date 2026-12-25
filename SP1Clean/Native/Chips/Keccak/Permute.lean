module

public import SP1Clean.Native.Chips.Keccak.Populate
public import Clean.Air.FlatComponent

/-! # Released KeccakPermute row and its two local interactions

An active row receives its input state at the selected index and sends its output at the
successor. Clock and state address identify the call. Padding retains both zero-weight sites.
-/

@[expose] public section

open Clean

namespace SP1Clean.Native.Keccak.Permute

open Circuit Specs.Keccak256

/-- Keccak round witness and the identifying columns appended by SP1. -/
structure Inputs (F : Type) where
  /-- Embedded Plonky3 round columns. -/
  keccak : Row F
  /-- High 24 bits of the controller clock. -/
  clkHigh : F
  /-- Low 24 bits of the controller clock. -/
  clkLow : F
  /-- Three address limbs identifying the controller's guest buffer. -/
  stateAddr : fields 3 F
  /-- Round boundary on the local Keccak channel. -/
  index : F
  /-- Multiplicity of the round's incoming and outgoing interactions. -/
  isReal : F
deriving ProvableStruct

/-- A round boundary identified by the call's clock, buffer and round number. -/
structure Message (F : Type) where
  /-- High 24 bits of the controller clock. -/
  clkHigh : F
  /-- Low 24 bits of the controller clock. -/
  clkLow : F
  /-- Three address limbs identifying the controller's guest buffer. -/
  stateAddr : fields 3 F
  /-- Round boundary on the local Keccak channel. -/
  index : F
  /-- Four little-endian limbs per lane in guest order. -/
  state : fields 100 F
deriving ProvableStruct

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 16 < p)]

/-- Local channel joining permutation rows to their controller. -/
def channel : Channel (F p) Message where
  name := "SP1Keccak"
  Guarantees _ _ := True

/-- Replace χ's lane zero with ι's result in the released y-major limb order. -/
def output {α : Type} (row : Row α) : Vector α 100 :=
  Vector.ofFn fun i => if h : i.val < 4 then row.aPrimePrimePrime00Limbs[i.val] else row.aPrimePrime[i]

theorem output_at {α : Type} (row : Row α) (x y : Fin 5) (l : Fin 4) :
    (output row)[limbIndex y x l] = row.aPrimePrimePrimeLimb y x l := by
  simp only [output, Row.aPrimePrimePrimeLimb, Row.aPrimePrimeLimb, Fin.getElem_fin, Vector.getElem_ofFn]
  by_cases zero : y = 0 ∧ x = 0
  · obtain ⟨rfl, rfl⟩ := zero
    simp [limbIndex]
  · have ge : ¬ (limbIndex y x l).val < 4 := by
      change ¬ (5 * y.val + x.val) * 4 + l.val < 4
      intro h
      exact zero ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    simp [zero, ge]

/-- Input limbs at the round's current index. -/
def incoming {α : Type} (input : Inputs α) : Message α :=
  ⟨input.clkHigh, input.clkLow, input.stateAddr, input.index, input.keccak.a⟩

/-- Output limbs at the successor index. -/
def outgoing {α : Type} [Add α] [One α] (input : Inputs α) : Message α :=
  ⟨input.clkHigh, input.clkLow, input.stateAddr, input.index + 1, output input.keccak⟩

/-- Check the round, its active index and its two weighted channel interactions. -/
def main (input : Var Inputs (F p)) : Circuit (F p) Unit := do
  assertBool input.isReal
  Round.circuit input.keccak
  let weighted := Vector.ofFn fun r : Fin 24 => input.keccak.stepFlags[r] * .const (r.val : F p)
  assertZero (input.isReal * (Expression.sum weighted - input.index))
  channel.pullIf input.isReal (incoming input)
  channel.pushIf input.isReal (outgoing input)

/-- One honest physical row. Inactive rows still evaluate the permutation equations. -/
def row (preimage state : Lanes) (r : Fin 24) (high low : F p) (address : Vector (F p) 3)
    (real : Bool) : Inputs (F p) :=
  ⟨populate preimage state r, high, low, address, if real then r.val else 0, if real then 1 else 0⟩

/-- Round contract and index agreement on live rows. -/
def Spec (input : Inputs (F p)) : Prop :=
  IsBool input.isReal ∧ Round.Spec input.keccak ∧
    (input.isReal = 1 → ∀ r : Fin 24, input.keccak.stepFlags = oneHot r → input.index = r.val)

/-- Every active physical row identifies its semantic round and has normalized input and output. -/
theorem active_round {input : Inputs (F p)} (h : Spec input) (active : input.isReal = 1) :
    ∃ r : Fin 24, input.index = r.val ∧
      (∀ y x l, (input.keccak.aLimb y x l).val < 2 ^ 16) ∧
      (∀ y x l, (input.keccak.aPrimePrimePrimeLimb y x l).val < 2 ^ 16) ∧
      lanesOf input.keccak.aPrimePrimePrimeLane =
        Lanes.round (lanesOf input.keccak.aLane) roundConstants[r] := by
  obtain ⟨_, ⟨⟨r, flags⟩, theta, chi, iota⟩, index⟩ := h
  exact ⟨r, index active r flags, round_of_specs Fact.out flags theta chi iota⟩

omit [Fact (2 ^ 16 < p)] in
private theorem weighted_oneHot (r : Fin 24) :
    ∑ i : Fin 24, (oneHot r : Vector (F p) 24)[i.val] * (i.val : F p) = r.val := by
  simp [oneHot]

omit [Fact (2 ^ 16 < p)] in
private theorem weighted_index {flags : Vector (F p) 24} {r : Fin 24} (h : flags = oneHot r) :
    ∑ i : Fin 24, flags[i.val] * (i.val : F p) = r.val := h ▸ weighted_oneHot r

/-- Construct both active and inactive inputs of the physical permutation chip. -/
theorem row_spec (preimage state : Lanes) (r : Fin 24) (high low : F p)
    (address : Vector (F p) 3) (real : Bool) : Spec (row preimage state r high low address real) := by
  have spec := populate_spec (p := p) Fact.out preimage state r
  cases real
  · exact ⟨Or.inl rfl, spec, by simp [row]⟩
  · refine ⟨Or.inr rfl, spec, ?_⟩
    intro _ j hj
    exact (weighted_oneHot r).symm.trans (weighted_index hj)

@[reducible]
instance elaborated : ElaboratedCircuit (F p) Inputs unit main := by elaborate_circuit

/-- Verified SP1 permutation row with its complete interaction footprint. -/
def circuit : GeneralFormalCircuit (F p) Inputs unit where
  name := "KeccakPermute"
  main
  elaborated
  Assumptions _ _ := True
  ProverAssumptions input _ _ := Spec input
  Spec input _ _ := Spec input
  channelsWithRequirements := [channel.toRaw]
  computableWitnesses := FormalCircuitBase.computableWitnesses_unit_of_localLength_zero elaborated (fun _ => by rfl)
  soundness := by
    circuit_proof_start [Spec, Round.circuit, channel]
    obtain ⟨binary, round, index⟩ := h_holds
    refine ⟨⟨binary, round, ?_⟩, ?_⟩
    swap
    · exact binary
    intro real r flags
    rw [real, one_mul, sub_eq_zero, weighted_index flags] at index
    exact index.symm
  completeness := by
    circuit_proof_start [Spec, Round.circuit, channel]
    obtain ⟨binary, round, index⟩ := h_assumptions
    refine ⟨binary, round, ?_⟩
    rcases binary with off | on
    · simp [off]
    · obtain ⟨r, flags⟩ := round.1
      have same := index on r flags
      rw [same, weighted_index flags, sub_self, mul_zero]

end SP1Clean.Native.Keccak.Permute
