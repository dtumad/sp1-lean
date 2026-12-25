module

public import SP1Clean.Native.Operations.AddressSum
public import SP1Clean.Native.Operations.AddressOrder

/-! # A terminal bound for cumulative work on a native shard

The existing native adder advances a running total in three unsigned 16-bit limbs.
The terminal assertion checks the fixed limit only once per cumulative resource.
The public ceiling is an arbitrary natural. The native representation is selected for
resources whose physical inventories establish a 48-bit total, including WRITE reads.
-/

public section

open Clean

namespace SP1Clean.CumulativeBudget
open Circuit
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Statically encode the inclusive ceiling at the largest representable total. -/
@[expose] def ceiling (limit : ℕ) : fields 3 (ZMod p) := Address.ofNat (min limit (2^48-1))

/-- A bounded three-limb quantity compares to any natural ceiling through its saturated encoding. -/
theorem within {a : fields 3 (ZMod p)} (bounded : Address.Bounded a) (limit : ℕ) :
    AddressOrder.Spec ⟨a,ceiling limit⟩ ↔ Address.toNat a ≤ limit := by
  change Address.toNat a ≤ Address.toNat (Address.ofNat (p := p) (min limit (2^48-1))) ↔ _
  rw [Address.toNat_ofNat _ (by omega)]
  have := Address.toNat_lt bounded
  omega

/-- A canonical three-limb terminal total fits the public limit. -/
@[expose] def Spec (limit : ℕ) (value : fields 3 (ZMod p)) : Prop :=
  Address.Bounded value ∧ Address.toNat value ≤ limit

/-- Bind the terminal total once, after the signed accumulator ledger closes. -/
@[expose] def main (limit : ℕ) (value : Var (fields 3) (ZMod p)) : Circuit (ZMod p) Unit := do
  assertion WordRangeCheck.circuit (Address.asWord value)
  assertion AddressOrder.circuit ⟨value,const (ceiling limit)⟩

instance elaborated (limit : ℕ) : ElaboratedCircuit (ZMod p) (fields 3) unit (main limit) := by
  elaborate_circuit

omit [Fact (2 ^ 17 < p)] in
private theorem eval_asWord (env : Environment (ZMod p)) (a : fields 3 (Expression (ZMod p))) :
    eval env (Address.asWord a) = Address.asWord (eval env a) := by simp only [Address.asWord,circuit_norm]

/-- The terminal assertion discharges the comparator's range assumptions locally. -/
@[expose] def circuit (limit : ℕ) : FormalAssertion (ZMod p) (fields 3) where
  main := main limit
  elaborated := elaborated limit
  computableWitnesses := by computable_witnesses [Address.asWord]
  Spec := Spec limit
  soundness := by
    circuit_proof_start [main,WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,
      AddressOrder.circuit,eval_asWord]
    simp only [Vector.map_id'] at h_holds
    obtain ⟨word,le⟩ := h_holds
    have bounded := Address.bounded_of_isU64_asWord word
    have cap : Address.Bounded (ceiling (p := p) limit) := Address.bounded_ofNat _
    exact ⟨bounded,(within bounded limit).mp (le ⟨bounded,cap⟩)⟩
  completeness := by
    circuit_proof_start [main,WordRangeCheck.circuit,WordRangeCheck.Assumptions,WordRangeCheck.Spec,
      AddressOrder.circuit,eval_asWord]
    simp only [Vector.map_id']
    obtain ⟨bounded,le⟩ := h_spec
    exact ⟨Address.isU64_asWord bounded,⟨bounded,Address.bounded_ofNat _⟩,(within bounded limit).mpr le⟩

/-- Canonical inputs for the existing unsigned adder's witness generator. -/
@[expose] def row (previous charge : ℕ) : AddressSum.Inputs (ZMod p) :=
  ⟨Address.ofNat previous,Address.ofNat charge,Address.ofNat (previous+charge)⟩

/-- The terminal accepts all and only representable natural totals within the actual limit. -/
theorem terminal_iff (total limit : ℕ) (fits : total < 2^48) :
    Spec limit (Address.ofNat (p := p) total) ↔ total ≤ limit := by
  simp only [Spec,Address.bounded_ofNat,Address.toNat_ofNat _ fits,true_and]

end SP1Clean.CumulativeBudget
