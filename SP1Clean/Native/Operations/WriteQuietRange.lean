import SP1Clean.FormalModel.Contracts.WriteQuietRange
import SP1Clean.Native.Operations.AddressOrder
import SP1Clean.Native.Operations.MemoryRank
import SP1Clean.Native.Operations.UnsignedWordComparison
import SP1Clean.Native.Operations.WordRangeCheck

/-! # Checking the endpoints of an untouched WRITE range

Key comparisons with the fixed snapshot and the ordered gap use four limbs, including
the exclusive endpoint beyond the last physical address. Only the requested byte keys
use the three-limb address layout.
-/

namespace SP1Clean.WriteProbe.QuietRange

open Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- Check both ends against the source row and the open interval of original ranks. -/
def main (r : Var Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  let first := Address.asWord r.firstKey
  let last := Address.asWord r.lastKey
  assertion WordRangeCheck.circuit first
  assertion WordRangeCheck.circuit last
  assertion WordRangeCheck.circuit r.previous
  assertion WordRangeCheck.circuit r.current
  assertion AddressOrder.circuit ⟨const (Address.ofNat (2^16)), r.firstKey⟩
  assertion AddressOrder.circuit ⟨r.firstKey,r.lastKey⟩
  assertion (LtOperationUnsigned.orderCircuit false) (r.source.lower, first)
  assertion (LtOperationUnsigned.orderCircuit true) (last, r.source.upper)
  assertion (LtOperationUnsigned.orderCircuit false) (r.previous, first)
  let rank ← MemoryRank.circuit r.lastKey
  assertion (LtOperationUnsigned.orderCircuit true) (rank,r.current)

instance elaborated : ElaboratedCircuit (ZMod p) Inputs unit main := by elaborate_circuit

omit [Fact (2^17 < p)] in
private theorem eval_word (env : Environment (ZMod p)) (key : Var (fields 3) (ZMod p)) :
    eval env (Address.asWord key) = Address.asWord (eval env key) := by
  simp only [Address.asWord, circuit_norm]

/-- The fixed membership supplies canonical source endpoints. Both original ranks are
range-checked by this circuit, alongside the two bounds advertised to probes. -/
def circuit : FormalAssertion (ZMod p) Inputs where
  main
  elaborated
  Assumptions r := Word.isU64 r.source.lower ∧ Word.isU64 r.source.upper
  Spec r := Spec r ∧ Word.isU64 r.previous ∧ Word.isU64 r.current
  computableWitnesses := by computable_witnesses [Address.asWord]
  soundness := by
    circuit_proof_start [WordRangeCheck.circuit,WordRangeCheck.Spec,WordRangeCheck.Assumptions,
      AddressOrder.circuit, LtOperationUnsigned.orderCircuit, MemoryRank.circuit, eval_word, Vector.map_id']
    obtain ⟨first,last,previous,current,guest,ordered,lo,hi,beginGap,rank,endGap⟩ := h_holds
    have f := Address.bounded_of_isU64_asWord first
    have l := Address.bounded_of_isU64_asWord last
    have computed := rank l
    have floor := guest ⟨Address.bounded_ofNat _,f⟩
    change Address.toNat (Address.ofNat (p := p) (2^16)) ≤ _ at floor
    rw [Address.toNat_ofNat _ (by decide)] at floor
    have low := lo ⟨h_assumptions.1,first⟩
    have high := hi ⟨last,h_assumptions.2⟩
    have left := beginGap ⟨previous,first⟩
    have right := endGap ⟨computed.1,current⟩
    simp only [Address.toNat_asWord] at low high left
    rw [computed.2] at right
    exact ⟨⟨f,l,floor,ordered ⟨f,l⟩, low,high,left,right⟩,previous,current⟩
  completeness := by
    circuit_proof_start [WordRangeCheck.circuit,WordRangeCheck.Spec,WordRangeCheck.Assumptions,
      AddressOrder.circuit, LtOperationUnsigned.orderCircuit, MemoryRank.circuit, eval_word, Vector.map_id']
    obtain ⟨range,previous,current⟩ := h_spec
    have first := Address.isU64_asWord range.firstBound
    have last := Address.isU64_asWord range.lastBound
    have rank := h_env range.lastBound
    refine ⟨first,last,previous,current,⟨⟨Address.bounded_ofNat _,range.firstBound⟩,?_⟩,
      ⟨⟨range.firstBound,range.lastBound⟩,range.ordered⟩,⟨⟨h_assumptions.1,first⟩,?_⟩,
      ⟨⟨last,h_assumptions.2⟩,?_⟩,⟨⟨previous,first⟩,?_⟩,range.lastBound,⟨rank.1,current⟩,?_⟩
    · change Address.toNat (Address.ofNat (p := p) (2^16)) ≤ _
      rw [Address.toNat_ofNat _ (by decide)]
      exact range.guest
    · simpa only [Address.toNat_asWord] using range.sourceLower
    · simpa only [Address.toNat_asWord] using range.sourceUpper
    · simpa only [Address.toNat_asWord] using range.gapLower
    · rw [rank.2]
      exact range.gapUpper

end SP1Clean.WriteProbe.QuietRange
