module

public import SP1Clean.FormalModel.Contracts.WriteEffects
public import SP1Clean.Circuits.Gadgets.U16toU8Safe
public import SP1Clean.Semantics.Specs.U16toU8Bytes
public import SP1Clean.Native.Operations.WordRangeCheck
public import ToClean.Gadgets.UInt16Octets

/-! # Native little-endian decoder for authenticated WRITE words

Four local bit decompositions yield the octets of a sampled word in increasing guest-address
order. The output can be put directly into the WRITE octets receipt with the key and clock
of the authenticated read.
-/

public section

open Clean

namespace SP1Clean.WriteEffects.WordOctets
open Circuit Gadgets

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- The same little-endian lane layout for octet values and circuit expressions. -/
@[expose] def lanes {α : Type} (a b c d : α × α) : Vector α 8 :=
  #v[a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]

/-- The exact eight field-valued octets in guest-address order. -/
@[expose] def decode (w : Word (ZMod p)) : Vector (ZMod p) 8 :=
  lanes (UInt16Octets.decode w[0]) (UInt16Octets.decode w[1]) (UInt16Octets.decode w[2]) (UInt16Octets.decode w[3])

/-- Split each limb once. All eight outputs are expressions in the 64 local bit cells. -/
@[expose] def main (w : Var Word (ZMod p)) : Circuit (ZMod p) (Var (fields 8) (ZMod p)) := do
  let a ← UInt16Octets.circuit WordRangeCheck.two_pow_sixteen_lt w[0]
  let b ← UInt16Octets.circuit WordRangeCheck.two_pow_sixteen_lt w[1]
  let c ← UInt16Octets.circuit WordRangeCheck.two_pow_sixteen_lt w[2]
  let d ← UInt16Octets.circuit WordRangeCheck.two_pow_sixteen_lt w[3]
  return lanes a b c d

/-- A canonical unsigned word is precisely the input needed to generate the local bits.
The circuit itself authenticates both the limb bounds and the eight decoded values. -/
@[expose] def circuit : GeneralFormalCircuit (ZMod p) Word (fields 8) where
  main := main
  computableWitnesses := by computable_witnesses [lanes,UInt16Octets.circuit,UInt16Octets.main,UInt16Octets.half,Utils.Bits.fieldFromBitsExpr]
  Spec w out _ := w.isU64 ∧ out = decode w
  ProverAssumptions w _ _ := w.isU64
  soundness := by
    circuit_proof_start [main,UInt16Octets.circuit]
    cases h_input
    obtain ⟨⟨h₀,e₀⟩,⟨h₁,e₁⟩,⟨h₂,e₂⟩,h₃,e₃⟩ := h_holds
    refine ⟨Word.isU64_of_cases h₀ h₁ h₂ h₃,?_⟩
    simp only [decode,lanes,circuit_norm]
    rw [← e₀,← e₁,← e₂,← e₃]
  completeness := by
    circuit_proof_start [main,UInt16Octets.circuit]
    cases h_input
    exact ⟨h_assumptions 0,h_assumptions 1,h_assumptions 2,h_assumptions 3⟩

/-- Each source word uses precisely 64 local witness columns. -/
@[circuit_norm] theorem localLength (w : Var Word (ZMod p)) : circuit.localLength w = 64 := rfl

/-- The decoder has no interaction occurrences on Byte or any other channel. -/
@[circuit_norm] theorem interactions (w : Var Word (ZMod p)) (n : ℕ) :
    ((main w).operations n).interactions = [] :=
  circuit.base.interactions_eq_nil_of_channels_eq_nil rfl w n

/-- Every range check is local and uses no fixed-table lookups. -/
@[circuit_norm] theorem lookups (w : Var Word (ZMod p)) (n : ℕ) :
    ((main w).operations n).lookups = [] := by
  simp [main,UInt16Octets.circuit,circuit_norm]

/-- Four independently authenticated limbs cost exactly 68 assertions on a real word. -/
theorem constraint_count (w : Var Word (ZMod p)) (n : ℕ) :
    ((main w).operations n).constraints.length = 68 := by
  simp only [main,circuit_norm,GeneralFormalCircuit.toSubcircuit_constraints,List.length_append,
    UInt16Octets.circuit,UInt16Octets.constraint_count]

/-- A positive high byte agrees with the high byte derived from a canonical low-byte column. -/
private theorem high_eq (x : ZMod p) :
    (x - ((x.val % 256 : ℕ) : ZMod p)) * 256⁻¹ = ((x.val / 256 : ℕ) : ZMod p) := by
  have rebuild : ((x.val % 256 : ℕ) : ZMod p) + (256 : ZMod p) * ((x.val / 256 : ℕ) : ZMod p) = x := by
    exact_mod_cast (show ((x.val % 256 + 256 * (x.val / 256) : ℕ) : ZMod p) = x by
      rw [Nat.mod_add_div,ZMod.natCast_zmod_val])
  calc
    _ = (((x.val / 256 : ℕ) : ZMod p) * 256) * 256⁻¹ := by congr 1; linear_combination -rebuild
    _ = _ := by rw [mul_assoc,mul_inv_cancel₀ val_256_ne_zero,mul_one]

/-- Equality with the actual existing WRITE output, including the incoming address and clock. -/
theorem receipt_eq (read : WriteProbe.Read (ZMod p)) :
    (⟨read.key,read.clock,decode read.value⟩ : Octets (ZMod p)) =
      ⟨read.key,read.clock,U16toU8OperationSafe.bytes (256 : ZMod p)⁻¹ read.value
        (U16toU8OperationSafe.populate read.value).low_bytes⟩ := by
  simp only [decode,lanes,UInt16Octets.decode,
    U16toU8OperationSafe.populate,U16toU8OperationSafe.bytes,circuit_norm,high_eq]

/-- Each emitted lane is a bounded byte and the corresponding extraction from the authenticated word. -/
theorem valid (read : WriteProbe.Read (ZMod p)) (bound : read.value.isU64) (lane : Fin 8) :
    (decode read.value)[lane].val < 256 ∧
      BitVec.ofNat 8 (decode read.value)[lane].val = read.value.toBitVec64.extractLsb' (8 * lane.val) 8 := by
  have same := congrArg Octets.bytes (receipt_eq read)
  have split := (U16toU8OperationSafe.spec_populate (bound 0) (bound 1) (bound 2) (bound 3) 1) rfl
  rw [show decode read.value = _ from same]
  obtain ⟨bounded,packed⟩ := split.bytes
  refine ⟨bounded lane,?_⟩
  rw [packed,Word.bytesValue_extract]
  simp only [Fin.getElem_fin,Vector.getElem_map]
  rfl

end SP1Clean.WriteEffects.WordOctets
