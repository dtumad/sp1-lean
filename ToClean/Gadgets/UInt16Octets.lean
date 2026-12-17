module

public import Clean.Gadgets.Bits
public import ToClean.Gadgets.LookupProjection
public import ToClean.Circuit.EmptyChannelInterface

/-! # Little-endian octets from one 16-bit field element

Clean's bit circuit authenticates its input and returns its bits in increasing significance.
This bundled decoder exposes the two unsigned octets obtained by recombining the two halves.
It needs one bit witness per input bit. This extends the upstream bit gadget with typed
two-octet output and an interface independent of Byte tables.
-/

@[expose] public section

open Clean

namespace Gadgets.UInt16Octets
open Circuit Utils.Bits

variable {p : ℕ} [Fact p.Prime] [Fact (p > 2)]

/-- Each half is an eight-bit little-endian vector cut from the single decomposition. -/
def half {α : Type} (high : Bool) (bits : Vector α 16) : Vector α 8 :=
  .ofFn fun i => bits[if high then 8 + i.val else i.val]'(by split <;> have := i.isLt <;> omega)

private theorem half_map {α β : Type} (high : Bool) (bits : Vector α 16) (f : α → β) :
    (half high bits).map f = half high (bits.map f) := by ext i hi; simp [half]

omit [Fact (p > 2)] in
private theorem low_bits (x : F p) : half false (fieldToBits 16 x) = fieldToBits 8 x := by
  ext i hi
  simp [half,getElem_fieldToBits]

omit [Fact (p > 2)] in
private theorem high_bits (x : F p) :
    half true (fieldToBits 16 x) = fieldToBits 8 ((x.val / 256 : ℕ) : F p) := by
  have small : x.val / 256 < p := (Nat.div_le_self ..).trans_lt x.val_lt
  ext i hi
  simp only [half,Vector.getElem_ofFn,ite_true,getElem_fieldToBits,ZMod.val_natCast_of_lt small,
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,pow_add]
  rfl

/-- The canonical first and second output fields contain the low and high octet. -/
def decode (x : F p) : F p × F p := ((x.val % 256 : ℕ), (x.val / 256 : ℕ))

/-- Decompose the input once, then form both positive binary sums without a further witness. -/
def main (hp : 2^16 < p) (x : Expression (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let bits ← toBits 16 hp x
  return (fieldFromBitsExpr (half false bits),fieldFromBitsExpr (half true bits))

omit [Fact (p > 2)] in
private theorem decoded (x : F p) (small : x.val < 2^16) :
    (fieldFromBits (half false (fieldToBits 16 x)),fieldFromBits (half true (fieldToBits 16 x))) = decode x := by
  rw [low_bits,high_bits,fieldFromBits_fieldToBits_mod,fieldFromBits_fieldToBits]
  · rfl
  · rw [ZMod.val_natCast_of_lt ((Nat.div_le_self ..).trans_lt x.val_lt)]
    omega

/-- Soundness establishes the original limb range as well as both unsigned outputs.
For witness generation the sole input condition is that the supplied limb fits 16 bits. -/
def circuit (hp : 2^16 < p) : GeneralFormalCircuit (F p) field fieldPair where
  main := main hp
  computableWitnesses := by computable_witnesses [fieldFromBitsExpr,half]
  Spec x bytes _ := x.val < 2^16 ∧ bytes = decode x
  ProverAssumptions x _ _ := x.val < 2^16
  soundness := by
    circuit_proof_start [main,ToBits.toBits]
    cases h_input
    obtain ⟨small,bits⟩ := h_holds
    refine ⟨small,?_⟩
    simp only [fieldFromBits_eval,half_map,Vector.map_mapRange,circuit_norm,bits]
    exact decoded _ small
  completeness := by
    circuit_proof_start [main,ToBits.toBits]
    exact h_assumptions

omit [Fact (p > 2)] in
/-- Physical witness columns used by the decoder. -/
@[circuit_norm] theorem localLength (hp : 2^16 < p) (x : Var field (F p)) :
    (circuit hp).localLength x = 16 := rfl

omit [Fact (p > 2)] in
/-- The signed interaction ledger is empty on every channel. -/
@[circuit_norm] theorem interactions (hp : 2^16 < p) (x : Var field (F p)) (n : ℕ) :
    ((main hp x).operations n).interactions = [] :=
  (circuit hp).base.interactions_eq_nil_of_channels_eq_nil rfl x n

omit [Fact (p > 2)] in
/-- The decoder uses no fixed-table lookups. -/
@[circuit_norm] theorem lookups (hp : 2^16 < p) (x : Var field (F p)) (n : ℕ) :
    ((main hp x).operations n).lookups = [] := by
  simp [main,ToBits.toBits,circuit_norm]

omit [Fact (p > 2)] in
/-- Sixteen boolean constraints and a single reconstruction equality check the limb. -/
theorem constraint_count (hp : 2^16 < p) (x : Var field (F p)) (n : ℕ) :
    ((main hp x).operations n).constraints.length = 17 := by
  simp only [main,ToBits.toBits,ToBits.main,circuit_norm,GeneralFormalCircuit.toSubcircuit_toFlat,
    FormalAssertion.toSubcircuit_toFlat,FlatOperation.constraints,
    Circuit.forEach.operations_eq,Gadgets.Equality.main,List.ofFn_succ,List.ofFn_zero,List.length_cons,List.length_nil]

end Gadgets.UInt16Octets
