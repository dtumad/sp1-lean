module

public import Clean.Circuit
public import Clean.Gadgets.Equality
public import Clean.Gadgets.Boolean
public import Clean.Utils.Bits
public import Clean.Utils.Tactics

/-! # Assert little-endian limb packing

Additive gadgets from Verified-zkEVM/clean#489 at `97e290d5` for the pinned Clean version.
-/

@[expose] public section

open Clean

/-- Arithmetic XOR on two Boolean-valued cells. -/
def bitXor {α : Type*} [Add α] [Sub α] [Mul α] [OfNat α 2] (x y : α) : α := x + y - x * (2 * y)

/-- The product of the complement of the first bit and the second bit. -/
def bitAndNot {α : Type*} [Sub α] [Mul α] [OfNat α 1] (x y : α) : α := (1 - x) * y

section BitOperations

variable {p : ℕ} [Fact p.Prime]

@[circuit_norm]
lemma Clean.Expression.eval_bitXor (env : Environment (F p)) (x y : Expression (F p)) :
    Expression.eval env (bitXor x y) = bitXor (Expression.eval env x) (Expression.eval env y) := by
  simp only [bitXor, eval_sub]
  rfl

@[circuit_norm]
lemma Clean.Expression.eval_bitAndNot (env : Environment (F p)) (x y : Expression (F p)) :
    Expression.eval env (bitAndNot x y) =
      bitAndNot (Expression.eval env x) (Expression.eval env y) := by
  simp only [bitAndNot]
  show Expression.eval env (1 - x) * _ = _
  rw [eval_sub]
  rfl

end BitOperations

namespace Gadgets.PackBits
open Utils.Bits
variable {p : ℕ} [Fact p.Prime]

/-- Bits and the field element they are asserted to pack into. -/
structure Input (n : ℕ) (F : Type) where
  /-- Little-endian bits of the limb. -/
  bits : fields n F
  /-- Field element represented by the packed bits. -/
  value : F
deriving ProvableStruct

/-- Assert that `value` is the field element with the given bits, lowest first, computed by
Horner's rule from the top bit. -/
def main {n : ℕ} (input : Var (Input n) (F p)) : Circuit (F p) Unit :=
  assertZero (fieldFromBitsExpr input.bits - input.value)

@[reducible]
instance elaborated (n : ℕ) : ElaboratedCircuit (F p) (Input n) unit main := by
  elaborate_circuit

private theorem evalPacking {n : ℕ} (env : Environment (F p)) (bits : Vector (Expression (F p)) n) :
    Expression.eval env (fieldFromBitsExpr bits) = fieldFromBits (eval env bits) := by
  simpa only [ProvableType.Clean.eval_fields] using (fieldFromBits_eval (eval := env) bits)

/-- Verified equality of a field element and its little-endian bit packing. -/
def circuit (n : ℕ) : FormalAssertion (F p) (Input n) where
  name := "packBits"
  main
  elaborated := elaborated n
  Spec input := input.value = fieldFromBits input.bits
  soundness := by
    circuit_proof_start
    rw [evalPacking env input_var_bits, sub_eq_zero,
      h_input.left] at h_holds
    exact h_holds.symm
  completeness := by
    circuit_proof_start
    rw [evalPacking env.toEnvironment input_var_bits, sub_eq_zero, h_spec, h_input.left]

@[circuit_norm]
lemma localLength_eq (n : ℕ) (input : Var (Input n) (F p)) :
    (circuit n).localLength input = 0 := rfl

lemma interactions_eq (n : ℕ) (input : Var (Input n) (F p)) (offset : ℕ) :
    (((circuit n).main input).operations offset).interactions = [] := by
  simp [circuit, main, circuit_norm]

end Gadgets.PackBits

namespace Gadgets.PackLimbs
open Utils.Bits
variable {p : ℕ} [Fact p.Prime]

/-- Assert that each of `k` limbs packs its `w` bits. -/
def main {k w : ℕ} (limbs : Var (ProvableVector (PackBits.Input w) k) (F p)) :
    Circuit (F p) Unit :=
  Circuit.forEach limbs (PackBits.circuit w)

@[reducible]
instance elaborated (k w : ℕ) :
    ElaboratedCircuit (F p) (ProvableVector (PackBits.Input w) k) unit main := by
  elaborate_circuit

/-- Apply the bit-packing contract independently to all limbs. -/
def circuit (k w : ℕ) : FormalAssertion (F p) (ProvableVector (PackBits.Input w) k) where
  name := "packLimbs"
  main
  elaborated := elaborated k w
  Spec limbs := ∀ l : Fin k, limbs[l].value = fieldFromBits limbs[l].bits
  soundness := by
    circuit_proof_start [PackBits.circuit]
    exact h_holds
  completeness := by
    circuit_proof_start [PackBits.circuit]
    exact h_spec

@[circuit_norm]
lemma localLength_eq (k w : ℕ)
    (input : Var (ProvableVector (PackBits.Input w) k) (F p)) :
    (circuit k w).localLength input = 0 := by
  simp only [circuit, FormalCircuitBase.localLength, elaborated]
  rfl

lemma interactions_eq (k w : ℕ) (input : Var (ProvableVector (PackBits.Input w) k) (F p))
    (offset : ℕ) : (((circuit k w).main input).operations offset).interactions = [] := by
  simp [circuit, main, circuit_norm, FormalAssertion.toSubcircuit_interactions,
    PackBits.interactions_eq]

end Gadgets.PackLimbs
