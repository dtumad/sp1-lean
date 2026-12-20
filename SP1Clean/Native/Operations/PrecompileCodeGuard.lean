module

public import Clean.Gadgets.Boolean
public import SP1Clean.Native.Operations.SyscallCodeGuard
public import SP1Clean.Semantics.Host.Keccak

/-! # Full-register ECALL guard for the supervisor precompile profile

The second 16-bit limb selects the Keccak encoding. At an active row it is either zero
(the existing inline profile) or one (all four limbs must encode KECCAK_PERMUTE).
-/

public section

open Clean

namespace SP1Clean.Native.PrecompileCodeGuard

open Circuit SP1Clean.Semantics
open SyscallCodeGuard (Inputs)
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Four-limb register representation of KECCAK_PERMUTE. -/
@[expose] def encoded : Word (ZMod p) := Word.ofBitVec64 Keccak.code

private theorem high_inline {word : Word (ZMod p)}
    (valid : word.isU64 ∧ SyscallKind.Supported word.toBitVec64) : word[1] = 0 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp ((SyscallKind.mem_encoded_iff word).mpr valid)
  cases k <;> simp [SyscallKind.encode, SyscallKind.code, Word.ofBitVec64_eq_limbs]

omit [Fact (2 ^ 17 < p)] in
private theorem high_keccak : (encoded (p := p))[1] = 1 := by
  change ((1 : ℕ) : ZMod p) = 1
  simp

/-- A live row carries a supported inline code or the exact Keccak register value. -/
@[expose] def Spec (input : Inputs (ZMod p)) : Prop :=
  IsBool input.is_real ∧ (input.is_real = 1 →
    (input.code.isU64 ∧ SyscallKind.Supported input.code.toBitVec64) ∨ input.code = encoded)

/-- Select the inline guard or check all four limbs of the Keccak code. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  assertBool input.is_real
  let table := input.is_real * input.code[1]
  assertBool table
  SyscallCodeGuard.circuit ⟨input.code, input.is_real - table⟩
  Circuit.forEach (Vector.finRange 4) fun i =>
    assertZero (table * (input.code[i] - .const (encoded (p := p))[i]))

omit [Fact (2 ^ 17 < p)] in
private theorem of_checks (word : Word (ZMod p)) (real : ZMod p)
    (binary : IsBool real) (table : IsBool (real * word[1]))
    (inline : SyscallCodeGuard.Spec ⟨word, real - real * word[1]⟩)
    (exactWord : ∀ i : Fin 4, real * word[1] * (word[i] - encoded[i]) = 0) :
    Spec ⟨word, real⟩ := by
  refine ⟨binary, ?_⟩
  intro on
  change real = 1 at on
  subst real
  simp only [one_mul] at table exactWord inline
  rcases table with zero | one
  · exact Or.inl (inline.2 (by simp [zero]))
  · right
    ext i hi : 1
    simpa only [one, one_mul, sub_eq_zero, Fin.getElem_fin] using exactWord ⟨i, hi⟩

private theorem checks_of (word : Word (ZMod p)) (real : ZMod p) (h : Spec ⟨word, real⟩) :
    IsBool real ∧ IsBool (real * word[1]) ∧ SyscallCodeGuard.Spec ⟨word, real - real * word[1]⟩ ∧
      ∀ i : Fin 4, real * word[1] * (word[i] - encoded[i]) = 0 := by
  obtain ⟨binary, valid⟩ := h
  rcases binary with off | on
  · change real = 0 at off
    simp [off, SyscallCodeGuard.Spec, IsBool]
  · change real = 1 at on
    subst real
    rcases valid rfl with old | eq
    · simp [high_inline old, SyscallCodeGuard.Spec, IsBool, old]
    · change word = encoded at eq
      subst word
      simp [high_keccak, SyscallCodeGuard.Spec, IsBool]

instance elaborated : ElaboratedCircuit (ZMod p) Inputs unit main := by elaborate_circuit

/-- Verified supervisor syscall code check for a complete register word. -/
@[expose] def circuit : FormalAssertion (ZMod p) Inputs where
  main
  elaborated
  Spec
  soundness := by
    circuit_proof_start [SyscallCodeGuard.circuit]
    exact of_checks _ _ h_holds.1 h_holds.2.1 h_holds.2.2.1 h_holds.2.2.2
  completeness := by
    circuit_proof_start [SyscallCodeGuard.circuit]
    exact checks_of _ _ h_spec

end SP1Clean.Native.PrecompileCodeGuard
