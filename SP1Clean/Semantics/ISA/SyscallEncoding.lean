module

public import SP1Clean.Semantics.ISA.SyscallCode
public import SP1Clean.Semantics.ISA.Decode
public import SP1Clean.Math.WordEquality

/-! # Canonical field encoding of the native syscall profile

The four-limb representation preserves the complete register, including zero upper limbs.
Membership in the encoded semantic inventory is independent of prover data or a lookup mechanism.
-/

@[expose] public section

namespace SP1Clean.Semantics.SyscallKind

open SP1Clean.Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Encode the full register as four little-endian 16-bit limbs. -/
def encode (kind : SyscallKind) : Word (ZMod p) := Word.ofBitVec64 kind.code

/-- Enumerating the encoded inventory is exactly the semantic full-word profile. -/
theorem mem_encoded_iff (word : Word (ZMod p)) :
    word ∈ all.map encode ↔ word.isU64 ∧ Supported word.toBitVec64 := by
  rw [List.mem_map]
  constructor
  · rintro ⟨kind, _, rfl⟩
    exact ⟨Word.isU64_ofBitVec64 _, kind, (Word.toBitVec64_ofBitVec64 _).symm⟩
  · rintro ⟨bound, kind, equal⟩
    refine ⟨kind, mem_all kind, Word.eq_of_toBitVec64_eq (Word.isU64_ofBitVec64 _) bound ?_⟩
    exact (Word.toBitVec64_ofBitVec64 _).trans equal

end SP1Clean.Semantics.SyscallKind
