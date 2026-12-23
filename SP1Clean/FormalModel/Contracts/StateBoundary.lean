module

public import Clean.Circuit.Provable
import ToClean.Circuit.StructEvalLemmas

/-! # Endpoints of the native Clean ensemble

Circuit inputs include the execution interval, the host exit value and both
commitment banks. Only the Core adapter needs the full 187-field shard array.
-/

public section

namespace SP1Clean

/-- Public endpoints of the native Clean ensemble. Clocks use `(16, 8, 8, 16)` limbs
and PCs use three 16-bit limbs. The state verifier checks their canonical ranges.

`CommitmentBoundary` binds the digest bytes, deferred field elements and rolling flags to an
immutable verifier-owned statement. Commitment calls authenticate individual declarations
against it. Partial segments need not cover every slot. Exit accounting is independent of the
host's optional stopped status. This native interface is smaller than SP1's full shard record. -/
structure SP1StateBoundary (F : Type) where
  /-- Incoming clock bits 0 through 15 inclusive. -/
  init_clk_0_16 : F
  /-- Incoming clock bits 16 through 23 inclusive. -/
  init_clk_16_24 : F
  /-- Incoming clock bits 24 through 31 inclusive. -/
  init_clk_24_32 : F
  /-- Incoming clock bits 32 through 47 inclusive. -/
  init_clk_32_48 : F
  /-- Incoming PC bits 0 through 15 inclusive. -/
  init_pc0 : F
  /-- Incoming PC bits 16 through 31 inclusive. -/
  init_pc1 : F
  /-- Incoming PC bits 32 through 47 inclusive. -/
  init_pc2 : F
  /-- Outgoing clock bits 0 through 15 inclusive. -/
  final_clk_0_16 : F
  /-- Outgoing clock bits 16 through 23 inclusive. -/
  final_clk_16_24 : F
  /-- Outgoing clock bits 24 through 31 inclusive. -/
  final_clk_24_32 : F
  /-- Outgoing clock bits 32 through 47 inclusive. -/
  final_clk_32_48 : F
  /-- Outgoing PC bits 0 through 15 inclusive. -/
  final_pc0 : F
  /-- Outgoing PC bits 16 through 31 inclusive. -/
  final_pc1 : F
  /-- Outgoing PC bits 32 through 47 inclusive. -/
  final_pc2 : F
  /-- Exit value bound separately from the optional stopped state of the host. -/
  exit_code : F
  /-- Selector for an interval containing an execution step. -/
  is_execution_shard : F
  /-- Eight public-output words flattened to little-endian bytes. -/
  committed_value_digest : Vector F 32
  /-- Eight canonical deferred-proof field elements fixed by the statement. -/
  deferredProofsDigest : Vector F 8
  /-- Public commitment flag; it does not assert slot coverage or call existence. -/
  commitSyscall : F
  /-- Deferred commitment flag, bound to the same immutable statement. -/
  commitDeferredSyscall : F
deriving ProvableStruct
provable_struct_eval_lemmas SP1StateBoundary

section Recombined

variable {F : Type} [Add F] [Mul F] [OfNat F 256] [OfNat F 65536]

/-- The initial boundary's State-bus `clk_high` (bits 24–48), recombined from its two limbs. -/
@[expose, circuit_norm] def SP1StateBoundary.init_clk_high (b : SP1StateBoundary F) : F :=
  b.init_clk_24_32 + b.init_clk_32_48 * 256

/-- The initial boundary's State-bus `clk_low` (bits 0–24), recombined from its two limbs. -/
@[expose, circuit_norm] def SP1StateBoundary.init_clk_low (b : SP1StateBoundary F) : F :=
  b.init_clk_0_16 + b.init_clk_16_24 * 65536

/-- The final boundary's State-bus `clk_high`, recombined from its two limbs. -/
@[expose, circuit_norm] def SP1StateBoundary.final_clk_high (b : SP1StateBoundary F) : F :=
  b.final_clk_24_32 + b.final_clk_32_48 * 256

/-- The final boundary's State-bus `clk_low`, recombined from its two limbs. -/
@[expose, circuit_norm] def SP1StateBoundary.final_clk_low (b : SP1StateBoundary F) : F :=
  b.final_clk_0_16 + b.final_clk_16_24 * 65536

end Recombined

/-- The boundary limbs' range facts — exactly what the verifier row's twelve byte pulls prove
in-circuit (`sp1StateVerifier.Spec`): each clock in genuine `(16, 8, 8, 16)` limbs and each pc limb
16-bit. This is the goodness-filter base case: the pushed initial State message is canonical by
construction, with no boundary premise. -/
@[expose] def SP1StateBoundary.LimbBounds {p : ℕ} [Fact p.Prime] (b : SP1StateBoundary (ZMod p)) : Prop :=
  b.init_clk_0_16.val < 2 ^ 16 ∧ b.init_clk_16_24.val < 2 ^ 8 ∧
  b.init_clk_24_32.val < 2 ^ 8 ∧ b.init_clk_32_48.val < 2 ^ 16 ∧
  b.init_pc0.val < 2 ^ 16 ∧ b.init_pc1.val < 2 ^ 16 ∧ b.init_pc2.val < 2 ^ 16 ∧
  b.final_clk_0_16.val < 2 ^ 16 ∧ b.final_clk_16_24.val < 2 ^ 8 ∧
  b.final_clk_24_32.val < 2 ^ 8 ∧ b.final_clk_32_48.val < 2 ^ 16 ∧
  b.final_pc0.val < 2 ^ 16 ∧ b.final_pc1.val < 2 ^ 16 ∧ b.final_pc2.val < 2 ^ 16

/-- The public input type used by the native circuits. -/
abbrev SP1PublicIO := SP1StateBoundary

/-- Read the native exit field at Sail's word width. -/
def SP1StateBoundary.exitCodeBits {p : ℕ} (b : SP1StateBoundary (ZMod p)) : BitVec 64 :=
  BitVec.ofNat 64 b.exit_code.val

end SP1Clean
