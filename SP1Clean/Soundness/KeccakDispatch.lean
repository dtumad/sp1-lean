module

public import SP1Clean.Native.Chips.Keccak.Syscall
public import SP1Clean.Soundness.SyscallRowSemantics

/-! # Exact dispatch of a live supervisor ECALL

The original SP1 bus uses byte one of x5. The inline receipt uses the full-register guard.
On every allowed live code exactly one of the two routes is active.
-/

public section

namespace SP1Clean.Soundness.KeccakDispatch
open Semantics Native Machine
variable {p : ℕ} [Fact p.Prime] [large : Fact (2 ^ 17 < p)]

private theorem inline_fields (w : Word (ZMod p)) (h : w.isU64 ∧ SyscallKind.Supported w.toBitVec64) :
    w[1] = 0 ∧ w.toBitVec64.toNat / 256 % 256 = 0 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp ((SyscallKind.mem_encoded_iff w).mpr h)
  rw [SyscallKind.encode, Semantics.toBitVec64_bitVecToWord]
  cases k <;> simp [SyscallKind.code, Semantics.bitVecToWord]

/-- The physical handler gates distinguish the eight inline encodings from the ninth full x5 word. -/
theorem routes (r : SyscallInstrsChip.Inputs (ZMod p)) (valid : SyscallInstrsChip.Spec r)
    (guard : PrecompileCodeGuard.Spec ⟨r.op_a_memory.prev_value, r.is_real⟩) (active : r.is_real = 1) :
    (SyscallKind.Supported (syscallEventOfRow r).rawCode ∧
      Native.Keccak.Syscall.inlineGate r = 1 ∧ SyscallInstrsChip.tableByte r = 0) ∨
    ((syscallEventOfRow r).rawCode = Semantics.Keccak.code ∧
      Native.Keccak.Syscall.inlineGate r = 0 ∧ SyscallInstrsChip.tableByte r = 1 ∧ SyscallInstrsChip.syscallId r = 9) := by
  have route := tableByte_syscallEventOfRow r valid.selectorsValid active
  change r.op_a_memory.prev_value.toBitVec64.toNat / 256 % 256 = _ at route
  rcases guard.2 active with supported | ninth
  · obtain ⟨high, routing⟩ := inline_fields _ supported
    exact Or.inl ⟨supported.2, by simp [Native.Keccak.Syscall.inlineGate, active, high],
      ZMod.val_injective p (route.symm.trans (routing.trans ZMod.val_zero.symm))⟩
  · change r.op_a_memory.prev_value = PrecompileCodeGuard.encoded at ninth
    have code : r.op_a_memory.prev_value.toBitVec64 = Semantics.Keccak.code := by
      rw [ninth, PrecompileCodeGuard.encoded, Semantics.toBitVec64_bitVecToWord]
    have high : r.op_a_memory.prev_value[1] = 1 := by
      rw [ninth]
      change ((1 : ℕ) : ZMod p) = 1
      simp
    have id := syscallId_syscallEventOfRow r valid.selectorsValid active
    change r.op_a_memory.prev_value.toBitVec64.toNat % 256 = _ at id
    rw [code] at route id
    change 1 = (SyscallInstrsChip.tableByte r).val at route
    change 9 = (SyscallInstrsChip.syscallId r).val at id
    refine Or.inr ⟨code, by simp [Native.Keccak.Syscall.inlineGate, active, high], ?_, ?_⟩
    · apply ZMod.val_injective
      simpa only [ZMod.val_one, Nat.mod_eq_of_lt (show 1 < p by have := large.out; omega)] using route.symm
    · apply ZMod.val_injective
      exact id.symm.trans (ZMod.val_natCast_of_lt (show 9 < p by have := large.out; omega)).symm

end SP1Clean.Soundness.KeccakDispatch
