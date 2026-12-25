module

public import SP1Clean.Circuits.Gadgets.IsZero
public import SP1Clean.Circuits.Channels.Channels
public import SP1Clean.Circuits.Channels.ByteTable
public import SP1Clean.Math.Address
public import Clean.Gadgets.Boolean

/-! # The supervisor Keccak controller's aligned 200-byte syscall address check -/

public section

open Clean

namespace SP1Clean.Native.Keccak.AddressGuard
open Circuit
variable {p : ℕ} [Fact p.Prime] [large : Fact (2 ^ 17 < p)]

/-- Supervisor address columns shared by the syscall and the per-lane additions. -/
structure Cols (F : Type) where
  /-- Guest pointer in three little-endian 16-bit limbs. -/
  addr : fields 3 F
  /-- Inverse of the sum of the high limbs on a live row. -/
  minInverse : F
  /-- Tests whether both high limbs equal their maximum value. -/
  maxZero : Circuits.Types.IsZeroOperation F
deriving ProvableStruct
provable_struct_eval_lemmas Cols

/-- Address columns and their controller-row activity flag. -/
structure Inputs (F : Type) where
  /-- Witness for the lower and upper address bounds. -/
  cols : Cols F
  /-- Multiplicity of the controller row. -/
  real : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Check alignment and exclude buffers that reach the end of the guest address space. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  let c := input.cols
  let top := c.addr[1] + c.addr[2]
  assertZero (input.real * (input.real - 1))
  assertZero (c.minInverse * top - input.real)
  assertion IsZeroOperation.circuit ⟨top - 131070, c.maxZero, input.real⟩
  let q := (c.addr[0] + c.maxZero.result * 200) * Expression.const (8 : ZMod p)⁻¹
  Channels.byteChannel.pullIf input.real (⟨6, q, 13, 0⟩ : ByteRow (Expression (ZMod p)))

/-- Address witness conditions, including the range of the aligned low limb. -/
@[expose] def Spec (input : Inputs (ZMod p)) : Prop :=
  let c := input.cols
  let top := c.addr[1] + c.addr[2]
  IsBool input.real ∧ c.minInverse * top = input.real ∧
    IsZeroOperation.Spec ⟨top - 131070, c.maxZero, input.real⟩ ∧
    (input.real = 1 → ((c.addr[0] + c.maxZero.result * 200) * (8 : ZMod p)⁻¹).val < 2 ^ 13)

instance elaborated : ElaboratedCircuit (ZMod p) Inputs unit main := by
  elaborate_circuit_with { channelsWithGuarantees := [Channels.byteChannel.toRaw] }

/-- Verified address guard with the byte table supplying the range check. -/
@[expose] def circuit : FormalAssertion (ZMod p) Inputs where
  main
  elaborated
  Spec
  requirementsChannelsLawful := by
    simp only [main, circuit_norm, seval, ← IsBool.iff_mul_sub_one, IsBool]
    tauto
  soundness := by
    circuit_proof_start [Spec, IsZeroOperation.circuit, IsZeroOperation.Assumptions, Channels.byteChannel]
    obtain ⟨gate, minEq, maximum, range⟩ := h_holds
    have binary := IsBool.iff_mul_sub_one.mpr gate
    refine ⟨⟨binary, sub_eq_zero.mp minEq, maximum binary, ?_⟩, binary⟩
    intro on
    exact (byteRowSpec_range _ (by decide : 13 ≤ 16)).mp (range on)
  completeness := by
    circuit_proof_start [Spec, IsZeroOperation.circuit, IsZeroOperation.Assumptions, Channels.byteChannel]
    obtain ⟨binary, minEq, maximum, range⟩ := h_spec
    refine ⟨IsBool.iff_mul_sub_one.mp binary, sub_eq_zero.mpr minEq, ⟨binary, maximum⟩, ?_⟩
    intro on
    exact (byteRowSpec_range _ (by decide : 13 ≤ 16)).mpr (range on)

/-- Reassemble the precisely range-checked byte count without field wrap. -/
private theorem unpack {x : ZMod p} (h : (x * (8 : ZMod p)⁻¹).val < 2 ^ 13) :
    x.val = (x * (8 : ZMod p)⁻¹).val * 8 := by
  have hp := large.out
  conv_lhs => rw [show x = (x * (8 : ZMod p)⁻¹) * 8 by
    rw [mul_assoc, inv_mul_cancel₀ val_8_ne_zero, mul_one]]
  rw [ZMod.val_mul, val_8_zmod_p, Nat.mod_eq_of_lt (by omega)]

/-- A live row with the CPU's three normalized limbs addresses a valid supervisor buffer. -/
theorem bounds {c : Cols (ZMod p)} (valid : Spec ⟨c, 1⟩) (bounded : Address.Bounded c.addr) :
    Address.toNat c.addr % 8 = 0 ∧ 2 ^ 16 ≤ Address.toNat c.addr ∧
      Address.toNat c.addr + 200 < 2 ^ 48 := by
  obtain ⟨_, minEq, maximum, range⟩ := valid
  have ⟨flag, _⟩ := maximum rfl
  have hp := large.out
  have lo := bounded 0
  have mid := bounded 1
  have high := bounded 2
  change c.addr[0].val < 2 ^ 16 at lo
  change c.addr[1].val < 2 ^ 16 at mid
  change c.addr[2].val < 2 ^ 16 at high
  have nonzero : c.addr[1] + c.addr[2] ≠ 0 := by
    intro z
    simp [z] at minEq
  have sumVal : (c.addr[1] + c.addr[2]).val = c.addr[1].val + c.addr[2].val :=
    ZMod.val_add_of_lt (by omega)
  have lower : 0 < c.addr[1].val + c.addr[2].val := by
    rw [← sumVal]
    exact Nat.pos_of_ne_zero (fun h => nonzero (by simpa using h))
  change c.maxZero.result = (if c.addr[1] + c.addr[2] - 131070 = 0 then 1 else 0) at flag
  have n : (131070 : ZMod p).val = 131070 := ZMod.val_natCast_of_lt (show 131070 < p by omega)
  have t : (200 : ZMod p).val = 200 := ZMod.val_natCast_of_lt (show 200 < p by omega)
  have qr := range rfl
  dsimp only at qr
  unfold Address.toNat
  by_cases max : c.addr[1] + c.addr[2] = 131070
  · simp only [max, sub_self, ite_true] at flag
    simp only [flag, one_mul] at qr
    have eq := unpack qr
    rw [ZMod.val_add_of_lt (by rw [t]; omega), t] at eq
    omega
  · have ne : c.addr[1] + c.addr[2] - 131070 ≠ 0 := sub_ne_zero.mpr max
    simp only [ne, ite_false] at flag
    simp only [flag, zero_mul, add_zero] at qr
    have eq := unpack qr
    have below : c.addr[1].val + c.addr[2].val ≠ 131070 := by
      intro h
      apply max
      apply ZMod.val_injective
      simpa only [sumVal, n] using h
    omega

/-- The witness columns filled by SP1 for a live supervisor address. -/
@[expose] def populate (addr : fields 3 (ZMod p)) : Cols (ZMod p) :=
  let top := addr[1] + addr[2]
  ⟨addr, top⁻¹, IsZeroOperation.populate (top - 131070)⟩

private theorem pack {x : ZMod p} (aligned : x.val % 8 = 0) (small : x.val < 2 ^ 16) :
    (x * (8 : ZMod p)⁻¹).val < 2 ^ 13 := by
  have h : (((x.val / 8 : ℕ) : ZMod p) * 8) = x := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 8), ← Nat.cast_mul,
      show x.val / 8 * 8 = x.val by omega, ZMod.natCast_zmod_val]
  have eq : x * (8 : ZMod p)⁻¹ = ((x.val / 8 : ℕ) : ZMod p) := by
    conv_lhs => rw [← h]
    rw [mul_assoc, mul_inv_cancel₀ val_8_ne_zero, mul_one]
  rw [eq, ZMod.val_natCast_of_lt (by have := large.out; omega)]
  omega

theorem populate_spec {addr : fields 3 (ZMod p)} (bounded : Address.Bounded addr)
    (aligned : Address.toNat addr % 8 = 0) (lower : 2 ^ 16 ≤ Address.toNat addr)
    (upper : Address.toNat addr + 200 < 2 ^ 48) : Spec ⟨populate addr, 1⟩ := by
  have hp := large.out
  have low := bounded 0
  have mid := bounded 1
  have high := bounded 2
  change addr[0].val < 2 ^ 16 at low
  change addr[1].val < 2 ^ 16 at mid
  change addr[2].val < 2 ^ 16 at high
  unfold Address.toNat at aligned lower upper
  have sumVal : (addr[1] + addr[2]).val = addr[1].val + addr[2].val := ZMod.val_add_of_lt (by omega)
  have nz : addr[1] + addr[2] ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at sumVal
    omega
  have zero := IsZeroOperation.spec_populate (addr[1] + addr[2] - 131070) (1 : ZMod p)
  refine ⟨Or.inr rfl, inv_mul_cancel₀ nz, zero, fun _ => ?_⟩
  have flag := (zero rfl).1
  change ((addr[0] + (IsZeroOperation.populate (addr[1] + addr[2] - 131070)).result * 200) *
    (8 : ZMod p)⁻¹).val < 2 ^ 13
  dsimp only at flag
  rw [flag]
  by_cases max : addr[1] + addr[2] = 131070
  · have n : (131070 : ZMod p).val = 131070 := ZMod.val_natCast_of_lt (show 131070 < p by omega)
    have top : addr[1].val + addr[2].val = 131070 := by rwa [← sumVal, max]
    have t : (200 : ZMod p).val = 200 := ZMod.val_natCast_of_lt (show 200 < p by omega)
    simp only [max, sub_self, ite_true, one_mul]
    apply pack <;> rw [ZMod.val_add_of_lt (by rw [t]; omega), t] <;> omega
  · simp only [sub_ne_zero.mpr max, ite_false, zero_mul, add_zero]
    exact pack (by omega) low

end SP1Clean.Native.Keccak.AddressGuard
