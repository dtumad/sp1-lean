import SP1Clean.Native.Chips.Keccak.Tables
import SP1Clean.FormalModel.Contracts.WritePermission

/-! # Write permissions for the physical supervisor Keccak controller -/

namespace SP1Clean.Native.Keccak.Permission
open Circuit Air.Flat Semantics
variable {p : ℕ} [Fact p.Prime] [large : Fact (2 ^ 24 < p)]
local instance : Fact (2 ^ 17 < p) := ⟨by have := large.out; omega⟩

/-- Address of one byte in the 25 actual aligned Memory writes. -/
def byteAddress {α : Type} [Add α] (c : Controller.Inputs α) (i : Fin 200) (offset : α) : fields 3 α :=
  Address.offset c.addrs[(⟨i.val / 8, by omega⟩ : Fin 25)].value offset

/-- Native extension of the released controller with one gated request per guest byte. -/
def main (c : Var Controller.Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  let _ ← Controller.circuit c
  Circuit.forEach (Vector.finRange 200) fun i =>
    WritePermissionProvider.channel.pullIf c.real (byteAddress c i (.const ((i.val % 8 : ℕ) : ZMod p)))

instance elaborated : ElaboratedCircuit (ZMod p) Controller.Inputs unit main := by
  elaborate_circuit_with { channelsWithGuarantees := WritePermissionProvider.channel.toRaw :: Controller.elaborated.channelsWithGuarantees } using by
    refine ⟨fun _ => rfl, fun _ _ => rfl, ?_⟩
    simp only [circuit_norm, List.subset_def, List.mem_ofFn, List.mem_cons, List.mem_nil_iff, or_false]
    rintro ch (rfl | rfl | rfl | rfl | ⟨_, rfl⟩) <;> tauto

/-- All emitted byte requests use the controller's activity gate and effective lane addresses. -/
def circuit : GeneralFormalCircuit (ZMod p) Controller.Inputs unit where
  name := (Controller.circuit (p := p)).name
  main
  elaborated
  Assumptions := Controller.circuit.Assumptions
  ProverAssumptions := Controller.circuit.ProverAssumptions
  Spec := Controller.circuit.Spec
  channelsWithRequirements := WritePermissionProvider.channel.toRaw :: Controller.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [Controller.circuit, WritePermissionProvider.channel]
    have row := h_holds h_assumptions
    exact ⟨row, h_assumptions, row.1.1⟩
  completeness := by
    circuit_proof_start [Controller.circuit, WritePermissionProvider.channel]
    exact h_assumptions

/-- The same controller against the syscall demand table, with native write protection enabled. -/
def component : Component (ZMod p) where
  circuit
  Assumptions := circuit.Assumptions
  generation := Controller.component.generation

/-- The signed, gated request on the installed byte-permission channel. -/
def request (c : Var Controller.Inputs (ZMod p)) (i : Fin 200) :=
  (WritePermissionProvider.channel.pulledIf c.real (byteAddress c i (.const ((i.val % 8 : ℕ) : ZMod p)))).toRaw

private theorem flatten_singletons {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn fun i => [f i]).flatten = List.ofFn f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.singleton_append]
    exact congrArg (List.cons _) (ih _)

/-- The original stock interaction list is followed by exactly 200 byte requests, even on padding. -/
theorem row_interactions (c : Var Controller.Inputs (ZMod p)) (offset : ℕ) :
    ((main c).operations offset).interactions =
      ((Controller.main c).operations offset).interactions ++ List.ofFn (request c) := by
  simp only [main, circuit_norm, GeneralFormalCircuit.toSubcircuit_interactions, flatten_singletons]
  rfl

private theorem byte_at {c : Controller.Inputs (ZMod p)} (valid : Controller.Spec c) (live : c.real = 1)
    (bounded : Address.Bounded c.stateAddr.addr) (i : Fin 200) :
    byteAddress c i ((i.val % 8 : ℕ) : ZMod p) = Address.ofNat (Address.toNat c.stateAddr.addr + i.val) := by
  let lane : Fin 25 := ⟨i.val / 8, by omega⟩
  obtain ⟨small, exactAddr⟩ := Controller.effectiveAddress valid live bounded lane
  have guard := valid.1
  rw [live] at guard
  have base := AddressGuard.bounds guard bounded
  change Address.offset c.addrs[lane].value _ = _
  rw [← Address.ofNat_toNat small, exactAddr]
  change Address.offset (Address.ofNat (Address.toNat c.stateAddr.addr + 8 * (i.val / 8))) _ = _
  rw [Address.offset_ofNat _ (i.val % 8) (by omega)]
  congr 1
  omega

/-- With fixed-image permissions on its physical requests, a live row satisfies precisely the
semantic writable-buffer check, including a protected byte in the interior of the span. -/
theorem permitted_iff (image : ProgramImage) {c : Controller.Inputs (ZMod p)} (valid : Controller.Spec c)
    (live : c.real = 1) (bounded : Address.Bounded c.stateAddr.addr) :
    (∀ i : Fin 200, WritePermissionProvider.Permitted image (byteAddress c i ((i.val % 8 : ℕ) : ZMod p))) ↔
      Semantics.Keccak.allowed {readOnly := image.readOnly} (Address.toNat c.stateAddr.addr) := by
  have guard := valid.1
  rw [live] at guard
  obtain ⟨aligned, lower, upper⟩ := AddressGuard.bounds guard bounded
  let ptr := Address.toNat c.stateAddr.addr
  have byte (i : Fin 200) : WritePermissionProvider.Permitted image (byteAddress c i ((i.val % 8 : ℕ) : ZMod p)) ↔
      image.readOnly (ptr + i.val) = false := by
    rw [byte_at valid live bounded]
    change (Address.Bounded (Address.ofNat (p := p) (ptr + i.val)) ∧ _ ∧ _) ↔ _
    have fit : ptr + i.val < 2 ^ 48 := by dsimp [ptr]; omega
    rw [Address.toNat_ofNat _ fit]
    exact ⟨fun h => h.2.2, fun h => ⟨Address.bounded_ofNat _, fit, h⟩⟩
  simp only [Semantics.Keccak.allowed, Bool.and_eq_true_iff, decide_eq_true_eq, HostMemoryPolicy.permits_iff]
  constructor
  · intro paid
    refine ⟨⟨aligned, lower, upper⟩, lower, Nat.le_of_lt upper, ?_⟩
    exact fun k hk => (byte ⟨k, hk⟩).mp (paid ⟨k, hk⟩)
  · intro ok i
    exact (byte i).mpr (ok.2.2.2 i.val i.isLt)

end SP1Clean.Native.Keccak.Permission
