/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Proofs.Chips.ByteChip.RangeChip
public import ToClean.Gadgets.OneHot
public import ToClean.Gadgets.VariableRange

/-! # A runtime decoder for the fixed SP1 Range providers

The decoder checks a value and its requested bit width independently of the Byte
channel. Its selectors identify the provider that can generate the requested row
at any multiplicity, including zero. The installed provider family stays unchanged.
-/

open Clean

namespace SP1CleanTest.Core.Gadgets

open Circuit SP1Clean

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- A single installed width is selected, and its actual generator accepts the value. -/
def Routed (request : fieldPair (ZMod p)) (selectors : fields 17 (ZMod p)) (data : ProverData (ZMod p)) : Prop :=
  ∃ width ∈ RangeChip.allWidths, request.2.val = width.val ∧
    selectors = Vector.ofFn (fun i => if width.val = i.val then 1 else 0) ∧
    ∀ (m : ZMod p) (hint : ProverHint (ZMod p)),
      (RangeChip.circuitFor width).ProverAssumptions ⟨request.1, m⟩ data hint

/-- Constrain the value at runtime and decode the width into the 17 physical choices. -/
def main (request : Var fieldPair (ZMod p)) : Circuit (ZMod p) (Var (fields 17) (ZMod p)) := do
  assertion (Gadgets.VariableRange.rangeCheck 16 (pow_lt_of_limb_bound (by decide))) request
  Gadgets.OneHot.circuit 17 (by have := Fact.out (p := 2 ^ 17 < p); omega) request.2

/-- The exact opcode-six Byte message supplies the assumptions of both subcircuits. -/
public def decoder : GeneralFormalCircuit (ZMod p) fieldPair (fields 17) where
  main := main
  Spec := Routed
  ProverAssumptions request _ _ := ByteRowSpec ⟨6, request.1, request.2, 0⟩
  soundness := by
    circuit_proof_start [main, Gadgets.VariableRange.rangeCheck, Gadgets.OneHot.circuit]
    cases h_input
    obtain ⟨⟨_, bound⟩, width, selected⟩ := h_holds
    exact ⟨⟨_, width⟩, List.mem_finRange _, rfl, selected, fun _ _ => bound⟩
  completeness := by
    circuit_proof_start [main, Gadgets.VariableRange.rangeCheck, Gadgets.OneHot.circuit]
    cases h_input
    obtain ⟨bound, width, _⟩ := (byteRowSpec_range_fields _ _ _).mp h_assumptions
    exact ⟨⟨width, bound⟩, Nat.lt_succ_of_le width⟩

/-- The full Byte message admits a routing exactly when its value and width can
be served and its unused cell is zero. This includes widths zero and sixteen. -/
public theorem range_message_iff (value bits unused : ZMod p) (data : ProverData (ZMod p)) :
    ByteRowSpec ⟨6, value, bits, unused⟩ ↔
      unused = 0 ∧ ∃ selectors, decoder.Spec (value, bits) selectors data := by
  rw [byteRowSpec_range_fields]
  constructor
  · rintro ⟨bound, valid, zero⟩
    let width : RangeChip.Width := ⟨bits.val, Nat.lt_succ_of_le valid⟩
    exact ⟨zero, _, width, List.mem_finRange _, rfl, rfl, fun _ _ => bound⟩
  · rintro ⟨zero, _, width, _, selected, _, ready⟩
    have bound : value.val < 2 ^ width.val := ready 1 (.empty _)
    change bits.val = width.val at selected
    exact ⟨selected.symm ▸ bound, selected.trans_le (Nat.le_of_lt_succ width.isLt), zero⟩

end SP1CleanTest.Core.Gadgets
