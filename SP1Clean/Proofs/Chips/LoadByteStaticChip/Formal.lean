import SP1Clean.Native.Chips.LoadByteStaticChip.Defs
import SP1Clean.Proofs.Chips.LoadByteChip.Formal

/-! # Semantic preservation at the alternative LoadByte consumer

The alternative uses the existing input, row, assumptions and semantic specification.
The proof consumes its two fixed lookups and preserves the original circuit's contract.
-/

namespace SP1Clean.LoadByteStaticChip

open Circuit
open LoadByteChip (Inputs Columns Spec Assumptions ProverAssumptions)
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Only this named occurrence is removed; equality of keys does not select occurrences. -/
def selectedRange (input : Var Inputs (ZMod p)) : AbstractInteraction (ZMod p) :=
  (byteChannel.pulledIf (input.is_lb + input.is_lbu)
    (⟨3, 0, input.selected_limb_low_byte,
      (input.selected_limb - input.selected_limb_low_byte) * Expression.const ((256 : ZMod p)⁻¹)⟩ :
      ByteRow (Expression (ZMod p)))).toRaw

/-- The replaced pull is the first interaction outside the shared readers and gadgets. -/
private theorem shallowInteractions_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((LoadByteChip.main input).operations offset).shallowInteractions =
      selectedRange input :: ((main input).operations offset).shallowInteractions := rfl

/-- For a binary gate, a U8Range guarantee says exactly that both gated lookup values
are bytes. On padding rows this leaves the original limb and low byte unrestricted. -/
private theorem selectedRange_iff (input : Var Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p))
    (asserts : ∀ e ∈ ((LoadByteChip.main input).operations offset).shallowConstraints, env e = 0) :
    (selectedRange input).Guarantees env ↔
      (env ((input.is_lb + input.is_lbu) * input.selected_limb_low_byte)).val < 256 ∧
      (env ((input.is_lb + input.is_lbu) *
        ((input.selected_limb - input.selected_limb_low_byte) *
          Expression.const ((256 : ZMod p)⁻¹)))).val < 256 := by
  have gate := asserts ((input.is_lb + input.is_lbu) * ((input.is_lb + input.is_lbu) - 1))
    (List.mem_of_getLast? rfl)
  simp only [selectedRange, circuit_norm, byteChannel, byteRowSpec_u8range_pair] at gate ⊢
  rcases bool_of_mul_pred gate with h | h <;> simp [h]

/-- Reconstruct the original pull guarantee from both fixed lookups. The original proof
then supplies the meaning of the row and every remaining channel requirement. -/
theorem soundness : GeneralFormalCircuit.Soundness (ZMod p) main Assumptions Spec := by
  circuit_proof_start_core
  obtain ⟨asserts, lookups, received, readers⟩ := constraintsHold_soundness_iff_forall_mem.mp h_holds
  have range := (selectedRange_iff input_var i₀ env asserts).mpr
    ⟨lookups _ List.mem_cons_self, lookups _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have original : ConstraintsHold.Soundness env ((LoadByteChip.main input_var).operations i₀) := by
    rw [constraintsHold_soundness_iff_forall_mem, shallowInteractions_eq, List.forall_mem_cons]
    exact ⟨asserts, fun _ h => (List.not_mem_nil h).elim, ⟨range, received⟩, readers⟩
  have result := LoadByteChip.soundness i₀ env input_var input h_input h_assumptions original
  refine ⟨result.1, ?_⟩
  have req := Operations.requirements_iff_forall_mem.mp result.2
  rw [shallowInteractions_eq, List.forall_mem_cons] at req
  exact Operations.requirements_iff_forall_mem.mpr ⟨req.1.2, req.2⟩

/-- The original witness proof supplies both byte bounds on an active row and the activity
gate on every row. The fixed lookups allocate no witnesses. -/
theorem completeness :
    GeneralFormalCircuit.Completeness (ZMod p) main ProverAssumptions (fun _ _ _ => True) := by
  circuit_proof_start_core
  have original := LoadByteChip.completeness i₀ env input_var h_env input h_input h_assumptions
  obtain ⟨asserts, _, received, readers⟩ := constraintsHold_completeness_iff_forall_mem.mp original.1
  rw [shallowInteractions_eq, List.forall_mem_cons] at received
  have bytes := (selectedRange_iff input_var i₀ env asserts).mp received.1
  refine ⟨constraintsHold_completeness_iff_forall_mem.mpr ⟨asserts, ?_, received.2, readers⟩, trivial⟩
  apply List.forall_mem_cons.mpr
  refine ⟨bytes.1, List.forall_mem_cons.mpr ⟨bytes.2, ?_⟩⟩
  exact fun _ h => (List.not_mem_nil h).elim

/-- The alternative circuit has exactly the existing semantic contract. -/
def circuit : GeneralFormalCircuit (ZMod p) Inputs Columns where
  computableWitnesses := by
    intro n input env env'
    have original : FormalCircuitBase.ComputableWitnesses (F := ZMod p)
        (Input := Inputs) (Output := Columns) LoadByteChip.main :=
      LoadByteChip.circuit.computableWitnesses
    simpa only [main, LoadByteChip.main, circuit_norm] using original n input env env'
  main
  elaborated
  Assumptions := LoadByteChip.Assumptions
  Spec := LoadByteChip.Spec
  ProverAssumptions := LoadByteChip.ProverAssumptions
  ProverSpec _ _ _ := True
  channelsWithRequirements := [stateChannel.toRaw, memoryChannel.toRaw]
  soundness := soundness
  completeness := completeness
  requirementsChannelsLawful := by
    preserve_tactic_target
    intro input_var i₀
    simp only [circuit_norm, main, byteChannel, stateChannel, memoryChannel, programChannel,
      AddressOperation.circuit, Readers.CPUState.circuit, Readers.ITypeReader.circuit,
      Readers.MemoryAccess.circuit, Readers.RegisterWrite.circuit]
    grind

end SP1Clean.LoadByteStaticChip
