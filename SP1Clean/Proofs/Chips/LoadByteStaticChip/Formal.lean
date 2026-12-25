module

public import SP1Clean.Native.Chips.LoadByteStaticChip.Defs
public import SP1Clean.Proofs.Chips.LoadByteChip.Formal
import ToClean.Gadgets.Equality

/-! # Semantic preservation at the alternative LoadByte consumer

The alternative uses the existing input, row, assumptions and semantic specification.
The proof consumes its two fixed lookups and preserves the original circuit's contract.
-/

public section

open Clean

namespace SP1Clean.LoadByteStaticChip

open Circuit
open LoadByteChip (Inputs Columns Spec Assumptions ProverAssumptions)
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

local instance : Fact (p > 512) := ⟨by have := Fact.out (p := 2 ^ 17 < p); omega⟩

/-- Only this named occurrence is removed; equality of keys does not select occurrences. -/
@[expose] def selectedRange (input : Var Inputs (ZMod p)) : AbstractInteraction (ZMod p) :=
  (byteChannel.pulledIf (input.is_lb + input.is_lbu)
    (⟨3, 0, input.selected_limb_low_byte,
      (input.selected_limb - input.selected_limb_low_byte) * Expression.const ((256 : ZMod p)⁻¹)⟩ :
      ByteRow (Expression (ZMod p)))).toRaw

/-- The replaced pull is the first interaction outside the shared readers and gadgets. -/
private theorem shallowInteractions_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((LoadByteChip.main input).operations offset).shallowInteractions =
      selectedRange input :: ((main input).operations offset).shallowInteractions := rfl

-- Normalize just the four lists exposed by Clean's local soundness and completeness rules.
-- Separate equations keep elaboration from unfolding the readers during unification.
private theorem shallowConstraints_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).shallowConstraints =
      ((LoadByteChip.main input).operations offset).shallowConstraints := rfl

private theorem subcircuits_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).subcircuits =
      ((LoadByteChip.main input).operations offset).subcircuits := rfl

private theorem original_shallowLookups (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((LoadByteChip.main input).operations offset).shallowLookups = [] := rfl

private theorem shallowLookups_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((main input).operations offset).shallowLookups =
      [{ table := Gadgets.ByteTable.toRaw,
         entry := #v[(input.is_lb + input.is_lbu) * input.selected_limb_low_byte] },
       { table := Gadgets.ByteTable.toRaw,
         entry := #v[(input.is_lb + input.is_lbu) *
           ((input.selected_limb - input.selected_limb_low_byte) *
             Expression.const ((256 : ZMod p)⁻¹))] }] := rfl

omit [Fact (2 ^ 17 < p)] in
private theorem eval_byte (env : Environment (ZMod p)) (x : Expression (ZMod p)) :
    (Eval.eval env x : ZMod p).val < 256 ↔ (env x).val < 256 :=
  iff_of_eq (congrArg (fun v : ZMod p => v.val < 256) (ProvableType.Clean.eval_field env x))

private theorem byte_soundness (env : Environment (ZMod p)) (x : Expression (ZMod p)) :
    (Lookup.mk Gadgets.ByteTable.toRaw #v[x]).Soundness env ↔ (env x).val < 256 :=
  Iff.trans (Lookup.soundess_def Gadgets.ByteTable env x) (eval_byte env x)

private theorem byte_completeness (env : Environment (ZMod p)) (x : Expression (ZMod p)) :
    (Lookup.mk Gadgets.ByteTable.toRaw #v[x]).Completeness env ↔ (env x).val < 256 :=
  Iff.trans (Lookup.completeness_def Gadgets.ByteTable env x) (eval_byte env x)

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

private theorem original_holds (input : Var Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p))
    (holds : ConstraintsHold.Soundness env ((main input).operations offset)) :
    ConstraintsHold.Soundness env ((LoadByteChip.main input).operations offset) := by
  rw [constraintsHold_soundness_iff_forall_mem, shallowConstraints_eq, subcircuits_eq,
    shallowLookups_eq, List.forall_mem_cons, List.forall_mem_cons, byte_soundness,
    byte_soundness] at holds
  rw [constraintsHold_soundness_iff_forall_mem, original_shallowLookups,
    shallowInteractions_eq, List.forall_mem_cons]
  have range := (selectedRange_iff input offset env holds.1).mpr
    ⟨holds.2.1.1, holds.2.1.2.1⟩
  exact ⟨holds.1, fun _ h => (List.not_mem_nil h).elim, ⟨range, holds.2.2.1⟩, holds.2.2.2⟩

/-- Reconstruct the original pull guarantee from both fixed lookups. The original proof
then supplies the meaning of the row and every remaining channel requirement. -/
theorem soundness : GeneralFormalCircuit.Soundness (ZMod p) main Assumptions Spec := by
  circuit_proof_start_core
  have result := LoadByteChip.soundness i₀ env input_var input h_input h_assumptions
    (original_holds input_var i₀ env h_holds)
  refine ⟨?_, ?_⟩
  · rw [output_eq_original]
    exact result.1
  · have req := Operations.requirements_iff_forall_mem.mp result.2
    rw [shallowInteractions_eq, List.forall_mem_cons] at req
    rw [Operations.requirements_iff_forall_mem, subcircuits_eq]
    exact ⟨req.1.2, req.2⟩

/-- The original witness proof supplies both byte bounds on an active row and the activity
gate on every row. The fixed lookups allocate no witnesses. -/
theorem completeness :
    GeneralFormalCircuit.Completeness (ZMod p) main ProverAssumptions (fun _ _ _ => True) := by
  circuit_proof_start_core
  have original := LoadByteChip.completeness i₀ env input_var h_env input h_input h_assumptions
  have holds := constraintsHold_completeness_iff_forall_mem.mp original.1
  rw [shallowInteractions_eq, List.forall_mem_cons] at holds
  have bytes := (selectedRange_iff input_var i₀ env holds.1).mp holds.2.2.1.1
  refine ⟨?_, trivial⟩
  rw [constraintsHold_completeness_iff_forall_mem, shallowConstraints_eq, subcircuits_eq,
    shallowLookups_eq, List.forall_mem_cons, List.forall_mem_cons, byte_completeness,
    byte_completeness]
  exact ⟨holds.1, ⟨bytes.1, bytes.2, fun _ h => (List.not_mem_nil h).elim⟩,
    holds.2.2.1.2, holds.2.2.2⟩

/-- The alternative circuit has exactly the existing semantic contract. -/
@[expose] def circuit : GeneralFormalCircuit (ZMod p) Inputs Columns where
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
