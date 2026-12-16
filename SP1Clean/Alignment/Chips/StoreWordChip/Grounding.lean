import ToClean.Gadgets.Equality
import SP1Clean.Machine.Grounding.Contracts

/-! # StoreWord instruction grounding -/

open LeanRV64D

namespace SP1Clean.Soundness

open Sail LeanRV64D LeanRV64D.Functions
open Air.Flat Circuit
open SP1Clean.Soundness.Target
open SP1Clean.Soundness.TimedGrounding
open SP1Clean.Semantics
open SP1Clean.Channels (StateMsg MemoryMsg memoryChannel byteChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

section

variable [Fact (2 ^ 25 < p)]

/-- The StoreWord descriptor in the supported Core registry. -/
def storeWordChipDescriptor : SupportedChip p :=
  ⟨.storeWord, StoreWordChip.kind, StoreWordChip.circuit, StoreWordChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
theorem storeWordChipDescriptor_table :
    (storeWordChipDescriptor (p := p)).table =
      ({ circuit := StoreWordChip.circuit (p := p), Assumptions := (StoreWordChip.circuit (p := p)).Assumptions, generation := StoreWordChip.generation } : Component (ZMod p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeWordChipDescriptor_view (input : StoreWordChip.Inputs (ZMod p))
    (output : StoreWordChip.Columns (ZMod p)) :
    (storeWordChipDescriptor (p := p)).kind.view input output =
      StoreWordChip.rowView input output := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeWordChipDescriptor_ramAccess (input : StoreWordChip.Inputs (ZMod p))
    (output : StoreWordChip.Columns (ZMod p)) :
    (storeWordChipDescriptor (p := p)).kind.ramAccess input output =
      some (StoreWordChip.ramAccessView input output) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeWordChipDescriptor_rdGuard :
    (storeWordChipDescriptor (p := p)).rdGuard = .any := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeWordChipDescriptor_assumptions_iff
    (env : Environment (ZMod p)) :
    (storeWordChipDescriptor (p := p)).table.CircuitAssumptions env ↔
      StoreWordChip.Assumptions
        (circuitRowInputOf StoreWordChip.circuit StoreWordChip.generation env) env.data := by
  chipAssumptionsIff storeWord

omit [Fact (2 ^ 25 < p)] in
theorem storeWordAssumptions_env
    (env : Environment (ZMod p)) (data : ProverData (ZMod p))
    (base : Word.isU64
      ((circuitRowViewOf StoreWordChip.circuit StoreWordChip.generation
        StoreWordChip.rowView env).adapter.op_b_memory.prev_value))
    (immediate : Word.isU64
      (circuitRowViewOf StoreWordChip.circuit StoreWordChip.generation StoreWordChip.rowView env).adapter.op_c)
    (storeValue : Word.isU64
      (circuitRowInputOf StoreWordChip.circuit StoreWordChip.generation env).store_value) :
    StoreWordChip.Assumptions
      (circuitRowInputOf StoreWordChip.circuit StoreWordChip.generation env) data := by
  rw [circuitRowViewOf_eq_typed] at base immediate
  unfold StoreWordChip.Assumptions
  refine ⟨?_, ?_, fun _ => storeValue⟩
  · simpa only [StoreWordChip.Inputs.op_b_val, StoreWordChip.rowView,
      Circuits.Types.ITypeReader.toAdapterView] using base
  · simpa only [StoreWordChip.Inputs.op_c_imm, StoreWordChip.rowView,
      Circuits.Types.ITypeReader.toAdapterView] using immediate

theorem storeWordSpec_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (h : ((storeWordChipDescriptor (p := p)).decodeRow data physical).chipSpec data) :
    StoreWordChip.Spec
      (circuitRowInputOf StoreWordChip.circuit StoreWordChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf StoreWordChip.circuit StoreWordChip.generation
        (Environment.fromArray physical data))
      data := by
  unfold storeWordChipDescriptor at h
  exact chipSpec_of_literalDescriptor StoreWordChip.kind StoreWordChip.circuit StoreWordChip.generation
    rfl .storeWord data physical h

theorem storeWordAdvanceReady_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (program : GuestProgram) (state : SailState)
    (h : StoreWordChip.AdvanceReady
      (circuitRowInputOf StoreWordChip.circuit StoreWordChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf StoreWordChip.circuit StoreWordChip.generation
        (Environment.fromArray physical data))
      program state) :
    ((storeWordChipDescriptor (p := p)).decodeRow data physical).kind.advanceReady
      ((storeWordChipDescriptor (p := p)).decodeRow data physical).inputs
      ((storeWordChipDescriptor (p := p)).decodeRow data physical).cols
      program state := by
  unfold storeWordChipDescriptor
  apply advanceReady_of_literalDescriptor StoreWordChip.kind StoreWordChip.circuit StoreWordChip.generation
    rfl .storeWord data physical program state
  exact h

omit [Fact (2 ^ 25 < p)] in
private theorem storeWordRmw0Constraint_mem
    (input : Var StoreWordChip.Inputs (ZMod p)) (offset : ℕ) :
    input.store_value[0] -
        (input.memory_access.prev_value[0] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[0]) * (1 - input.offset_bit)) - 0 ∈
      ((StoreWordChip.main input).operations offset).constraints := by
  simp only [StoreWordChip.main, circuit_norm]
  iterate 4 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      (input.store_value[0] -
        (input.memory_access.prev_value[0] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[0]) * (1 - input.offset_bit)))
      0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeWordRmw1Constraint_mem
    (input : Var StoreWordChip.Inputs (ZMod p)) (offset : ℕ) :
    input.store_value[1] -
        (input.memory_access.prev_value[1] +
          (input.adapter.op_a_memory.prev_value[1] -
            input.memory_access.prev_value[1]) * (1 - input.offset_bit)) - 0 ∈
      ((StoreWordChip.main input).operations offset).constraints := by
  simp only [StoreWordChip.main, circuit_norm]
  iterate 5 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      (input.store_value[1] -
        (input.memory_access.prev_value[1] +
          (input.adapter.op_a_memory.prev_value[1] -
            input.memory_access.prev_value[1]) * (1 - input.offset_bit)))
      0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeWordRmw2Constraint_mem
    (input : Var StoreWordChip.Inputs (ZMod p)) (offset : ℕ) :
    input.store_value[2] -
        (input.memory_access.prev_value[2] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[2]) * input.offset_bit) - 0 ∈
      ((StoreWordChip.main input).operations offset).constraints := by
  simp only [StoreWordChip.main, circuit_norm]
  iterate 6 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      (input.store_value[2] -
        (input.memory_access.prev_value[2] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[2]) * input.offset_bit))
      0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeWordRmw3Constraint_mem
    (input : Var StoreWordChip.Inputs (ZMod p)) (offset : ℕ) :
    input.store_value[3] -
        (input.memory_access.prev_value[3] +
          (input.adapter.op_a_memory.prev_value[1] -
            input.memory_access.prev_value[3]) * input.offset_bit) - 0 ∈
      ((StoreWordChip.main input).operations offset).constraints := by
  simp only [StoreWordChip.main, circuit_norm]
  iterate 7 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      (input.store_value[3] -
        (input.memory_access.prev_value[3] +
          (input.adapter.op_a_memory.prev_value[1] -
            input.memory_access.prev_value[3]) * input.offset_bit))
      0 _

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem StoreWordChip.evalOffsetBit
    (env : Environment (ZMod p))
    (input : Var StoreWordChip.Inputs (ZMod p)) :
    Expression.eval env input.offset_bit =
      (Eval.eval env input).offset_bit := by
  rw [ProvableStruct.eval_var_eq_eval]
  have hOffset :
      (ProvableStruct.eval env input).offset_bit = Eval.eval env input.offset_bit := rfl
  rw [hOffset, ProvableType.eval_field]

private def storeWordAddressInput
    (input : StoreWordChip.Inputs (Expression (ZMod p))) :
    AddressOperation.Inputs (Expression (ZMod p)) :=
  ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, input.is_real⟩

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem storeWordAddressInput_offsetBit2
    (env : Environment (ZMod p))
    (input : StoreWordChip.Inputs (Expression (ZMod p))) :
    Expression.eval env (storeWordAddressInput input).offset_bit2 =
      Expression.eval env input.offset_bit := rfl

omit [Fact (2 ^ 25 < p)] in
private theorem storeWordAddress_mem
    (input : Var StoreWordChip.Inputs (ZMod p)) (offset : ℕ) :
    ⟨offset, (AddressOperation.circuit (p := p)).toSubcircuit offset
      (storeWordAddressInput input)⟩ ∈
        ((StoreWordChip.main input).operations offset).subcircuits := by
  simp only [StoreWordChip.main, storeWordAddressInput,
    AddressOperation.circuit, circuit_norm, Nat.add_zero]

omit [Fact (2 ^ 25 < p)] in
/-- The four SW read-modify-write equations, projected from the exact folded chip constraints.
This deliberately precedes the chip `Spec`: machine grounding needs these equations to derive the
`store_value` range precondition required by the `MemoryAccess` subcircuit. -/
theorem StoreWordChip.rmwFacts_of_mainConstraints
    (inputVar : Var StoreWordChip.Inputs (ZMod p))
    (input : StoreWordChip.Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p))
    (inputEq : Eval.eval env inputVar = input)
    (constraints : Operations.ConstraintsHold env
      ((StoreWordChip.main inputVar).operations offset)) :
    input.store_value[0] =
        input.memory_access.prev_value[0] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[0]) * (1 - input.offset_bit) ∧
      input.store_value[1] =
        input.memory_access.prev_value[1] +
          (input.adapter.op_a_memory.prev_value[1] -
            input.memory_access.prev_value[1]) * (1 - input.offset_bit) ∧
      input.store_value[2] =
        input.memory_access.prev_value[2] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[2]) * input.offset_bit ∧
      input.store_value[3] =
        input.memory_access.prev_value[3] +
          (input.adapter.op_a_memory.prev_value[1] -
            input.memory_access.prev_value[3]) * input.offset_bit := by
  have raw0 := constraints.1 _ (storeWordRmw0Constraint_mem inputVar offset)
  have raw1 := constraints.1 _ (storeWordRmw1Constraint_mem inputVar offset)
  have raw2 := constraints.1 _ (storeWordRmw2Constraint_mem inputVar offset)
  have raw3 := constraints.1 _ (storeWordRmw3Constraint_mem inputVar offset)
  simp only [eval_sub, Expression.eval, sub_zero] at raw0 raw1 raw2 raw3
  have evalStore :
      Eval.eval env inputVar.store_value = (Eval.eval env inputVar).store_value := by
    rw [ProvableStruct.eval_var_eq_eval]
    rfl
  have hmapSv := evalStore.trans (congrArg StoreWordChip.Inputs.store_value inputEq)
  rw [CircuitType.eval_var_fields] at hmapSv
  have evalPriorWord :
      Eval.eval env inputVar.memory_access.prev_value =
        (Eval.eval env inputVar).memory_access.prev_value := by
    rw [ProvableStruct.eval_var_eq_eval]
    have hMemory :
        (ProvableStruct.eval env inputVar).memory_access =
          Eval.eval env inputVar.memory_access := rfl
    rw [hMemory, ProvableStruct.eval_eq_eval]
    rfl
  have hmapPrior := evalPriorWord.trans (congrArg
    (fun x : StoreWordChip.Inputs (ZMod p) => x.memory_access.prev_value) inputEq)
  rw [CircuitType.eval_var_fields] at hmapPrior
  have evalSourceWord :
      Eval.eval env inputVar.adapter.op_a_memory.prev_value =
        (Eval.eval env inputVar).adapter.op_a_memory.prev_value := by
    rw [ProvableStruct.eval_var_eq_eval]
    have hAdapter :
        (ProvableStruct.eval env inputVar).adapter = Eval.eval env inputVar.adapter := rfl
    rw [hAdapter, ProvableStruct.eval_eq_eval]
    have hMemory :
        (ProvableStruct.eval env inputVar.adapter).op_a_memory =
          Eval.eval env inputVar.adapter.op_a_memory := rfl
    rw [hMemory, ProvableStruct.eval_eq_eval]
    rfl
  have hmapSource := evalSourceWord.trans (congrArg
    (fun x : StoreWordChip.Inputs (ZMod p) => x.adapter.op_a_memory.prev_value) inputEq)
  rw [CircuitType.eval_var_fields] at hmapSource
  have evalSv : ∀ i (hi : i < 4),
      Expression.eval env inputVar.store_value[i] = input.store_value[i] :=
    fun i hi => by rw [← hmapSv]; simp only [Vector.getElem_map]
  have evalPrior : ∀ i (hi : i < 4),
      Expression.eval env inputVar.memory_access.prev_value[i] =
        input.memory_access.prev_value[i] :=
    fun i hi => by rw [← hmapPrior]; simp only [Vector.getElem_map]
  have evalSource : ∀ i (hi : i < 2),
      Expression.eval env inputVar.adapter.op_a_memory.prev_value[i] =
        input.adapter.op_a_memory.prev_value[i] :=
    fun i hi => by rw [← hmapSource]; simp only [Vector.getElem_map]
  have evalOffsetInput := StoreWordChip.evalOffsetBit env inputVar
  have evalOffset := evalOffsetInput.trans (congrArg StoreWordChip.Inputs.offset_bit inputEq)
  simp only [evalSv 0 (by omega), evalSv 1 (by omega), evalSv 2 (by omega),
    evalSv 3 (by omega), evalPrior 0 (by omega), evalPrior 1 (by omega),
    evalPrior 2 (by omega), evalPrior 3 (by omega), evalSource 0 (by omega),
    evalSource 1 (by omega), evalOffset] at raw0 raw1 raw2 raw3
  exact ⟨sub_eq_zero.mp raw0, sub_eq_zero.mp raw1, sub_eq_zero.mp raw2, sub_eq_zero.mp raw3⟩

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem StoreWordChip.storeValue_isU64_of_rmwFacts
    (input : StoreWordChip.Inputs (ZMod p))
    (rmw :
      input.store_value[0] =
          input.memory_access.prev_value[0] +
            (input.adapter.op_a_memory.prev_value[0] -
              input.memory_access.prev_value[0]) * (1 - input.offset_bit) ∧
        input.store_value[1] =
          input.memory_access.prev_value[1] +
            (input.adapter.op_a_memory.prev_value[1] -
              input.memory_access.prev_value[1]) * (1 - input.offset_bit) ∧
        input.store_value[2] =
          input.memory_access.prev_value[2] +
            (input.adapter.op_a_memory.prev_value[0] -
              input.memory_access.prev_value[2]) * input.offset_bit ∧
        input.store_value[3] =
          input.memory_access.prev_value[3] +
            (input.adapter.op_a_memory.prev_value[1] -
              input.memory_access.prev_value[3]) * input.offset_bit)
    (offsetBool : input.offset_bit = 0 ∨ input.offset_bit = 1)
    (prior : Word.isU64 input.memory_access.prev_value)
    (source : Word.isU64 input.adapter.op_a_memory.prev_value) :
    Word.isU64 input.store_value := by
  obtain ⟨rmw0, rmw1, rmw2, rmw3⟩ := rmw
  rcases offsetBool with offsetZero | offsetOne
  · rw [offsetZero] at rmw0 rmw1 rmw2 rmw3
    ring_nf at rmw0 rmw1 rmw2 rmw3
    exact Word.isU64_of_cases
      (rmw0 ▸ source 0) (rmw1 ▸ source 1)
      (rmw2 ▸ prior 2) (rmw3 ▸ prior 3)
  · rw [offsetOne] at rmw0 rmw1 rmw2 rmw3
    ring_nf at rmw0 rmw1 rmw2 rmw3
    exact Word.isU64_of_cases
      (rmw0 ▸ prior 0) (rmw1 ▸ prior 1)
      (rmw2 ▸ source 0) (rmw3 ▸ source 1)

omit [Fact (2 ^ 25 < p)] in
/-- SW's full-cell write word is range-canonical before parent-chip soundness is opened. The proof
uses only the exact row constraints, the retained address selector gate, and the two authenticated
pull words; it therefore closes the otherwise circular `MemoryAccess` push precondition. -/
theorem StoreWordChip.storeValue_isU64_of_constraints
    (env : Environment (ZMod p))
    (constraints :
      ({ circuit := StoreWordChip.circuit (p := p), Assumptions := (StoreWordChip.circuit (p := p)).Assumptions, generation := StoreWordChip.generation } :
        Component (ZMod p)).operations.ConstraintsHold env)
    (prior : Word.isU64
      (({ circuit := StoreWordChip.circuit (p := p), Assumptions := (StoreWordChip.circuit (p := p)).Assumptions, generation := StoreWordChip.generation } :
        Component (ZMod p)).rowInput env).memory_access.prev_value)
    (source : Word.isU64
      (({ circuit := StoreWordChip.circuit (p := p), Assumptions := (StoreWordChip.circuit (p := p)).Assumptions, generation := StoreWordChip.generation } :
        Component (ZMod p)).rowInput env).adapter.op_a_memory.prev_value) :
    Word.isU64
      (({ circuit := StoreWordChip.circuit (p := p), Assumptions := (StoreWordChip.circuit (p := p)).Assumptions, generation := StoreWordChip.generation } :
        Component (ZMod p)).rowInput env).store_value := by
  let input : Var StoreWordChip.Inputs (ZMod p) := varFromOffset StoreWordChip.Inputs 0
  let offset := size StoreWordChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) := storeWordAddressInput input
  let component : Component (ZMod p) := { circuit := StoreWordChip.circuit, Assumptions := (StoreWordChip.circuit).Assumptions, generation := StoreWordChip.generation }
  have rowConstraints : component.rowOperations.ConstraintsHold env :=
    (Component.constraintsHold_iff env).mp constraints
  have mainConstraints :
      ((StoreWordChip.main input).operations offset).ConstraintsHold env := by
    exact rowConstraints
  have addressMem := storeWordAddress_mem input offset
  have addressConstraints := constraintsHold_generalSubcircuit_of_mem env
    ((StoreWordChip.main input).operations offset) AddressOperation.circuit
    addressInput offset addressMem mainConstraints
  have offsetBoolRaw :=
    (AddressOperation.offsetBits_bool_of_constraints
      addressInput offset env addressConstraints).2.2
  have inputEq : Eval.eval env input = component.rowInput env :=
    eval_varFromOffset_valueFromOffset StoreWordChip.Inputs 0 env
  have rmw := StoreWordChip.rmwFacts_of_mainConstraints
    input (component.rowInput env) offset env inputEq mainConstraints
  have evalOffsetInput := StoreWordChip.evalOffsetBit env input
  have offsetEq : Expression.eval env input.offset_bit =
      (component.rowInput env).offset_bit :=
    evalOffsetInput.trans (congrArg StoreWordChip.Inputs.offset_bit inputEq)
  have offsetBool :
      (component.rowInput env).offset_bit = 0 ∨ (component.rowInput env).offset_bit = 1 := by
    rw [storeWordAddressInput_offsetBit2 env input] at offsetBoolRaw
    rw [offsetEq] at offsetBoolRaw
    exact offsetBoolRaw
  exact StoreWordChip.storeValue_isU64_of_rmwFacts
    (component.rowInput env) rmw offsetBool prior source

omit [Fact (2 ^ 25 < p)] in
/-- StoreWord's semantic row writes the low four source bytes into the selected half of the
authenticated RAM cell. The two cases are exactly the AIR's `offset_bit`-selected
read-modify-write equations. -/
theorem storeWordChip_storeFacts
    (input : StoreWordChip.Inputs (ZMod p))
    (cols : StoreWordChip.Columns (ZMod p))
    (data : ProverData (ZMod p))
    (real : (StoreWordChip.rowView input cols).is_real = 1)
    (spec : StoreWordChip.Spec input cols data) :
    ∃ write : Trace.MemWrite (ZMod p),
      (StoreWordChip.rowView input cols).commit = Trace.CommitEffect.store write ∧
      write.InCell (ramCellOfAccess (StoreWordChip.ramAccessView input cols)) ∧
      RamCellUpdate write (ramCellOfAccess (StoreWordChip.ramAccessView input cols))
        (Word.toBitVec64 (StoreWordChip.ramAccessView input cols).priorValue)
        (Word.toBitVec64 (StoreWordChip.ramAccessView input cols).newValue) := by
  let addressInput : AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, input.is_real⟩
  let access := StoreWordChip.ramAccessView input cols
  let write : Trace.MemWrite (ZMod p) :=
    ⟨cols.address_operation.addr_operation.value, input.adapter.op_a_memory.prev_value, 4⟩
  have addressEq :
      access.address = AddressOperation.alignedValue addressInput cols.address_operation := by
    rfl
  have realInput : input.is_real = 1 := by
    simpa only [StoreWordChip.rowView] using real
  have address :
      write.addrNat = (ramCellOfAccess access).baseAddr.toNat + addressOffset addressInput := by
    have raw := rawAddress_eq_ramCellBase_add_offset
      addressInput cols.address_operation access addressEq (spec.1.2.2.2 realInput)
    simpa only [write, Trace.MemWrite.addrNat, address48Nat] using raw
  have priorBound : Word.isU64 input.memory_access.prev_value := (spec.2.1 realInput).2.2.2.2.2.1
  have sourceBound : Word.isU64 input.adapter.op_a_memory.prev_value :=
    ((spec.2.2.1).2.2.2.2.2 realInput).1
  have offsetBool : input.offset_bit = 0 ∨ input.offset_bit = 1 := spec.1.2.2.1
  have storeBound : Word.isU64 input.store_value :=
    StoreWordChip.storeValue_isU64_of_rmwFacts input spec.2.2.2.1
      offsetBool priorBound sourceBound
  obtain ⟨rmw0, rmw1, rmw2, rmw3⟩ := spec.2.2.2.1
  rcases offsetBool with offsetZero | offsetOne
  · have offsetZeroNat : addressOffset addressInput = 0 := by
      simp [addressOffset, addressInput, offsetZero]
    have addressZero :
        write.addrNat = (ramCellOfAccess access).baseAddr.toNat + 0 := by
      simpa only [offsetZeroNat] using address
    rw [offsetZero] at rmw0 rmw1 rmw2 rmw3
    ring_nf at rmw0 rmw1 rmw2 rmw3
    refine ⟨write, rfl, Trace.MemWrite.inCell_of_address_width addressZero rfl (by norm_num), ?_⟩
    apply ramCellUpdate_of_patchedCell addressZero rfl
    symm
    simpa only [access, write, StoreWordChip.ramAccessView] using
      patchedCellBytes_zero_four cols.address_operation.addr_operation.value
        input.memory_access.prev_value input.adapter.op_a_memory.prev_value input.store_value
        priorBound sourceBound storeBound rmw0 rmw1 rmw2 rmw3
  · have offsetFour : addressOffset addressInput = 4 := by
      simp [addressOffset, addressInput, offsetOne, ZMod.val_one]
    have addressFour :
        write.addrNat = (ramCellOfAccess access).baseAddr.toNat + 4 := by
      simpa only [offsetFour] using address
    rw [offsetOne] at rmw0 rmw1 rmw2 rmw3
    ring_nf at rmw0 rmw1 rmw2 rmw3
    refine ⟨write, rfl, Trace.MemWrite.inCell_of_address_width addressFour rfl (by norm_num), ?_⟩
    apply ramCellUpdate_of_patchedCell addressFour rfl
    symm
    simpa only [access, write, StoreWordChip.ramAccessView] using
      patchedCellBytes_four_four cols.address_operation.addr_operation.value
        input.memory_access.prev_value input.adapter.op_a_memory.prev_value input.store_value
        priorBound sourceBound storeBound rmw0 rmw1 rmw2 rmw3

omit [Fact (2 ^ 25 < p)] in
theorem StoreWordChip.ramTimestampContract :
    CircuitRamAccessTimestampContract (p := p) (StoreWordChip.circuit (p := p))
      StoreWordChip.rowView
      (fun input cols => some (StoreWordChip.ramAccessView input cols)) := by
  let input : Var StoreWordChip.Inputs (ZMod p) := varFromOffset StoreWordChip.Inputs 0
  let offset := size StoreWordChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, input.is_real⟩
  let readerInput : Var Readers.MemoryAccess.Inputs (ZMod p) :=
    ⟨input.memory_access, input.state.clk_high,
      input.state.clk_0_16 + input.state.clk_16_24 * 65536,
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[0],
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[1],
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[2],
      input.store_value, input.is_real⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, addressInput, readerInput, StoreWordChip.circuit,
      StoreWordChip.main, Readers.MemoryAccess.circuit, AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    constructor <;>
      simp only [input, readerInput, StoreWordChip.circuit, StoreWordChip.rowView,
        StoreWordChip.ramAccessView, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem StoreWordChip.ramAddressContract :
    CircuitRamAddressContract (p := p) (StoreWordChip.circuit (p := p))
      (fun input cols => some (StoreWordChip.ramAccessView input cols))
      (fun input => input.is_real) := by
  let input : Var StoreWordChip.Inputs (ZMod p) := varFromOffset StoreWordChip.Inputs 0
  let offset := size StoreWordChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, input.is_real⟩
  refine .intro offset addressInput ?_ ?_ ?_
  · simp only [input, offset, addressInput, StoreWordChip.circuit, StoreWordChip.main,
      AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    simp only [input, offset, addressInput, StoreWordChip.circuit,
      StoreWordChip.ramAccessView, AddressOperation.alignedValue,
      AddressOperation.circuit, circuit_norm]
    simp only [FormalCircuitBase.output, circuit_norm]
  · intro env
    simp only [input, addressInput, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem StoreWordChip.immutableItypeTimestampContract :
    CircuitImmutableITypeTimestampContract (p := p) (StoreWordChip.circuit (p := p))
      StoreWordChip.rowView := by
  let input : Var StoreWordChip.Inputs (ZMod p) := varFromOffset StoreWordChip.Inputs 0
  let offset := size StoreWordChip.Inputs
  let readerInput : Var Readers.ITypeReaderImmutable.Inputs (ZMod p) :=
    ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high,
      input.state.clk_0_16 + input.state.clk_16_24 * 65536, input.state.pc, 38⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, readerInput, StoreWordChip.circuit, StoreWordChip.main,
      Readers.ITypeReaderImmutable.circuit, circuit_norm]
  · intro env
    constructor <;>
      simp only [input, readerInput, StoreWordChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView, circuit_norm]

theorem storeWordChip_viewOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    (DecodedInstructionRow.toChipRow
      ⟨storeWordChipDescriptor (p := p), physical⟩ data).view =
      circuitRowViewOf StoreWordChip.circuit StoreWordChip.generation StoreWordChip.rowView
        (Environment.fromArray physical data) := by
  chipViewOfDecoded storeWord

theorem storeWordChip_ramAccessOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    decodedRamAccess ⟨storeWordChipDescriptor (p := p), physical⟩ data =
      circuitRamAccessOf StoreWordChip.circuit StoreWordChip.generation StoreWordChip.ramAccessView
        (Environment.fromArray physical data) := by
  chipRamAccessOfDecoded storeWord

theorem storeWordChip_viewClockBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (guarantees : ({ circuit := StoreWordChip.circuit (p := p), Assumptions := (StoreWordChip.circuit (p := p)).Assumptions, generation := StoreWordChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf StoreWordChip.circuit StoreWordChip.generation StoreWordChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    ViewClockBounds (circuitRowViewOf StoreWordChip.circuit StoreWordChip.generation StoreWordChip.rowView
      (Environment.fromArray physical data)) := by
  chipViewClockBoundsEnv storeWord

theorem storeWordChip_timestampBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := StoreWordChip.circuit (p := p), Assumptions := (StoreWordChip.circuit (p := p)).Assumptions, generation := StoreWordChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (guarantees : ({ circuit := StoreWordChip.circuit (p := p), Assumptions := (StoreWordChip.circuit (p := p)).Assumptions, generation := StoreWordChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf StoreWordChip.circuit StoreWordChip.generation StoreWordChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    ImmutableRamTimestampBounds
      (circuitRowViewOf StoreWordChip.circuit StoreWordChip.generation StoreWordChip.rowView
        (Environment.fromArray physical data))
      (circuitRamAccessOf StoreWordChip.circuit StoreWordChip.generation StoreWordChip.ramAccessView
        (Environment.fromArray physical data)) := by
  rw [circuitRowViewOf_eq] at real ⊢
  rw [circuitRamAccessOf_eq]
  exact immutableRamTimestampBounds_of_contracts StoreWordChip.circuit StoreWordChip.generation
    StoreWordChip.rowView StoreWordChip.ramAccessView StoreWordChip.ramTimestampContract
    StoreWordChip.immutableItypeTimestampContract data physical constraints guarantees real

omit [Fact (2 ^ 25 < p)] in
theorem storeWordChip_isRam_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := StoreWordChip.circuit (p := p), Assumptions := (StoreWordChip.circuit (p := p)).Assumptions, generation := StoreWordChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf StoreWordChip.circuit StoreWordChip.generation StoreWordChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    RamAccessIsRam
      (circuitRamAccessOf StoreWordChip.circuit StoreWordChip.generation StoreWordChip.ramAccessView
        (Environment.fromArray physical data)) := by
  chipIsRamEnv storeWord (fun input => input.is_real)

theorem storeWordChip_viewClockBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeWordChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  chipViewClockBounds storeWord

theorem storeWordChip_timestampBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeWordChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ImmutableRamTimestampBounds (decoded.toChipRow data).view
      (decodedRamAccess decoded data) := by
  chipTimestampBounds storeWord

theorem storeWordChip_isRam
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeWordChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    RamAccessIsRam (decodedRamAccess decoded data) := by
  chipIsRam storeWord

omit [Fact (2 ^ 25 < p)] in
/-- StoreWord's public exposed Memory list evaluates to the immutable RAM/I-type layout. -/
theorem storeWordChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    ({ circuit := StoreWordChip.circuit (p := p), Assumptions := (StoreWordChip.circuit (p := p)).Assumptions, generation := StoreWordChip.generation } : Component (ZMod p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (immutableRamMemoryInteractions
        (StoreWordChip.rowView
          (Eval.eval env (varFromOffset (F := ZMod p) StoreWordChip.Inputs 0))
          (Eval.eval env ((StoreWordChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) StoreWordChip.Inputs 0)
            (size StoreWordChip.Inputs))))
        (StoreWordChip.ramAccessView
          (Eval.eval env (varFromOffset (F := ZMod p) StoreWordChip.Inputs 0))
          (Eval.eval env ((StoreWordChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) StoreWordChip.Inputs 0)
            (size StoreWordChip.Inputs))))).map TypedInteraction.raw := by
  chipMemoryValues p storeWord immutableRamMemoryInteractions
  simp only [ramPriorMessage, ramPushMessage, rtypePriorMessage, rtypeReadBackMessage,
    StoreWordChip.rowView, StoreWordChip.ramAccessView, AddressOperation.alignedValue,
    Circuits.Types.ITypeReader.toAdapterView, StoreWordChip.circuit, circuit_norm]
  simp only [FormalCircuitBase.output, circuit_norm]

theorem storeWordChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeWordChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      immutableRamMemoryInteractions (decoded.toChipRow data).view
        (decodedRamAccess decoded data) := by
  chipTypedMemoryInteractions p storeWord immutableRamMemoryInteractions

/-- StoreWord instantiates the authenticated immutable RAM/I-type interaction shape. -/
noncomputable def storeWordChip_immutableRamMemoryInteractionShape :
    ImmutableRamMemoryInteractionShape (storeWordChipDescriptor (p := p)) where
  access := decodedRamAccess
  access_eq := by
    chipShapeAccessEq
  interactions := storeWordChip_typedMemoryInteractions_eq

end

variable [Fact (2 ^ 25 < p)]

private theorem storeWordChip_storeMemoryGroundingData_of_eq
    (chip : SupportedChip p) (shape : ImmutableRamMemoryInteractionShape chip)
    (chipEq : chip = storeWordChipDescriptor (p := p))
    (shapeEq : HEq shape
      (storeWordChip_immutableRamMemoryInteractionShape (p := p))) :
    StoreMemoryChipGroundingData chip shape := by
  subst chip
  cases shapeEq
  constructor
  · exact rfl
  · exact storeWordChip_viewClockBounds
  · exact storeWordChip_timestampBounds
  · exact storeWordChip_isRam
  · chip_field_rfl storeWordChipDescriptor (p := p)
  · chip_field_rfl storeWordChipDescriptor (p := p)
  · intro decoded data hchip real spec
    chip_subst storeWordChipDescriptor (p := p)
    let env := Environment.fromArray physical data
    let input := circuitRowInputOf (p := p) StoreWordChip.circuit StoreWordChip.generation env
    let cols := circuitRowOutputOf (p := p) StoreWordChip.circuit StoreWordChip.generation env
    have decodedSpec :
        ((storeWordChipDescriptor (p := p)).decodeRow data physical).chipSpec data :=
      spec
    have concreteSpec : StoreWordChip.Spec input cols data := by
      simpa only [input, cols, env] using
        storeWordSpec_of_decoded data physical decodedSpec
    have concreteReal : (StoreWordChip.rowView input cols).is_real = 1 := by
      simpa only [storeWordChip_viewOf_decoded, circuitRowViewOf_eq_typed,
        input, cols, env] using real
    have facts := storeWordChip_storeFacts input cols data concreteReal concreteSpec
    simpa only [storeWordChip_immutableRamMemoryInteractionShape,
      storeWordChip_viewOf_decoded, storeWordChip_ramAccessOf_decoded,
      circuitRowViewOf_eq_typed, circuitRamAccessOf_eq_typed, input, cols, env] using facts
  · intro proverData decoded hchip staticInputs real program decode memory
    have pulled := immutableRamPulledWords_isU64_of_shape
      storeWordChip_immutableRamMemoryInteractionShape decoded proverData hchip real memory
    have rowConstraints := staticInputs.constraints
    chip_subst storeWordChipDescriptor (p := p)
    chip_base_immediate storeWordChip_viewOf_decoded, StoreWordChip.circuit,
      StoreWordChip.rowView
    have prior : Word.isU64
        (circuitRowInputOf StoreWordChip.circuit StoreWordChip.generation env).memory_access.prev_value := by
      have priorAccess : Word.isU64
          (circuitRamAccessOf StoreWordChip.circuit StoreWordChip.generation
            StoreWordChip.ramAccessView env).priorValue := by
        simpa only [storeWordChip_immutableRamMemoryInteractionShape,
          storeWordChip_ramAccessOf_decoded, env] using pulled.1
      rw [circuitRamAccessOf_eq_typed] at priorAccess
      simpa only [StoreWordChip.ramAccessView] using priorAccess
    have source : Word.isU64
        (circuitRowInputOf StoreWordChip.circuit StoreWordChip.generation env).adapter.op_a_memory.prev_value := by
      have sourceView : Word.isU64
          ((circuitRowViewOf StoreWordChip.circuit StoreWordChip.generation
            StoreWordChip.rowView env).adapter.op_a_memory.prev_value) := by
        simpa only [storeWordChip_viewOf_decoded, env] using pulled.2.1
      rw [circuitRowViewOf_eq_typed] at sourceView
      simpa only [StoreWordChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView] using sourceView
    rw [storeWordChipDescriptor_table] at rowConstraints
    have priorPhysical : Word.isU64
        (({ circuit := StoreWordChip.circuit (p := p), Assumptions := (StoreWordChip.circuit (p := p)).Assumptions, generation := StoreWordChip.generation } :
          Component (ZMod p)).rowInput env).memory_access.prev_value := by
      rw [← circuitRowInputOf_eq_component]
      exact prior
    have sourcePhysical : Word.isU64
        (({ circuit := StoreWordChip.circuit (p := p), Assumptions := (StoreWordChip.circuit (p := p)).Assumptions, generation := StoreWordChip.generation } :
          Component (ZMod p)).rowInput env).adapter.op_a_memory.prev_value := by
      rw [← circuitRowInputOf_eq_component]
      exact source
    have storeValuePhysical : Word.isU64
        (({ circuit := StoreWordChip.circuit (p := p), Assumptions := (StoreWordChip.circuit (p := p)).Assumptions, generation := StoreWordChip.generation } :
          Component (ZMod p)).rowInput env).store_value :=
      StoreWordChip.storeValue_isU64_of_constraints
        env rowConstraints priorPhysical sourcePhysical
    have storeValue : Word.isU64
        (circuitRowInputOf StoreWordChip.circuit StoreWordChip.generation env).store_value := by
      rw [circuitRowInputOf_eq_component]
      exact storeValuePhysical
    have assumptions :=
      storeWordAssumptions_env env proverData base immediate' storeValue
    exact (storeWordChipDescriptor_assumptions_iff env).mpr assumptions
  · exact storeWordChipDescriptor_rdGuard
  · intro proverData decoded hchip staticInputs real guard program decode
      openInputs state operands sourceA pulls
    have programSpec := staticInputs.programRowSpec real
    chip_subst storeWordChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input := circuitRowInputOf (p := p) StoreWordChip.circuit StoreWordChip.generation env
    let cols := circuitRowOutputOf (p := p) StoreWordChip.circuit StoreWordChip.generation env
    have concreteAssumptions : StoreWordChip.Assumptions input proverData :=
      (storeWordChipDescriptor_assumptions_iff env).mp openInputs.assumptions
    obtain ⟨baseBound, immediateBound, _storeBound⟩ := concreteAssumptions
    have pcBound : input.state.pc[0].val < 2 ^ 16 := by
      have bound := programSpec.2.1
      change
        ((DecodedInstructionRow.mk storeWordChipDescriptor physical).toChipRow
          proverData).view.state.pc[0].val < 2 ^ 16 at bound
      rw [storeWordChip_viewOf_decoded, circuitRowViewOf_eq_typed] at bound
      simpa only [input, cols, StoreWordChip.rowView] using bound
    have sourceAInput :
        ∀ idx : BitVec 5, (idx.toNat : ZMod p) = input.adapter.op_a →
          state.get_reg? idx =
            some (Word.toBitVec64 input.adapter.op_a_memory.prev_value) := by
      unfold SourceAValueBound at sourceA
      rw [storeWordChip_viewOf_decoded, circuitRowViewOf_eq_typed] at sourceA
      simpa only [input, cols, StoreWordChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView] using sourceA
    refine storeWordAdvanceReady_of_decoded proverData physical program state ?_
    change StoreWordChip.AdvanceReady input cols program state
    exact ⟨sourceAInput, baseBound, immediateBound, pcBound⟩

/-- StoreWord's residue for the shared genuine-store constructor. -/
theorem storeWordChip_storeMemoryGroundingData :
    StoreMemoryChipGroundingData
      (storeWordChipDescriptor (p := p))
      storeWordChip_immutableRamMemoryInteractionShape :=
  storeWordChip_storeMemoryGroundingData_of_eq
    storeWordChipDescriptor storeWordChip_immutableRamMemoryInteractionShape rfl (HEq.rfl)

/-- **The StoreWord bundle instance**, assembled by the shared store constructor. -/
theorem storeWordChip_groundingContracts :
    ChipGroundingContracts (storeWordChipDescriptor (p := p)) :=
  storeWordChip_storeMemoryGroundingData.toContracts

end SP1Clean.Soundness
