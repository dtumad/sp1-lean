import ToClean.Gadgets.Equality
import SP1Clean.Machine.Grounding.Contracts

/-! # StoreHalf instruction grounding -/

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

/-- The StoreHalf descriptor in the supported Core registry. -/
def storeHalfChipDescriptor : SupportedChip p :=
  ⟨.storeHalf, StoreHalfChip.kind, StoreHalfChip.circuit, StoreHalfChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
theorem storeHalfChipDescriptor_table :
    (storeHalfChipDescriptor (p := p)).table =
      ({ circuit := StoreHalfChip.circuit (p := p), Assumptions := (StoreHalfChip.circuit (p := p)).Assumptions, generation := StoreHalfChip.generation } : Component (ZMod p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeHalfChipDescriptor_view (input : StoreHalfChip.Inputs (ZMod p))
    (output : StoreHalfChip.Columns (ZMod p)) :
    (storeHalfChipDescriptor (p := p)).kind.view input output =
      StoreHalfChip.rowView input output := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeHalfChipDescriptor_ramAccess (input : StoreHalfChip.Inputs (ZMod p))
    (output : StoreHalfChip.Columns (ZMod p)) :
    (storeHalfChipDescriptor (p := p)).kind.ramAccess input output =
      some (StoreHalfChip.ramAccessView input output) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeHalfChipDescriptor_rdGuard :
    (storeHalfChipDescriptor (p := p)).rdGuard = .any := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeHalfChipDescriptor_assumptions_iff
    (env : Environment (ZMod p)) :
    (storeHalfChipDescriptor (p := p)).table.CircuitAssumptions env ↔
      StoreHalfChip.Assumptions
        (circuitRowInputOf StoreHalfChip.circuit StoreHalfChip.generation env) env.data := by
  chipAssumptionsIff storeHalf

omit [Fact (2 ^ 25 < p)] in
theorem storeHalfAssumptions_env
    (env : Environment (ZMod p)) (data : ProverData (ZMod p))
    (base : Word.isU64
      ((circuitRowViewOf StoreHalfChip.circuit StoreHalfChip.generation
        StoreHalfChip.rowView env).adapter.op_b_memory.prev_value))
    (immediate : Word.isU64
      (circuitRowViewOf StoreHalfChip.circuit StoreHalfChip.generation StoreHalfChip.rowView env).adapter.op_c)
    (storeValue : Word.isU64
      (circuitRowInputOf StoreHalfChip.circuit StoreHalfChip.generation env).store_value) :
    StoreHalfChip.Assumptions
      (circuitRowInputOf StoreHalfChip.circuit StoreHalfChip.generation env) data := by
  rw [circuitRowViewOf_eq_typed] at base immediate
  unfold StoreHalfChip.Assumptions
  refine ⟨?_, ?_, fun _ => storeValue⟩
  · simpa only [StoreHalfChip.Inputs.op_b_val, StoreHalfChip.rowView,
      Circuits.Types.ITypeReader.toAdapterView] using base
  · simpa only [StoreHalfChip.Inputs.op_c_imm, StoreHalfChip.rowView,
      Circuits.Types.ITypeReader.toAdapterView] using immediate

theorem storeHalfSpec_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (h : ((storeHalfChipDescriptor (p := p)).decodeRow data physical).chipSpec data) :
    StoreHalfChip.Spec
      (circuitRowInputOf StoreHalfChip.circuit StoreHalfChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf StoreHalfChip.circuit StoreHalfChip.generation
        (Environment.fromArray physical data))
      data := by
  unfold storeHalfChipDescriptor at h
  exact chipSpec_of_literalDescriptor StoreHalfChip.kind StoreHalfChip.circuit StoreHalfChip.generation
    rfl .storeHalf data physical h

theorem storeHalfAdvanceReady_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (program : GuestProgram) (state : SailState)
    (h : StoreHalfChip.AdvanceReady
      (circuitRowInputOf StoreHalfChip.circuit StoreHalfChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf StoreHalfChip.circuit StoreHalfChip.generation
        (Environment.fromArray physical data))
      program state) :
    ((storeHalfChipDescriptor (p := p)).decodeRow data physical).kind.advanceReady
      ((storeHalfChipDescriptor (p := p)).decodeRow data physical).inputs
      ((storeHalfChipDescriptor (p := p)).decodeRow data physical).cols
      program state := by
  unfold storeHalfChipDescriptor
  apply advanceReady_of_literalDescriptor StoreHalfChip.kind StoreHalfChip.circuit StoreHalfChip.generation
    rfl .storeHalf data physical program state
  exact h

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- The two SH selector bits identify one 16-bit cell limb, and the four read-modify-write
equations replace exactly that limb with rs2's low limb. -/
theorem StoreHalfChip.mergeFacts
    (input : StoreHalfChip.Inputs (ZMod p))
    (rmw :
      input.store_value[0] = input.memory_access.prev_value[0]
          + (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[0])
            * (1 - input.offset_bit[0]) * (1 - input.offset_bit[1]) ∧
      input.store_value[1] = input.memory_access.prev_value[1]
          + (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[1])
            * input.offset_bit[0] * (1 - input.offset_bit[1]) ∧
      input.store_value[2] = input.memory_access.prev_value[2]
          + (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[2])
            * (1 - input.offset_bit[0]) * input.offset_bit[1] ∧
      input.store_value[3] = input.memory_access.prev_value[3]
          + (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[3])
            * input.offset_bit[0] * input.offset_bit[1])
    (bit0 : input.offset_bit[0] = 0 ∨ input.offset_bit[0] = 1)
    (bit1 : input.offset_bit[1] = 0 ∨ input.offset_bit[1] = 1) :
    ∃ selected : Fin 4,
      addressOffset
          ⟨input.op_b_val, input.op_c_imm, 0,
            input.offset_bit[0], input.offset_bit[1], input.is_real⟩ =
        2 * selected.val ∧
      ∀ i : Fin 4,
        input.store_value[i] =
          if i = selected then input.adapter.op_a_memory.prev_value[0]
          else input.memory_access.prev_value[i] := by
  obtain ⟨rmw0, rmw1, rmw2, rmw3⟩ := rmw
  rcases bit0 with bit0Zero | bit0One <;>
    rcases bit1 with bit1Zero | bit1One
  · refine ⟨0, ?_, ?_⟩
    · simp [addressOffset, bit0Zero, bit1Zero]
    · intro i
      fin_cases i <;> simp
      all_goals
        rw [bit0Zero, bit1Zero] at rmw0 rmw1 rmw2 rmw3
        ring_nf at rmw0 rmw1 rmw2 rmw3
        assumption
  · refine ⟨2, ?_, ?_⟩
    · simp [addressOffset, bit0Zero, bit1One, ZMod.val_one]
    · intro i
      fin_cases i <;> simp
      all_goals
        rw [bit0Zero, bit1One] at rmw0 rmw1 rmw2 rmw3
        ring_nf at rmw0 rmw1 rmw2 rmw3
        assumption
  · refine ⟨1, ?_, ?_⟩
    · simp [addressOffset, bit0One, bit1Zero, ZMod.val_one]
    · intro i
      fin_cases i <;> simp
      all_goals
        rw [bit0One, bit1Zero] at rmw0 rmw1 rmw2 rmw3
        ring_nf at rmw0 rmw1 rmw2 rmw3
        assumption
  · refine ⟨3, ?_, ?_⟩
    · simp [addressOffset, bit0One, bit1One, ZMod.val_one]
    · intro i
      fin_cases i <;> simp
      all_goals
        rw [bit0One, bit1One] at rmw0 rmw1 rmw2 rmw3
        ring_nf at rmw0 rmw1 rmw2 rmw3
        assumption

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem StoreHalfChip.storeValue_isU64_of_mergeFacts
    (input : StoreHalfChip.Inputs (ZMod p))
    (selected : Fin 4)
    (merged : ∀ i : Fin 4,
      input.store_value[i] =
        if i = selected then input.adapter.op_a_memory.prev_value[0]
        else input.memory_access.prev_value[i])
    (prior : Word.isU64 input.memory_access.prev_value)
    (source : Word.isU64 input.adapter.op_a_memory.prev_value) :
    Word.isU64 input.store_value := by
  intro i
  rw [merged i]
  split
  · exact source 0
  · exact prior i

omit [Fact (2 ^ 25 < p)] in
private theorem storeHalfRmw0Constraint_mem
    (input : Var StoreHalfChip.Inputs (ZMod p)) (offset : ℕ) :
    input.store_value[0] -
        (input.memory_access.prev_value[0] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[0])
            * ((1 : Expression (ZMod p)) - input.offset_bit[0])
            * ((1 : Expression (ZMod p)) - input.offset_bit[1])) - 0 ∈
      ((StoreHalfChip.main input).operations offset).constraints := by
  simp only [StoreHalfChip.main, circuit_norm]
  iterate 4 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      (input.store_value[0] -
        (input.memory_access.prev_value[0] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[0])
            * ((1 : Expression (ZMod p)) - input.offset_bit[0])
            * ((1 : Expression (ZMod p)) - input.offset_bit[1])))
      0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeHalfRmw1Constraint_mem
    (input : Var StoreHalfChip.Inputs (ZMod p)) (offset : ℕ) :
    input.store_value[1] -
        (input.memory_access.prev_value[1] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[1])
            * input.offset_bit[0]
            * ((1 : Expression (ZMod p)) - input.offset_bit[1])) - 0 ∈
      ((StoreHalfChip.main input).operations offset).constraints := by
  simp only [StoreHalfChip.main, circuit_norm]
  iterate 5 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      (input.store_value[1] -
        (input.memory_access.prev_value[1] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[1])
            * input.offset_bit[0]
            * ((1 : Expression (ZMod p)) - input.offset_bit[1])))
      0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeHalfRmw2Constraint_mem
    (input : Var StoreHalfChip.Inputs (ZMod p)) (offset : ℕ) :
    input.store_value[2] -
        (input.memory_access.prev_value[2] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[2])
            * ((1 : Expression (ZMod p)) - input.offset_bit[0])
            * input.offset_bit[1]) - 0 ∈
      ((StoreHalfChip.main input).operations offset).constraints := by
  simp only [StoreHalfChip.main, circuit_norm]
  iterate 6 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      (input.store_value[2] -
        (input.memory_access.prev_value[2] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[2])
            * ((1 : Expression (ZMod p)) - input.offset_bit[0])
            * input.offset_bit[1]))
      0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeHalfRmw3Constraint_mem
    (input : Var StoreHalfChip.Inputs (ZMod p)) (offset : ℕ) :
    input.store_value[3] -
        (input.memory_access.prev_value[3] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[3])
            * input.offset_bit[0] * input.offset_bit[1]) - 0 ∈
      ((StoreHalfChip.main input).operations offset).constraints := by
  simp only [StoreHalfChip.main, circuit_norm]
  iterate 7 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      (input.store_value[3] -
        (input.memory_access.prev_value[3] +
          (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[3])
            * input.offset_bit[0] * input.offset_bit[1]))
      0 _

omit [Fact (2 ^ 25 < p)] in
/-- The four SH read-modify-write equations projected from the exact folded chip constraints. -/
theorem StoreHalfChip.rmwFacts_of_mainConstraints
    (inputVar : Var StoreHalfChip.Inputs (ZMod p))
    (input : StoreHalfChip.Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p))
    (inputEq : Eval.eval env inputVar = input)
    (constraints : Operations.ConstraintsHold env
      ((StoreHalfChip.main inputVar).operations offset)) :
    input.store_value[0] = input.memory_access.prev_value[0]
          + (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[0])
            * (1 - input.offset_bit[0]) * (1 - input.offset_bit[1]) ∧
      input.store_value[1] = input.memory_access.prev_value[1]
          + (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[1])
            * input.offset_bit[0] * (1 - input.offset_bit[1]) ∧
      input.store_value[2] = input.memory_access.prev_value[2]
          + (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[2])
            * (1 - input.offset_bit[0]) * input.offset_bit[1] ∧
      input.store_value[3] = input.memory_access.prev_value[3]
          + (input.adapter.op_a_memory.prev_value[0] -
            input.memory_access.prev_value[3])
            * input.offset_bit[0] * input.offset_bit[1] := by
  have raw0 := constraints.1 _ (storeHalfRmw0Constraint_mem inputVar offset)
  have raw1 := constraints.1 _ (storeHalfRmw1Constraint_mem inputVar offset)
  have raw2 := constraints.1 _ (storeHalfRmw2Constraint_mem inputVar offset)
  have raw3 := constraints.1 _ (storeHalfRmw3Constraint_mem inputVar offset)
  simp only [eval_sub, Expression.eval, sub_zero] at raw0 raw1 raw2 raw3
  have evalStore :
      Eval.eval env inputVar.store_value = (Eval.eval env inputVar).store_value := by
    rw [ProvableStruct.eval_var_eq_eval]
    rfl
  have hmapStore := evalStore.trans (congrArg StoreHalfChip.Inputs.store_value inputEq)
  rw [CircuitType.eval_var_fields] at hmapStore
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
    (fun x : StoreHalfChip.Inputs (ZMod p) => x.memory_access.prev_value) inputEq)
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
    (fun x : StoreHalfChip.Inputs (ZMod p) => x.adapter.op_a_memory.prev_value) inputEq)
  rw [CircuitType.eval_var_fields] at hmapSource
  have evalOffsetWord :
      Eval.eval env inputVar.offset_bit = (Eval.eval env inputVar).offset_bit := by
    rw [ProvableStruct.eval_var_eq_eval]
    rfl
  have hmapOffset := evalOffsetWord.trans (congrArg StoreHalfChip.Inputs.offset_bit inputEq)
  rw [CircuitType.eval_var_fields] at hmapOffset
  have evalStoreAt : ∀ i (hi : i < 4),
      Expression.eval env inputVar.store_value[i] = input.store_value[i] :=
    fun i hi => by rw [← hmapStore]; simp only [Vector.getElem_map]
  have evalPrior : ∀ i (hi : i < 4),
      Expression.eval env inputVar.memory_access.prev_value[i] =
        input.memory_access.prev_value[i] :=
    fun i hi => by rw [← hmapPrior]; simp only [Vector.getElem_map]
  have evalSource :
      Expression.eval env inputVar.adapter.op_a_memory.prev_value[0] =
        input.adapter.op_a_memory.prev_value[0] := by
    rw [← hmapSource]
    simp only [Vector.getElem_map]
  have evalOffset : ∀ i (hi : i < 2),
      Expression.eval env inputVar.offset_bit[i] = input.offset_bit[i] :=
    fun i hi => by rw [← hmapOffset]; simp only [Vector.getElem_map]
  simp only [evalStoreAt 0 (by omega), evalStoreAt 1 (by omega),
    evalStoreAt 2 (by omega), evalStoreAt 3 (by omega),
    evalPrior 0 (by omega), evalPrior 1 (by omega),
    evalPrior 2 (by omega), evalPrior 3 (by omega), evalSource,
    evalOffset 0 (by omega), evalOffset 1 (by omega)] at raw0 raw1 raw2 raw3
  exact ⟨sub_eq_zero.mp (by simpa using raw0),
    sub_eq_zero.mp (by simpa using raw1),
    sub_eq_zero.mp (by simpa using raw2),
    sub_eq_zero.mp raw3⟩

private def storeHalfAddressInput
    (input : StoreHalfChip.Inputs (Expression (ZMod p))) :
    AddressOperation.Inputs (Expression (ZMod p)) :=
  ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0], input.offset_bit[1],
    input.is_real⟩

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem storeHalfAddressInput_offsetBit1
    (env : Environment (ZMod p))
    (input : StoreHalfChip.Inputs (Expression (ZMod p))) :
    Expression.eval env (storeHalfAddressInput input).offset_bit1 =
      Expression.eval env input.offset_bit[0] := rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem storeHalfAddressInput_offsetBit2
    (env : Environment (ZMod p))
    (input : StoreHalfChip.Inputs (Expression (ZMod p))) :
    Expression.eval env (storeHalfAddressInput input).offset_bit2 =
      Expression.eval env input.offset_bit[1] := rfl

omit [Fact (2 ^ 25 < p)] in
private theorem storeHalfAddress_mem
    (input : Var StoreHalfChip.Inputs (ZMod p)) (offset : ℕ) :
    ⟨offset, (AddressOperation.circuit (p := p)).toSubcircuit offset
      (storeHalfAddressInput input)⟩ ∈
        ((StoreHalfChip.main input).operations offset).subcircuits := by
  simp only [StoreHalfChip.main, storeHalfAddressInput,
    AddressOperation.circuit, circuit_norm, Nat.add_zero]

omit [Fact (2 ^ 25 < p)] in
/-- SH's full-cell write word is range-canonical before parent-chip soundness is opened. -/
theorem StoreHalfChip.storeValue_isU64_of_constraints
    (env : Environment (ZMod p))
    (constraints :
      ({ circuit := StoreHalfChip.circuit (p := p), Assumptions := (StoreHalfChip.circuit (p := p)).Assumptions, generation := StoreHalfChip.generation } :
        Component (ZMod p)).operations.ConstraintsHold env)
    (prior : Word.isU64
      (({ circuit := StoreHalfChip.circuit (p := p), Assumptions := (StoreHalfChip.circuit (p := p)).Assumptions, generation := StoreHalfChip.generation } :
        Component (ZMod p)).rowInput env).memory_access.prev_value)
    (source : Word.isU64
      (({ circuit := StoreHalfChip.circuit (p := p), Assumptions := (StoreHalfChip.circuit (p := p)).Assumptions, generation := StoreHalfChip.generation } :
        Component (ZMod p)).rowInput env).adapter.op_a_memory.prev_value) :
    Word.isU64
      (({ circuit := StoreHalfChip.circuit (p := p), Assumptions := (StoreHalfChip.circuit (p := p)).Assumptions, generation := StoreHalfChip.generation } :
        Component (ZMod p)).rowInput env).store_value := by
  let input : Var StoreHalfChip.Inputs (ZMod p) := varFromOffset StoreHalfChip.Inputs 0
  let offset := size StoreHalfChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) := storeHalfAddressInput input
  let component : Component (ZMod p) := { circuit := StoreHalfChip.circuit, Assumptions := (StoreHalfChip.circuit).Assumptions, generation := StoreHalfChip.generation }
  have rowConstraints : component.rowOperations.ConstraintsHold env :=
    (Component.constraintsHold_iff env).mp constraints
  have mainConstraints :
      ((StoreHalfChip.main input).operations offset).ConstraintsHold env := by
    exact rowConstraints
  have addressConstraints := constraintsHold_generalSubcircuit_of_mem env
    ((StoreHalfChip.main input).operations offset) AddressOperation.circuit
    addressInput offset (storeHalfAddress_mem input offset) mainConstraints
  have offsetBools :=
    AddressOperation.offsetBits_bool_of_constraints addressInput offset env addressConstraints
  have inputEq : Eval.eval env input = component.rowInput env :=
    eval_varFromOffset_valueFromOffset StoreHalfChip.Inputs 0 env
  have rmw := StoreHalfChip.rmwFacts_of_mainConstraints
    input (component.rowInput env) offset env inputEq mainConstraints
  have evalOffsetWord :
      Eval.eval env input.offset_bit = (Eval.eval env input).offset_bit := by
    rw [ProvableStruct.eval_var_eq_eval]
    rfl
  have hmapOffset := evalOffsetWord.trans (congrArg StoreHalfChip.Inputs.offset_bit inputEq)
  rw [CircuitType.eval_var_fields] at hmapOffset
  have evalOffset : ∀ i (hi : i < 2),
      Expression.eval env input.offset_bit[i] = (component.rowInput env).offset_bit[i] :=
    fun i hi => by rw [← hmapOffset]; simp only [Vector.getElem_map]
  have bit0 :
      (component.rowInput env).offset_bit[0] = 0 ∨
        (component.rowInput env).offset_bit[0] = 1 := by
    have raw := offsetBools.2.1
    rw [storeHalfAddressInput_offsetBit1 env input, evalOffset 0 (by omega)] at raw
    exact raw
  have bit1 :
      (component.rowInput env).offset_bit[1] = 0 ∨
        (component.rowInput env).offset_bit[1] = 1 := by
    have raw := offsetBools.2.2
    rw [storeHalfAddressInput_offsetBit2 env input, evalOffset 1 (by omega)] at raw
    exact raw
  obtain ⟨selected, _offset, merged⟩ :=
    StoreHalfChip.mergeFacts (component.rowInput env) rmw bit0 bit1
  exact StoreHalfChip.storeValue_isU64_of_mergeFacts
    (component.rowInput env) selected merged prior source

omit [Fact (2 ^ 25 < p)] in
/-- StoreHalf's semantic row writes rs2's low two bytes into the selector-chosen halfword of the
authenticated RAM cell. -/
theorem storeHalfChip_storeFacts
    (input : StoreHalfChip.Inputs (ZMod p))
    (cols : StoreHalfChip.Columns (ZMod p))
    (data : ProverData (ZMod p))
    (real : (StoreHalfChip.rowView input cols).is_real = 1)
    (spec : StoreHalfChip.Spec input cols data) :
    ∃ write : Trace.MemWrite (ZMod p),
      (StoreHalfChip.rowView input cols).commit = Trace.CommitEffect.store write ∧
      write.InCell (ramCellOfAccess (StoreHalfChip.ramAccessView input cols)) ∧
      RamCellUpdate write (ramCellOfAccess (StoreHalfChip.ramAccessView input cols))
        (Word.toBitVec64 (StoreHalfChip.ramAccessView input cols).priorValue)
        (Word.toBitVec64 (StoreHalfChip.ramAccessView input cols).newValue) := by
  let addressInput : AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0], input.offset_bit[1], input.is_real⟩
  let access := StoreHalfChip.ramAccessView input cols
  let write : Trace.MemWrite (ZMod p) :=
    ⟨cols.address_operation.addr_operation.value, input.adapter.op_a_memory.prev_value, 2⟩
  have addressEq :
      access.address = AddressOperation.alignedValue addressInput cols.address_operation := by
    rfl
  have realInput : input.is_real = 1 := by
    simpa only [StoreHalfChip.rowView] using real
  have address :
      write.addrNat = (ramCellOfAccess access).baseAddr.toNat + addressOffset addressInput := by
    have raw := rawAddress_eq_ramCellBase_add_offset
      addressInput cols.address_operation access addressEq (spec.1.2.2.2 realInput)
    simpa only [write, Trace.MemWrite.addrNat, address48Nat] using raw
  have priorBound : Word.isU64 input.memory_access.prev_value := (spec.2.1 realInput).2.2.2.2.2.1
  have sourceBound : Word.isU64 input.adapter.op_a_memory.prev_value :=
    ((spec.2.2.1).2.2.2.2.2 realInput).1
  have bit0 : input.offset_bit[0] = 0 ∨ input.offset_bit[0] = 1 := spec.1.2.1
  have bit1 : input.offset_bit[1] = 0 ∨ input.offset_bit[1] = 1 := spec.1.2.2.1
  obtain ⟨selected, offsetEq, merged⟩ := StoreHalfChip.mergeFacts input spec.2.2.2.1 bit0 bit1
  have storeBound : Word.isU64 input.store_value :=
    StoreHalfChip.storeValue_isU64_of_mergeFacts input selected merged priorBound sourceBound
  have offsetEq' : addressOffset addressInput = 2 * selected.val := by
    simpa only [addressInput] using offsetEq
  have addressSelected :
      write.addrNat = (ramCellOfAccess access).baseAddr.toNat + 2 * selected.val := by
    simpa only [offsetEq'] using address
  refine ⟨write, rfl,
    Trace.MemWrite.inCell_of_address_width
      (offset := 2 * selected.val) (width := 2) addressSelected rfl (by
      have := selected.isLt
      omega), ?_⟩
  apply ramCellUpdate_of_patchedCell (offset := 2 * selected.val) (width := 2) addressSelected rfl
  symm
  simpa only [access, write, StoreHalfChip.ramAccessView] using
    patchedCellBytes_two cols.address_operation.addr_operation.value
      input.memory_access.prev_value input.adapter.op_a_memory.prev_value input.store_value
      selected priorBound sourceBound storeBound merged

omit [Fact (2 ^ 25 < p)] in
theorem StoreHalfChip.ramTimestampContract :
    CircuitRamAccessTimestampContract (p := p) (StoreHalfChip.circuit (p := p))
      StoreHalfChip.rowView
      (fun input cols => some (StoreHalfChip.ramAccessView input cols)) := by
  let input : Var StoreHalfChip.Inputs (ZMod p) := varFromOffset StoreHalfChip.Inputs 0
  let offset := size StoreHalfChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0], input.offset_bit[1], input.is_real⟩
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
  · simp only [input, offset, addressInput, readerInput, StoreHalfChip.circuit,
      StoreHalfChip.main, Readers.MemoryAccess.circuit, AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    constructor <;>
      simp only [input, readerInput, StoreHalfChip.circuit, StoreHalfChip.rowView,
        StoreHalfChip.ramAccessView, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem StoreHalfChip.ramAddressContract :
    CircuitRamAddressContract (p := p) (StoreHalfChip.circuit (p := p))
      (fun input cols => some (StoreHalfChip.ramAccessView input cols))
      (fun input => input.is_real) := by
  let input : Var StoreHalfChip.Inputs (ZMod p) := varFromOffset StoreHalfChip.Inputs 0
  let offset := size StoreHalfChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0], input.offset_bit[1], input.is_real⟩
  refine .intro offset addressInput ?_ ?_ ?_
  · simp only [input, offset, addressInput, StoreHalfChip.circuit, StoreHalfChip.main,
      AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    simp only [input, offset, addressInput, StoreHalfChip.circuit,
      StoreHalfChip.ramAccessView, AddressOperation.alignedValue,
      AddressOperation.circuit, circuit_norm]
    simp only [FormalCircuitBase.output, circuit_norm]
  · intro env
    simp only [input, addressInput, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem StoreHalfChip.immutableItypeTimestampContract :
    CircuitImmutableITypeTimestampContract (p := p) (StoreHalfChip.circuit (p := p))
      StoreHalfChip.rowView := by
  let input : Var StoreHalfChip.Inputs (ZMod p) := varFromOffset StoreHalfChip.Inputs 0
  let offset := size StoreHalfChip.Inputs
  let readerInput : Var Readers.ITypeReaderImmutable.Inputs (ZMod p) :=
    ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high,
      input.state.clk_0_16 + input.state.clk_16_24 * 65536, input.state.pc, 37⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, readerInput, StoreHalfChip.circuit, StoreHalfChip.main,
      Readers.ITypeReaderImmutable.circuit, circuit_norm]
  · intro env
    constructor <;>
      simp only [input, readerInput, StoreHalfChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView, circuit_norm]

theorem storeHalfChip_viewOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    (DecodedInstructionRow.toChipRow
      ⟨storeHalfChipDescriptor (p := p), physical⟩ data).view =
      circuitRowViewOf StoreHalfChip.circuit StoreHalfChip.generation StoreHalfChip.rowView
        (Environment.fromArray physical data) := by
  chipViewOfDecoded storeHalf

theorem storeHalfChip_ramAccessOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    decodedRamAccess ⟨storeHalfChipDescriptor (p := p), physical⟩ data =
      circuitRamAccessOf StoreHalfChip.circuit StoreHalfChip.generation StoreHalfChip.ramAccessView
        (Environment.fromArray physical data) := by
  chipRamAccessOfDecoded storeHalf

theorem storeHalfChip_viewClockBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (guarantees : ({ circuit := StoreHalfChip.circuit (p := p), Assumptions := (StoreHalfChip.circuit (p := p)).Assumptions, generation := StoreHalfChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf StoreHalfChip.circuit StoreHalfChip.generation StoreHalfChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    ViewClockBounds (circuitRowViewOf StoreHalfChip.circuit StoreHalfChip.generation StoreHalfChip.rowView
      (Environment.fromArray physical data)) := by
  chipViewClockBoundsEnv storeHalf

theorem storeHalfChip_timestampBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := StoreHalfChip.circuit (p := p), Assumptions := (StoreHalfChip.circuit (p := p)).Assumptions, generation := StoreHalfChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (guarantees : ({ circuit := StoreHalfChip.circuit (p := p), Assumptions := (StoreHalfChip.circuit (p := p)).Assumptions, generation := StoreHalfChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf StoreHalfChip.circuit StoreHalfChip.generation StoreHalfChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    ImmutableRamTimestampBounds
      (circuitRowViewOf StoreHalfChip.circuit StoreHalfChip.generation StoreHalfChip.rowView
        (Environment.fromArray physical data))
      (circuitRamAccessOf StoreHalfChip.circuit StoreHalfChip.generation StoreHalfChip.ramAccessView
        (Environment.fromArray physical data)) := by
  rw [circuitRowViewOf_eq] at real ⊢
  rw [circuitRamAccessOf_eq]
  exact immutableRamTimestampBounds_of_contracts StoreHalfChip.circuit StoreHalfChip.generation
    StoreHalfChip.rowView StoreHalfChip.ramAccessView StoreHalfChip.ramTimestampContract
    StoreHalfChip.immutableItypeTimestampContract data physical constraints guarantees real

omit [Fact (2 ^ 25 < p)] in
theorem storeHalfChip_isRam_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := StoreHalfChip.circuit (p := p), Assumptions := (StoreHalfChip.circuit (p := p)).Assumptions, generation := StoreHalfChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf StoreHalfChip.circuit StoreHalfChip.generation StoreHalfChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    RamAccessIsRam
      (circuitRamAccessOf StoreHalfChip.circuit StoreHalfChip.generation StoreHalfChip.ramAccessView
        (Environment.fromArray physical data)) := by
  chipIsRamEnv storeHalf (fun input => input.is_real)

theorem storeHalfChip_viewClockBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeHalfChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  chipViewClockBounds storeHalf

theorem storeHalfChip_timestampBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeHalfChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ImmutableRamTimestampBounds (decoded.toChipRow data).view
      (decodedRamAccess decoded data) := by
  chipTimestampBounds storeHalf

theorem storeHalfChip_isRam
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeHalfChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    RamAccessIsRam (decodedRamAccess decoded data) := by
  chipIsRam storeHalf

omit [Fact (2 ^ 25 < p)] in
/-- StoreHalf's public exposed Memory list evaluates to the immutable RAM/I-type layout. -/
theorem storeHalfChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    ({ circuit := StoreHalfChip.circuit (p := p), Assumptions := (StoreHalfChip.circuit (p := p)).Assumptions, generation := StoreHalfChip.generation } : Component (ZMod p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (immutableRamMemoryInteractions
        (StoreHalfChip.rowView
          (Eval.eval env (varFromOffset (F := ZMod p) StoreHalfChip.Inputs 0))
          (Eval.eval env ((StoreHalfChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) StoreHalfChip.Inputs 0)
            (size StoreHalfChip.Inputs))))
        (StoreHalfChip.ramAccessView
          (Eval.eval env (varFromOffset (F := ZMod p) StoreHalfChip.Inputs 0))
          (Eval.eval env ((StoreHalfChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) StoreHalfChip.Inputs 0)
            (size StoreHalfChip.Inputs))))).map TypedInteraction.raw := by
  chipMemoryValues p storeHalf immutableRamMemoryInteractions
  simp only [ramPriorMessage, ramPushMessage, rtypePriorMessage, rtypeReadBackMessage,
    StoreHalfChip.rowView, StoreHalfChip.ramAccessView, AddressOperation.alignedValue,
    Circuits.Types.ITypeReader.toAdapterView, StoreHalfChip.circuit, circuit_norm]
  simp only [FormalCircuitBase.output, circuit_norm]

theorem storeHalfChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeHalfChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      immutableRamMemoryInteractions (decoded.toChipRow data).view
        (decodedRamAccess decoded data) := by
  chipTypedMemoryInteractions p storeHalf immutableRamMemoryInteractions

/-- StoreHalf instantiates the authenticated immutable RAM/I-type interaction shape. -/
noncomputable def storeHalfChip_immutableRamMemoryInteractionShape :
    ImmutableRamMemoryInteractionShape (storeHalfChipDescriptor (p := p)) where
  access := decodedRamAccess
  access_eq := by
    chipShapeAccessEq
  interactions := storeHalfChip_typedMemoryInteractions_eq

end

variable [Fact (2 ^ 25 < p)]

private theorem storeHalfChip_storeMemoryGroundingData_of_eq
    (chip : SupportedChip p) (shape : ImmutableRamMemoryInteractionShape chip)
    (chipEq : chip = storeHalfChipDescriptor (p := p))
    (shapeEq : HEq shape
      (storeHalfChip_immutableRamMemoryInteractionShape (p := p))) :
    StoreMemoryChipGroundingData chip shape := by
  subst chip
  cases shapeEq
  constructor
  · exact rfl
  · exact storeHalfChip_viewClockBounds
  · exact storeHalfChip_timestampBounds
  · exact storeHalfChip_isRam
  · chip_field_rfl storeHalfChipDescriptor (p := p)
  · chip_field_rfl storeHalfChipDescriptor (p := p)
  · intro decoded data hchip real spec
    chip_subst storeHalfChipDescriptor (p := p)
    let env := Environment.fromArray physical data
    let input := circuitRowInputOf (p := p) StoreHalfChip.circuit StoreHalfChip.generation env
    let cols := circuitRowOutputOf (p := p) StoreHalfChip.circuit StoreHalfChip.generation env
    have decodedSpec :
        ((storeHalfChipDescriptor (p := p)).decodeRow data physical).chipSpec data :=
      spec
    have concreteSpec : StoreHalfChip.Spec input cols data := by
      simpa only [input, cols, env] using
        storeHalfSpec_of_decoded data physical decodedSpec
    have concreteReal : (StoreHalfChip.rowView input cols).is_real = 1 := by
      simpa only [storeHalfChip_viewOf_decoded, circuitRowViewOf_eq_typed,
        input, cols, env] using real
    have facts := storeHalfChip_storeFacts input cols data concreteReal concreteSpec
    simpa only [storeHalfChip_immutableRamMemoryInteractionShape,
      storeHalfChip_viewOf_decoded, storeHalfChip_ramAccessOf_decoded,
      circuitRowViewOf_eq_typed, circuitRamAccessOf_eq_typed, input, cols, env] using facts
  · intro proverData decoded hchip staticInputs real program decode memory
    have pulled := immutableRamPulledWords_isU64_of_shape
      storeHalfChip_immutableRamMemoryInteractionShape decoded proverData hchip real memory
    have rowConstraints := staticInputs.constraints
    chip_subst storeHalfChipDescriptor (p := p)
    chip_base_immediate storeHalfChip_viewOf_decoded, StoreHalfChip.circuit,
      StoreHalfChip.rowView
    have prior : Word.isU64
        (circuitRowInputOf StoreHalfChip.circuit StoreHalfChip.generation env).memory_access.prev_value := by
      have priorAccess : Word.isU64
          (circuitRamAccessOf StoreHalfChip.circuit StoreHalfChip.generation
            StoreHalfChip.ramAccessView env).priorValue := by
        simpa only [storeHalfChip_immutableRamMemoryInteractionShape,
          storeHalfChip_ramAccessOf_decoded, env] using pulled.1
      rw [circuitRamAccessOf_eq_typed] at priorAccess
      simpa only [StoreHalfChip.ramAccessView] using priorAccess
    have source : Word.isU64
        (circuitRowInputOf StoreHalfChip.circuit StoreHalfChip.generation env).adapter.op_a_memory.prev_value := by
      have sourceView : Word.isU64
          ((circuitRowViewOf StoreHalfChip.circuit StoreHalfChip.generation
            StoreHalfChip.rowView env).adapter.op_a_memory.prev_value) := by
        simpa only [storeHalfChip_viewOf_decoded, env] using pulled.2.1
      rw [circuitRowViewOf_eq_typed] at sourceView
      simpa only [StoreHalfChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView] using sourceView
    rw [storeHalfChipDescriptor_table] at rowConstraints
    have priorPhysical : Word.isU64
        (({ circuit := StoreHalfChip.circuit (p := p), Assumptions := (StoreHalfChip.circuit (p := p)).Assumptions, generation := StoreHalfChip.generation } :
          Component (ZMod p)).rowInput env).memory_access.prev_value := by
      rw [← circuitRowInputOf_eq_component]
      exact prior
    have sourcePhysical : Word.isU64
        (({ circuit := StoreHalfChip.circuit (p := p), Assumptions := (StoreHalfChip.circuit (p := p)).Assumptions, generation := StoreHalfChip.generation } :
          Component (ZMod p)).rowInput env).adapter.op_a_memory.prev_value := by
      rw [← circuitRowInputOf_eq_component]
      exact source
    have storeValuePhysical : Word.isU64
        (({ circuit := StoreHalfChip.circuit (p := p), Assumptions := (StoreHalfChip.circuit (p := p)).Assumptions, generation := StoreHalfChip.generation } :
          Component (ZMod p)).rowInput env).store_value :=
      StoreHalfChip.storeValue_isU64_of_constraints
        env rowConstraints priorPhysical sourcePhysical
    have storeValue : Word.isU64
        (circuitRowInputOf StoreHalfChip.circuit StoreHalfChip.generation env).store_value := by
      rw [circuitRowInputOf_eq_component]
      exact storeValuePhysical
    have assumptions :=
      storeHalfAssumptions_env env proverData base immediate' storeValue
    exact (storeHalfChipDescriptor_assumptions_iff env).mpr assumptions
  · exact storeHalfChipDescriptor_rdGuard
  · intro proverData decoded hchip staticInputs real guard program decode
      openInputs state operands sourceA pulls
    have programSpec := staticInputs.programRowSpec real
    chip_subst storeHalfChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input := circuitRowInputOf (p := p) StoreHalfChip.circuit StoreHalfChip.generation env
    let cols := circuitRowOutputOf (p := p) StoreHalfChip.circuit StoreHalfChip.generation env
    have concreteAssumptions : StoreHalfChip.Assumptions input proverData :=
      (storeHalfChipDescriptor_assumptions_iff env).mp openInputs.assumptions
    obtain ⟨baseBound, immediateBound, _storeBound⟩ := concreteAssumptions
    have pcBound : input.state.pc[0].val < 2 ^ 16 := by
      have bound := programSpec.2.1
      change
        ((DecodedInstructionRow.mk storeHalfChipDescriptor physical).toChipRow
          proverData).view.state.pc[0].val < 2 ^ 16 at bound
      rw [storeHalfChip_viewOf_decoded, circuitRowViewOf_eq_typed] at bound
      simpa only [input, cols, StoreHalfChip.rowView] using bound
    have sourceAInput :
        ∀ idx : BitVec 5, (idx.toNat : ZMod p) = input.adapter.op_a →
          state.get_reg? idx =
            some (Word.toBitVec64 input.adapter.op_a_memory.prev_value) := by
      unfold SourceAValueBound at sourceA
      rw [storeHalfChip_viewOf_decoded, circuitRowViewOf_eq_typed] at sourceA
      simpa only [input, cols, StoreHalfChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView] using sourceA
    refine storeHalfAdvanceReady_of_decoded proverData physical program state ?_
    change StoreHalfChip.AdvanceReady input cols program state
    exact ⟨sourceAInput, baseBound, immediateBound, pcBound⟩

/-- StoreHalf's residue for the shared genuine-store constructor. -/
theorem storeHalfChip_storeMemoryGroundingData :
    StoreMemoryChipGroundingData
      (storeHalfChipDescriptor (p := p))
      storeHalfChip_immutableRamMemoryInteractionShape :=
  storeHalfChip_storeMemoryGroundingData_of_eq
    storeHalfChipDescriptor storeHalfChip_immutableRamMemoryInteractionShape rfl (HEq.rfl)

/-- **The StoreHalf bundle instance**, assembled by the shared store constructor. -/
theorem storeHalfChip_groundingContracts :
    ChipGroundingContracts (storeHalfChipDescriptor (p := p)) :=
  storeHalfChip_storeMemoryGroundingData.toContracts

end SP1Clean.Soundness
