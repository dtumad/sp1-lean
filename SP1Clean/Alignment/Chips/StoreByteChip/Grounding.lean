import ToClean.Gadgets.Equality
import SP1Clean.Machine.Grounding.Contracts

/-! # StoreByte instruction grounding -/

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

/-- The StoreByte descriptor in the supported Core registry. -/
def storeByteChipDescriptor : SupportedChip p :=
  ⟨.storeByte, StoreByteChip.kind, StoreByteChip.circuit, StoreByteChip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
theorem storeByteChipDescriptor_table :
    (storeByteChipDescriptor (p := p)).table =
      ({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } : Component (ZMod p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeByteChipDescriptor_view (input : StoreByteChip.Inputs (ZMod p))
    (output : StoreByteChip.Columns (ZMod p)) :
    (storeByteChipDescriptor (p := p)).kind.view input output =
      StoreByteChip.rowView input output := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeByteChipDescriptor_ramAccess (input : StoreByteChip.Inputs (ZMod p))
    (output : StoreByteChip.Columns (ZMod p)) :
    (storeByteChipDescriptor (p := p)).kind.ramAccess input output =
      some (StoreByteChip.ramAccessView input output) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeByteChipDescriptor_rdGuard :
    (storeByteChipDescriptor (p := p)).rdGuard = .any := rfl

omit [Fact (2 ^ 25 < p)] in
theorem storeByteChipDescriptor_assumptions_iff
    (env : Environment (ZMod p)) :
    (storeByteChipDescriptor (p := p)).table.CircuitAssumptions env ↔
      StoreByteChip.Assumptions
        (circuitRowInputOf StoreByteChip.circuit StoreByteChip.generation env) env.data := by
  chipAssumptionsIff storeByte

omit [Fact (2 ^ 25 < p)] in
theorem storeByteAssumptions_env
    (env : Environment (ZMod p)) (data : ProverData (ZMod p))
    (base : Word.isU64
      ((circuitRowViewOf StoreByteChip.circuit StoreByteChip.generation
        StoreByteChip.rowView env).adapter.op_b_memory.prev_value))
    (immediate : Word.isU64
      (circuitRowViewOf StoreByteChip.circuit StoreByteChip.generation StoreByteChip.rowView env).adapter.op_c)
    (storeValue : Word.isU64
      (circuitRowInputOf StoreByteChip.circuit StoreByteChip.generation env).store_value) :
    StoreByteChip.Assumptions
      (circuitRowInputOf StoreByteChip.circuit StoreByteChip.generation env) data := by
  rw [circuitRowViewOf_eq_typed] at base immediate
  unfold StoreByteChip.Assumptions
  refine ⟨?_, ?_, fun _ => storeValue⟩
  · simpa only [StoreByteChip.Inputs.op_b_val, StoreByteChip.rowView,
      Circuits.Types.ITypeReader.toAdapterView] using base
  · simpa only [StoreByteChip.Inputs.op_c_imm, StoreByteChip.rowView,
      Circuits.Types.ITypeReader.toAdapterView] using immediate

theorem storeByteSpec_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (h : ((storeByteChipDescriptor (p := p)).decodeRow data physical).chipSpec data) :
    StoreByteChip.Spec
      (circuitRowInputOf StoreByteChip.circuit StoreByteChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf StoreByteChip.circuit StoreByteChip.generation
        (Environment.fromArray physical data))
      data := by
  unfold storeByteChipDescriptor at h
  exact chipSpec_of_literalDescriptor StoreByteChip.kind StoreByteChip.circuit StoreByteChip.generation
    rfl .storeByte data physical h

theorem storeByteAdvanceReady_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (program : GuestProgram) (state : SailState)
    (h : StoreByteChip.AdvanceReady
      (circuitRowInputOf StoreByteChip.circuit StoreByteChip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf StoreByteChip.circuit StoreByteChip.generation
        (Environment.fromArray physical data))
      program state) :
    ((storeByteChipDescriptor (p := p)).decodeRow data physical).kind.advanceReady
      ((storeByteChipDescriptor (p := p)).decodeRow data physical).inputs
      ((storeByteChipDescriptor (p := p)).decodeRow data physical).cols
      program state := by
  unfold storeByteChipDescriptor
  apply advanceReady_of_literalDescriptor StoreByteChip.kind StoreByteChip.circuit StoreByteChip.generation
    rfl .storeByte data physical program state
  exact h

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- The two high SB offset bits select one prior 16-bit cell limb. The four
read-modify-write equations add the byte-sized increment to exactly that limb. -/
theorem StoreByteChip.limbFacts
    (input : StoreByteChip.Inputs (ZMod p))
    (selection :
      (input.mem_limb - input.memory_access.prev_value[0])
          * (input.offset_bit[1] - 1) * (input.offset_bit[2] - 1) = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[1])
          * input.offset_bit[1] * (input.offset_bit[2] - 1) = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[2])
          * (input.offset_bit[1] - 1) * input.offset_bit[2] = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[3])
          * input.offset_bit[1] * input.offset_bit[2] = 0)
    (rmw :
      input.store_value[0] = input.memory_access.prev_value[0]
          + input.increment * (1 - input.offset_bit[1]) * (1 - input.offset_bit[2]) ∧
      input.store_value[1] = input.memory_access.prev_value[1]
          + input.increment * input.offset_bit[1] * (1 - input.offset_bit[2]) ∧
      input.store_value[2] = input.memory_access.prev_value[2]
          + input.increment * (1 - input.offset_bit[1]) * input.offset_bit[2] ∧
      input.store_value[3] = input.memory_access.prev_value[3]
          + input.increment * input.offset_bit[1] * input.offset_bit[2])
    (bit1 : input.offset_bit[1] = 0 ∨ input.offset_bit[1] = 1)
    (bit2 : input.offset_bit[2] = 0 ∨ input.offset_bit[2] = 1) :
    ∃ limb : Fin 4,
      addressOffset
          ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0],
            input.offset_bit[1], input.offset_bit[2], input.is_real⟩ =
        input.offset_bit[0].val + 2 * limb.val ∧
      input.mem_limb = input.memory_access.prev_value[limb] ∧
      ∀ i : Fin 4,
        input.store_value[i] =
          if i = limb then input.memory_access.prev_value[i] + input.increment
          else input.memory_access.prev_value[i] := by
  obtain ⟨select0, select1, select2, select3⟩ := selection
  obtain ⟨rmw0, rmw1, rmw2, rmw3⟩ := rmw
  rcases bit1 with bit1Zero | bit1One <;>
    rcases bit2 with bit2Zero | bit2One
  · refine ⟨0, ?_, ?_, ?_⟩
    · simp [addressOffset, bit1Zero, bit2Zero]
    · rw [bit1Zero, bit2Zero] at select0 select1 select2 select3
      ring_nf at select0 select1 select2 select3
      exact sub_eq_zero.mp select0
    · intro i
      fin_cases i <;> simp
      all_goals
        rw [bit1Zero, bit2Zero] at rmw0 rmw1 rmw2 rmw3
        ring_nf at rmw0 rmw1 rmw2 rmw3
        assumption
  · refine ⟨2, ?_, ?_, ?_⟩
    · simp [addressOffset, bit1Zero, bit2One, ZMod.val_one]
    · rw [bit1Zero, bit2One] at select0 select1 select2 select3
      ring_nf at select0 select1 select2 select3
      have h :
          input.memory_access.prev_value[2] - input.mem_limb = 0 := by
        simpa only [sub_eq_add_neg, add_comm] using select2
      exact (sub_eq_zero.mp h).symm
    · intro i
      fin_cases i <;> simp
      all_goals
        rw [bit1Zero, bit2One] at rmw0 rmw1 rmw2 rmw3
        ring_nf at rmw0 rmw1 rmw2 rmw3
        try assumption
      all_goals exact rmw2.trans (add_comm _ _)
  · refine ⟨1, ?_, ?_, ?_⟩
    · simp [addressOffset, bit1One, bit2Zero, ZMod.val_one]
    · rw [bit1One, bit2Zero] at select0 select1 select2 select3
      ring_nf at select0 select1 select2 select3
      have h :
          input.memory_access.prev_value[1] - input.mem_limb = 0 := by
        simpa only [sub_eq_add_neg, add_comm] using select1
      exact (sub_eq_zero.mp h).symm
    · intro i
      fin_cases i <;> simp
      all_goals
        rw [bit1One, bit2Zero] at rmw0 rmw1 rmw2 rmw3
        ring_nf at rmw0 rmw1 rmw2 rmw3
        try assumption
      all_goals exact rmw1.trans (add_comm _ _)
  · refine ⟨3, ?_, ?_, ?_⟩
    · simp [addressOffset, bit1One, bit2One, ZMod.val_one]
    · rw [bit1One, bit2One] at select0 select1 select2 select3
      ring_nf at select0 select1 select2 select3
      exact sub_eq_zero.mp select3
    · intro i
      fin_cases i <;> simp
      all_goals
        rw [bit1One, bit2One] at rmw0 rmw1 rmw2 rmw3
        ring_nf at rmw0 rmw1 rmw2 rmw3
        try assumption
      all_goals exact rmw3.trans (add_comm _ _)

omit [Fact (2 ^ 25 < p)] in
/-- The SB byte selectors and read-modify-write equations describe exactly one
byte replacement in the authenticated aligned cell. -/
theorem StoreByteChip.mergeFacts
    (input : StoreByteChip.Inputs (ZMod p))
    (registerLowBound : input.register_low_byte.val < 256)
    (registerHighBound : (StoreByteChip.regHigh input).val < 256)
    (memoryLowBound : input.mem_limb_low_byte.val < 256)
    (memoryHighBound : (StoreByteChip.memHigh input).val < 256)
    (selection :
      (input.mem_limb - input.memory_access.prev_value[0])
          * (input.offset_bit[1] - 1) * (input.offset_bit[2] - 1) = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[1])
          * input.offset_bit[1] * (input.offset_bit[2] - 1) = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[2])
          * (input.offset_bit[1] - 1) * input.offset_bit[2] = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[3])
          * input.offset_bit[1] * input.offset_bit[2] = 0)
    (increment :
      input.increment =
        (input.register_low_byte - input.mem_limb_low_byte)
            * (1 - input.offset_bit[0]) +
          256 * (input.register_low_byte - StoreByteChip.memHigh input)
            * input.offset_bit[0])
    (rmw :
      input.store_value[0] = input.memory_access.prev_value[0]
          + input.increment * (1 - input.offset_bit[1]) * (1 - input.offset_bit[2]) ∧
      input.store_value[1] = input.memory_access.prev_value[1]
          + input.increment * input.offset_bit[1] * (1 - input.offset_bit[2]) ∧
      input.store_value[2] = input.memory_access.prev_value[2]
          + input.increment * (1 - input.offset_bit[1]) * input.offset_bit[2] ∧
      input.store_value[3] = input.memory_access.prev_value[3]
          + input.increment * input.offset_bit[1] * input.offset_bit[2])
    (bit0 : input.offset_bit[0] = 0 ∨ input.offset_bit[0] = 1)
    (bit1 : input.offset_bit[1] = 0 ∨ input.offset_bit[1] = 1)
    (bit2 : input.offset_bit[2] = 0 ∨ input.offset_bit[2] = 1)
    (priorBound : Word.isU64 input.memory_access.prev_value)
    (sourceBound : Word.isU64 input.adapter.op_a_memory.prev_value) :
    ∃ selected : Fin 8,
      addressOffset
          ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0],
            input.offset_bit[1], input.offset_bit[2], input.is_real⟩ =
        selected.val ∧
      Word.isU64 input.store_value ∧
      ∀ i : Fin 8,
        (wordBytes (Word.toBitVec64 input.store_value))[i] =
          if i = selected then
            (wordBytes
              (Word.toBitVec64 input.adapter.op_a_memory.prev_value))[0]
          else
            (wordBytes
              (Word.toBitVec64 input.memory_access.prev_value))[i] := by
  obtain ⟨limb, offsetEq, memSelected, merged⟩ :=
    StoreByteChip.limbFacts input selection rmw bit1 bit2
  have storedDecomp :
      input.adapter.op_a_memory.prev_value[0] =
        input.register_low_byte + StoreByteChip.regHigh input * 256 := by
    simpa only [StoreByteChip.regHigh] using
      byteQuotient_reassembles input.adapter.op_a_memory.prev_value[0] input.register_low_byte
  have memoryDecomp :
      input.mem_limb = input.mem_limb_low_byte + StoreByteChip.memHigh input * 256 := by
    simpa only [StoreByteChip.memHigh] using
      byteQuotient_reassembles input.mem_limb input.mem_limb_low_byte
  have oldDecomp :
      input.memory_access.prev_value[limb] =
        input.mem_limb_low_byte + StoreByteChip.memHigh input * 256 := by
    rw [← memSelected]
    exact memoryDecomp
  rcases bit0 with bit0Zero | bit0One
  · have incrementLow :
        input.increment = input.register_low_byte - input.mem_limb_low_byte := by
      rw [increment, bit0Zero]
      ring
    have newEq : ∀ i : Fin 4,
        input.store_value[i] =
          if i = limb then input.register_low_byte + StoreByteChip.memHigh input * 256
          else input.memory_access.prev_value[i] := by
      intro i
      rw [merged i]
      split
      · rename_i same
        subst i
        rw [incrementLow, oldDecomp]
        ring
      · rfl
    obtain ⟨selected, selectedEq, storeBound, bytes⟩ :=
      lowByteUpdateFacts input.memory_access.prev_value
        input.adapter.op_a_memory.prev_value input.store_value limb
        input.register_low_byte (StoreByteChip.regHigh input)
        input.mem_limb_low_byte (StoreByteChip.memHigh input)
        priorBound sourceBound registerLowBound registerHighBound
        memoryLowBound memoryHighBound storedDecomp oldDecomp newEq
    refine ⟨selected, ?_, storeBound, bytes⟩
    rw [offsetEq, bit0Zero, selectedEq]
    simp only [ZMod.val_zero]
    omega
  · have incrementHigh :
        input.increment = 256 * (input.register_low_byte - StoreByteChip.memHigh input) := by
      rw [increment, bit0One]
      ring
    have newEq : ∀ i : Fin 4,
        input.store_value[i] =
          if i = limb then input.mem_limb_low_byte + input.register_low_byte * 256
          else input.memory_access.prev_value[i] := by
      intro i
      rw [merged i]
      split
      · rename_i same
        subst i
        rw [incrementHigh, oldDecomp]
        ring
      · rfl
    obtain ⟨selected, selectedEq, storeBound, bytes⟩ :=
      highByteUpdateFacts input.memory_access.prev_value
        input.adapter.op_a_memory.prev_value input.store_value limb
        input.register_low_byte (StoreByteChip.regHigh input)
        input.mem_limb_low_byte (StoreByteChip.memHigh input)
        priorBound sourceBound registerLowBound registerHighBound
        memoryLowBound memoryHighBound storedDecomp oldDecomp newEq
    refine ⟨selected, ?_, storeBound, bytes⟩
    rw [offsetEq, bit0One, selectedEq]
    simp only [ZMod.val_one]
    omega

omit [Fact (2 ^ 25 < p)] in
/-- The SB read-modify-write equations alone make the pushed full-cell word canonical once the
selected prior cell and the three byte-sized values used by the update are range-bounded. Unlike
`mergeFacts`, this pre-soundness lemma intentionally does not claim byte equality with rs2. -/
private theorem StoreByteChip.storeValue_isU64_of_mergeFacts
    (input : StoreByteChip.Inputs (ZMod p))
    (registerLowBound : input.register_low_byte.val < 256)
    (memoryLowBound : input.mem_limb_low_byte.val < 256)
    (memoryHighBound : (StoreByteChip.memHigh input).val < 256)
    (selection :
      (input.mem_limb - input.memory_access.prev_value[0])
          * (input.offset_bit[1] - 1) * (input.offset_bit[2] - 1) = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[1])
          * input.offset_bit[1] * (input.offset_bit[2] - 1) = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[2])
          * (input.offset_bit[1] - 1) * input.offset_bit[2] = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[3])
          * input.offset_bit[1] * input.offset_bit[2] = 0)
    (increment :
      input.increment =
        (input.register_low_byte - input.mem_limb_low_byte)
            * (1 - input.offset_bit[0]) +
          256 * (input.register_low_byte - StoreByteChip.memHigh input)
            * input.offset_bit[0])
    (rmw :
      input.store_value[0] = input.memory_access.prev_value[0]
          + input.increment * (1 - input.offset_bit[1]) * (1 - input.offset_bit[2]) ∧
      input.store_value[1] = input.memory_access.prev_value[1]
          + input.increment * input.offset_bit[1] * (1 - input.offset_bit[2]) ∧
      input.store_value[2] = input.memory_access.prev_value[2]
          + input.increment * (1 - input.offset_bit[1]) * input.offset_bit[2] ∧
      input.store_value[3] = input.memory_access.prev_value[3]
          + input.increment * input.offset_bit[1] * input.offset_bit[2])
    (bit0 : input.offset_bit[0] = 0 ∨ input.offset_bit[0] = 1)
    (bit1 : input.offset_bit[1] = 0 ∨ input.offset_bit[1] = 1)
    (bit2 : input.offset_bit[2] = 0 ∨ input.offset_bit[2] = 1)
    (priorBound : Word.isU64 input.memory_access.prev_value) :
    Word.isU64 input.store_value := by
  obtain ⟨limb, _offsetEq, memSelected, merged⟩ :=
    StoreByteChip.limbFacts input selection rmw bit1 bit2
  have memoryDecomp :
      input.mem_limb = input.mem_limb_low_byte + StoreByteChip.memHigh input * 256 := by
    simpa only [StoreByteChip.memHigh] using
      byteQuotient_reassembles input.mem_limb input.mem_limb_low_byte
  have oldDecomp :
      input.memory_access.prev_value[limb] =
        input.mem_limb_low_byte + StoreByteChip.memHigh input * 256 := by
    rw [← memSelected]
    exact memoryDecomp
  rcases bit0 with bit0Zero | bit0One
  · have incrementLow :
        input.increment = input.register_low_byte - input.mem_limb_low_byte := by
      rw [increment, bit0Zero]
      ring
    intro i
    rw [merged i]
    split
    · rename_i same
      subst i
      have newValue :
          input.memory_access.prev_value[limb] + input.increment =
            input.register_low_byte + StoreByteChip.memHigh input * 256 := by
        rw [incrementLow, oldDecomp]
        ring
      rw [newValue, val_lo_add_hi registerLowBound memoryHighBound]
      omega
    · exact priorBound i
  · have incrementHigh :
        input.increment = 256 * (input.register_low_byte - StoreByteChip.memHigh input) := by
      rw [increment, bit0One]
      ring
    intro i
    rw [merged i]
    split
    · rename_i same
      subst i
      have newValue :
          input.memory_access.prev_value[limb] + input.increment =
            input.mem_limb_low_byte + input.register_low_byte * 256 := by
        rw [incrementHigh, oldDecomp]
        ring
      rw [newValue, val_lo_add_hi memoryLowBound registerLowBound]
      omega
    · exact priorBound i

omit [Fact (2 ^ 25 < p)] in
/-- StoreByte's semantic row writes rs2's low byte into the selector-chosen byte of the
authenticated RAM cell. -/
theorem storeByteChip_storeFacts
    (input : StoreByteChip.Inputs (ZMod p))
    (cols : StoreByteChip.Columns (ZMod p))
    (data : ProverData (ZMod p))
    (real : (StoreByteChip.rowView input cols).is_real = 1)
    (spec : StoreByteChip.Spec input cols data) :
    ∃ write : Trace.MemWrite (ZMod p),
      (StoreByteChip.rowView input cols).commit = Trace.CommitEffect.store write ∧
      write.InCell (ramCellOfAccess (StoreByteChip.ramAccessView input cols)) ∧
      RamCellUpdate write (ramCellOfAccess (StoreByteChip.ramAccessView input cols))
        (Word.toBitVec64 (StoreByteChip.ramAccessView input cols).priorValue)
        (Word.toBitVec64 (StoreByteChip.ramAccessView input cols).newValue) := by
  let addressInput : AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0],
      input.offset_bit[1], input.offset_bit[2], input.is_real⟩
  let access := StoreByteChip.ramAccessView input cols
  let write : Trace.MemWrite (ZMod p) :=
    ⟨cols.address_operation.addr_operation.value, input.adapter.op_a_memory.prev_value, 1⟩
  obtain ⟨addressSpec, memorySpec, readerSpec, byteBounds, selection,
    increment, rmw, _gate⟩ := spec
  have realInput : input.is_real = 1 := by
    simpa only [StoreByteChip.rowView] using real
  have addressEq :
      access.address = AddressOperation.alignedValue addressInput cols.address_operation := by
    rfl
  have address :
      write.addrNat = (ramCellOfAccess access).baseAddr.toNat + addressOffset addressInput := by
    have raw := rawAddress_eq_ramCellBase_add_offset
      addressInput cols.address_operation access addressEq (addressSpec.2.2.2 realInput)
    simpa only [write, Trace.MemWrite.addrNat, address48Nat] using raw
  have priorBound : Word.isU64 input.memory_access.prev_value :=
    (memorySpec realInput).2.2.2.2.2.1
  have sourceBound : Word.isU64 input.adapter.op_a_memory.prev_value :=
    (readerSpec.2.2.2.2.2 realInput).1
  obtain ⟨registerLowBound, registerHighBound,
    memoryLowBound, memoryHighBound⟩ := byteBounds realInput
  have bit0 : input.offset_bit[0] = 0 ∨ input.offset_bit[0] = 1 := addressSpec.1
  have bit1 : input.offset_bit[1] = 0 ∨ input.offset_bit[1] = 1 := addressSpec.2.1
  have bit2 : input.offset_bit[2] = 0 ∨ input.offset_bit[2] = 1 := addressSpec.2.2.1
  obtain ⟨selected, offsetEq, _storeBound, bytes⟩ :=
    StoreByteChip.mergeFacts input registerLowBound registerHighBound
      memoryLowBound memoryHighBound selection increment rmw bit0 bit1 bit2
      priorBound sourceBound
  have offsetEq' : addressOffset addressInput = selected.val := by
    simpa only [addressInput] using offsetEq
  have addressSelected :
      write.addrNat = (ramCellOfAccess access).baseAddr.toNat + selected.val := by
    simpa only [offsetEq'] using address
  refine ⟨write, rfl,
    Trace.MemWrite.inCell_of_address_width
      (offset := selected.val) (width := 1) addressSelected rfl (by
      have := selected.isLt
      omega), ?_⟩
  apply ramCellUpdate_of_patchedCell (offset := selected.val) (width := 1) addressSelected rfl
  symm
  simpa only [access, write, StoreByteChip.ramAccessView] using
    patchedCellBytes_one cols.address_operation.addr_operation.value
      input.memory_access.prev_value input.adapter.op_a_memory.prev_value
      input.store_value selected bytes

omit [Fact (2 ^ 25 < p)] in
/-- The two direct SB byte pulls range-check the low/high decomposition of rs2's low limb and
the selected prior-memory limb. This physical fact is available before parent-chip soundness. -/
theorem StoreByteChip.byteBounds_of_mainGuarantees
    (input : Var StoreByteChip.Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p))
    (guarantees : ((StoreByteChip.main input).operations offset).ChannelGuarantees
      byteChannel.toRaw env)
    (real : Expression.eval env input.is_real = 1) :
    (Expression.eval env input.register_low_byte).val < 256 ∧
      ((Expression.eval env input.adapter.op_a_memory.prev_value[0] -
        Expression.eval env input.register_low_byte) * (256 : ZMod p)⁻¹).val < 256 ∧
      (Expression.eval env input.mem_limb_low_byte).val < 256 ∧
      ((Expression.eval env input.mem_limb -
        Expression.eval env input.mem_limb_low_byte) * (256 : ZMod p)⁻¹).val < 256 := by
  let registerPull := byteChannel.pulledIf input.is_real
    (⟨3, 0, input.register_low_byte,
      (input.adapter.op_a_memory.prev_value[0] - input.register_low_byte) *
        Expression.const ((256 : ZMod p)⁻¹)⟩ : ByteRow (Expression (ZMod p)))
  let memoryPull := byteChannel.pulledIf input.is_real
    (⟨3, 0, input.mem_limb_low_byte,
      (input.mem_limb - input.mem_limb_low_byte) *
        Expression.const ((256 : ZMod p)⁻¹)⟩ : ByteRow (Expression (ZMod p)))
  have registerMem :
      registerPull.toRaw ∈
        ((StoreByteChip.main input).operations offset).shallowInteractions := by
    simp only [StoreByteChip.main, registerPull, circuit_norm, Operations.shallowInteractions]
  have memoryMem :
      memoryPull.toRaw ∈ ((StoreByteChip.main input).operations offset).shallowInteractions := by
    simp only [StoreByteChip.main, memoryPull, circuit_norm, Operations.shallowInteractions]
  have registerRaw := guarantees registerPull.toRaw
    (Operations.mem_interactions_of_mem_shallowInteractions registerMem) (by rfl)
  have memoryRaw := guarantees memoryPull.toRaw
    (Operations.mem_interactions_of_mem_shallowInteractions memoryMem) (by rfl)
  have registerGuarantee := (ChannelInteraction.toRaw_guarantees env registerPull).mp registerRaw
  have memoryGuarantee := (ChannelInteraction.toRaw_guarantees env memoryPull).mp memoryRaw
  have registerMult :
      (fun x => Expression.eval env x) registerPull.toRaw.mult = 1 := by
    simpa only [registerPull, circuit_norm] using real
  have memoryMult :
      (fun x => Expression.eval env x) memoryPull.toRaw.mult = 1 := by
    simpa only [memoryPull, circuit_norm] using real
  have registerSpec : ByteRowSpec (Eval.eval env registerPull.msg) := by
    have guarantee := registerGuarantee (by rfl) (by simpa only [circuit_norm] using registerMult)
    change ByteRowSpec (Eval.eval env registerPull.msg) at guarantee
    exact guarantee
  have memorySpec : ByteRowSpec (Eval.eval env memoryPull.msg) := by
    have guarantee := memoryGuarantee (by rfl) (by simpa only [circuit_norm] using memoryMult)
    change ByteRowSpec (Eval.eval env memoryPull.msg) at guarantee
    exact guarantee
  have registerMsgEq : Eval.eval env registerPull.msg =
      (⟨3, 0, Expression.eval env input.register_low_byte,
        (Expression.eval env input.adapter.op_a_memory.prev_value[0] -
          Expression.eval env input.register_low_byte) * (256 : ZMod p)⁻¹⟩ :
        ByteRow (ZMod p)) := by
    dsimp only [registerPull, Channel.pulledIf, pulledIf]
    simp only [ProvableStruct.eval_eq_eval, ProvableStruct.structEvalLiteralProc,
      eval_sub, Expression.eval]
  have memoryMsgEq : Eval.eval env memoryPull.msg =
      (⟨3, 0, Expression.eval env input.mem_limb_low_byte,
        (Expression.eval env input.mem_limb -
          Expression.eval env input.mem_limb_low_byte) * (256 : ZMod p)⁻¹⟩ :
        ByteRow (ZMod p)) := by
    dsimp only [memoryPull, Channel.pulledIf, pulledIf]
    simp only [ProvableStruct.eval_eq_eval, ProvableStruct.structEvalLiteralProc,
      eval_sub, Expression.eval]
  rw [registerMsgEq] at registerSpec
  rw [memoryMsgEq] at memorySpec
  have registerBounds := (byteRowSpec_u8range_pair _ _).mp registerSpec
  have memoryBounds := (byteRowSpec_u8range_pair _ _).mp memorySpec
  exact ⟨registerBounds.1, registerBounds.2, memoryBounds.1, memoryBounds.2⟩

omit [Fact (2 ^ 25 < p)] in
private theorem storeByteSelect0Constraint_mem
    (input : Var StoreByteChip.Inputs (ZMod p)) (offset : ℕ) :
    (input.mem_limb - input.memory_access.prev_value[0])
        * (input.offset_bit[1] - (1 : Expression (ZMod p)))
        * (input.offset_bit[2] - (1 : Expression (ZMod p))) - 0 ∈
      ((StoreByteChip.main input).operations offset).constraints := by
  simp only [StoreByteChip.main, circuit_norm]
  iterate 4 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      ((input.mem_limb - input.memory_access.prev_value[0])
        * (input.offset_bit[1] - (1 : Expression (ZMod p)))
        * (input.offset_bit[2] - (1 : Expression (ZMod p)))) 0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeByteSelect1Constraint_mem
    (input : Var StoreByteChip.Inputs (ZMod p)) (offset : ℕ) :
    (input.mem_limb - input.memory_access.prev_value[1])
        * input.offset_bit[1]
        * (input.offset_bit[2] - (1 : Expression (ZMod p))) - 0 ∈
      ((StoreByteChip.main input).operations offset).constraints := by
  simp only [StoreByteChip.main, circuit_norm]
  iterate 5 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      ((input.mem_limb - input.memory_access.prev_value[1])
        * input.offset_bit[1]
        * (input.offset_bit[2] - (1 : Expression (ZMod p)))) 0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeByteSelect2Constraint_mem
    (input : Var StoreByteChip.Inputs (ZMod p)) (offset : ℕ) :
    (input.mem_limb - input.memory_access.prev_value[2])
        * (input.offset_bit[1] - (1 : Expression (ZMod p)))
        * input.offset_bit[2] - 0 ∈
      ((StoreByteChip.main input).operations offset).constraints := by
  simp only [StoreByteChip.main, circuit_norm]
  iterate 6 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      ((input.mem_limb - input.memory_access.prev_value[2])
        * (input.offset_bit[1] - (1 : Expression (ZMod p)))
        * input.offset_bit[2]) 0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeByteSelect3Constraint_mem
    (input : Var StoreByteChip.Inputs (ZMod p)) (offset : ℕ) :
    (input.mem_limb - input.memory_access.prev_value[3])
        * input.offset_bit[1] * input.offset_bit[2] - 0 ∈
      ((StoreByteChip.main input).operations offset).constraints := by
  simp only [StoreByteChip.main, circuit_norm]
  iterate 7 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      ((input.mem_limb - input.memory_access.prev_value[3])
        * input.offset_bit[1] * input.offset_bit[2]) 0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeByteIncrementConstraint_mem
    (input : Var StoreByteChip.Inputs (ZMod p)) (offset : ℕ) :
    input.increment -
        ((input.register_low_byte - input.mem_limb_low_byte)
            * ((1 : Expression (ZMod p)) - input.offset_bit[0]) +
          Expression.const (256 : ZMod p) * (input.register_low_byte -
            (input.mem_limb - input.mem_limb_low_byte) *
              Expression.const ((256 : ZMod p)⁻¹)) * input.offset_bit[0]) - 0 ∈
      ((StoreByteChip.main input).operations offset).constraints := by
  simp only [StoreByteChip.main, circuit_norm]
  iterate 8 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      (input.increment -
        ((input.register_low_byte - input.mem_limb_low_byte)
            * ((1 : Expression (ZMod p)) - input.offset_bit[0]) +
          Expression.const (256 : ZMod p) * (input.register_low_byte -
            (input.mem_limb - input.mem_limb_low_byte) *
              Expression.const ((256 : ZMod p)⁻¹)) * input.offset_bit[0])) 0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeByteRmw0Constraint_mem
    (input : Var StoreByteChip.Inputs (ZMod p)) (offset : ℕ) :
    input.store_value[0] -
        (input.memory_access.prev_value[0] +
          input.increment * ((1 : Expression (ZMod p)) - input.offset_bit[1]) *
            ((1 : Expression (ZMod p)) - input.offset_bit[2])) - 0 ∈
      ((StoreByteChip.main input).operations offset).constraints := by
  simp only [StoreByteChip.main, circuit_norm]
  iterate 9 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      (input.store_value[0] -
        (input.memory_access.prev_value[0] +
          input.increment * ((1 : Expression (ZMod p)) - input.offset_bit[1]) *
            ((1 : Expression (ZMod p)) - input.offset_bit[2]))) 0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeByteRmw1Constraint_mem
    (input : Var StoreByteChip.Inputs (ZMod p)) (offset : ℕ) :
    input.store_value[1] -
        (input.memory_access.prev_value[1] +
          input.increment * input.offset_bit[1] *
            ((1 : Expression (ZMod p)) - input.offset_bit[2])) - 0 ∈
      ((StoreByteChip.main input).operations offset).constraints := by
  simp only [StoreByteChip.main, circuit_norm]
  iterate 10 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      (input.store_value[1] -
        (input.memory_access.prev_value[1] +
          input.increment * input.offset_bit[1] *
            ((1 : Expression (ZMod p)) - input.offset_bit[2]))) 0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeByteRmw2Constraint_mem
    (input : Var StoreByteChip.Inputs (ZMod p)) (offset : ℕ) :
    input.store_value[2] -
        (input.memory_access.prev_value[2] +
          input.increment * ((1 : Expression (ZMod p)) - input.offset_bit[1]) *
            input.offset_bit[2]) - 0 ∈
      ((StoreByteChip.main input).operations offset).constraints := by
  simp only [StoreByteChip.main, circuit_norm]
  iterate 11 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      (input.store_value[2] -
        (input.memory_access.prev_value[2] +
          input.increment * ((1 : Expression (ZMod p)) - input.offset_bit[1]) *
            input.offset_bit[2])) 0 _

omit [Fact (2 ^ 25 < p)] in
private theorem storeByteRmw3Constraint_mem
    (input : Var StoreByteChip.Inputs (ZMod p)) (offset : ℕ) :
    input.store_value[3] -
        (input.memory_access.prev_value[3] +
          input.increment * input.offset_bit[1] * input.offset_bit[2]) - 0 ∈
      ((StoreByteChip.main input).operations offset).constraints := by
  simp only [StoreByteChip.main, circuit_norm]
  iterate 12 right
  left
  simpa only [FormalAssertion.toSubcircuit, Operations.toNested_toFlat,
    Operations.constraints_toFlat, Gadgets.Equality.circuit] using
    Gadgets.Equality.sub_mem_constraints
      (input.store_value[3] -
        (input.memory_access.prev_value[3] +
          input.increment * input.offset_bit[1] * input.offset_bit[2])) 0 _

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
/-- Scalar projections of an evaluated SB input agree with direct expression evaluation.
`ProvableStruct.eval` deliberately preserves component boundaries, so these four projections are
made explicit once instead of repeatedly unfolding the derived structure instance. -/
private theorem StoreByteChip.evalScalarFields
    (input : Var StoreByteChip.Inputs (ZMod p)) (env : Environment (ZMod p)) :
    Expression.eval env input.mem_limb = (Eval.eval env input).mem_limb ∧
      Expression.eval env input.mem_limb_low_byte =
        (Eval.eval env input).mem_limb_low_byte ∧
      Expression.eval env input.register_low_byte =
        (Eval.eval env input).register_low_byte ∧
      Expression.eval env input.increment = (Eval.eval env input).increment ∧
      Expression.eval env input.is_real = (Eval.eval env input).is_real := by
  rcases input with ⟨isReal, state, adapter, memoryAccess, offsetBit,
    memLimb, memLow, registerLow, increment, storeValue⟩
  let row : Var StoreByteChip.Inputs (ZMod p) :=
    ⟨isReal, state, adapter, memoryAccess, offsetBit, memLimb, memLow,
      registerLow, increment, storeValue⟩
  have evaluated := ProvableStruct.eval_var_eq_eval env row
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have field := congrArg StoreByteChip.Inputs.mem_limb evaluated
    simp only [ProvableStruct.eval, ProvableStruct.components,
      ProvableStruct.toComponents, ProvableStruct.fromComponents] at field
    change (Eval.eval env row).mem_limb = Eval.eval env memLimb at field
    rw [CircuitType.eval_expr] at field
    exact field.symm
  · have field := congrArg StoreByteChip.Inputs.mem_limb_low_byte evaluated
    simp only [ProvableStruct.eval, ProvableStruct.components,
      ProvableStruct.toComponents, ProvableStruct.fromComponents] at field
    change (Eval.eval env row).mem_limb_low_byte = Eval.eval env memLow at field
    rw [CircuitType.eval_expr] at field
    exact field.symm
  · have field := congrArg StoreByteChip.Inputs.register_low_byte evaluated
    simp only [ProvableStruct.eval, ProvableStruct.components,
      ProvableStruct.toComponents, ProvableStruct.fromComponents] at field
    change (Eval.eval env row).register_low_byte = Eval.eval env registerLow at field
    rw [CircuitType.eval_expr] at field
    exact field.symm
  · have field := congrArg StoreByteChip.Inputs.increment evaluated
    simp only [ProvableStruct.eval, ProvableStruct.components,
      ProvableStruct.toComponents, ProvableStruct.fromComponents] at field
    change (Eval.eval env row).increment = Eval.eval env increment at field
    rw [CircuitType.eval_expr] at field
    exact field.symm
  · have field := congrArg StoreByteChip.Inputs.is_real evaluated
    simp only [ProvableStruct.eval, ProvableStruct.components,
      ProvableStruct.toComponents, ProvableStruct.fromComponents] at field
    change (Eval.eval env row).is_real = Eval.eval env isReal at field
    rw [CircuitType.eval_expr] at field
    exact field.symm

omit [Fact (2 ^ 25 < p)] in
/-- Project SB's four limb selectors, increment identity, and four read-modify-write equations
from the exact folded chip constraints. -/
theorem StoreByteChip.rawFacts_of_mainConstraints
    (inputVar : Var StoreByteChip.Inputs (ZMod p))
    (input : StoreByteChip.Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p))
    (inputEq : Eval.eval env inputVar = input)
    (constraints : Operations.ConstraintsHold env
      ((StoreByteChip.main inputVar).operations offset)) :
    ((input.mem_limb - input.memory_access.prev_value[0])
        * (input.offset_bit[1] - (1 : ZMod p))
        * (input.offset_bit[2] - (1 : ZMod p)) = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[1])
        * input.offset_bit[1] * (input.offset_bit[2] - (1 : ZMod p)) = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[2])
        * (input.offset_bit[1] - (1 : ZMod p)) * input.offset_bit[2] = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[3])
        * input.offset_bit[1] * input.offset_bit[2] = 0) ∧
    input.increment =
      (input.register_low_byte - input.mem_limb_low_byte)
          * ((1 : ZMod p) - input.offset_bit[0]) +
        (256 : ZMod p) * (input.register_low_byte - StoreByteChip.memHigh input)
          * input.offset_bit[0] ∧
    (input.store_value[0] = input.memory_access.prev_value[0]
        + input.increment * ((1 : ZMod p) - input.offset_bit[1])
          * ((1 : ZMod p) - input.offset_bit[2]) ∧
      input.store_value[1] = input.memory_access.prev_value[1]
        + input.increment * input.offset_bit[1]
          * ((1 : ZMod p) - input.offset_bit[2]) ∧
      input.store_value[2] = input.memory_access.prev_value[2]
        + input.increment * ((1 : ZMod p) - input.offset_bit[1])
          * input.offset_bit[2] ∧
      input.store_value[3] = input.memory_access.prev_value[3]
        + input.increment * input.offset_bit[1] * input.offset_bit[2]) := by
  have select0 := constraints.1 _ (storeByteSelect0Constraint_mem inputVar offset)
  have select1 := constraints.1 _ (storeByteSelect1Constraint_mem inputVar offset)
  have select2 := constraints.1 _ (storeByteSelect2Constraint_mem inputVar offset)
  have select3 := constraints.1 _ (storeByteSelect3Constraint_mem inputVar offset)
  have increment := constraints.1 _ (storeByteIncrementConstraint_mem inputVar offset)
  have rmw0 := constraints.1 _ (storeByteRmw0Constraint_mem inputVar offset)
  have rmw1 := constraints.1 _ (storeByteRmw1Constraint_mem inputVar offset)
  have rmw2 := constraints.1 _ (storeByteRmw2Constraint_mem inputVar offset)
  have rmw3 := constraints.1 _ (storeByteRmw3Constraint_mem inputVar offset)
  simp only [eval_sub, Expression.eval, sub_zero] at select0 select1 select2 select3
  simp only [eval_sub, Expression.eval, sub_zero] at increment rmw0 rmw1 rmw2 rmw3
  have evalStore :
      Eval.eval env inputVar.store_value = (Eval.eval env inputVar).store_value := by
    rw [ProvableStruct.eval_var_eq_eval]
    rfl
  have hmapStore := evalStore.trans (congrArg StoreByteChip.Inputs.store_value inputEq)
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
    (fun x : StoreByteChip.Inputs (ZMod p) => x.memory_access.prev_value) inputEq)
  rw [CircuitType.eval_var_fields] at hmapPrior
  have evalOffsetWord :
      Eval.eval env inputVar.offset_bit = (Eval.eval env inputVar).offset_bit := by
    rw [ProvableStruct.eval_var_eq_eval]
    rfl
  have hmapOffset := evalOffsetWord.trans (congrArg StoreByteChip.Inputs.offset_bit inputEq)
  rw [CircuitType.eval_var_fields] at hmapOffset
  have evalStoreAt : ∀ i (hi : i < 4),
      Expression.eval env inputVar.store_value[i] = input.store_value[i] :=
    fun i hi => by rw [← hmapStore]; simp only [Vector.getElem_map]
  have evalPrior : ∀ i (hi : i < 4),
      Expression.eval env inputVar.memory_access.prev_value[i] =
        input.memory_access.prev_value[i] :=
    fun i hi => by rw [← hmapPrior]; simp only [Vector.getElem_map]
  have evalOffset : ∀ i (hi : i < 3),
      Expression.eval env inputVar.offset_bit[i] = input.offset_bit[i] :=
    fun i hi => by rw [← hmapOffset]; simp only [Vector.getElem_map]
  obtain ⟨evalMemLimbField, evalMemLowField,
    evalRegisterLowField, evalIncrementField, _evalRealField⟩ :=
    StoreByteChip.evalScalarFields inputVar env
  have evalMemLimb :
      Expression.eval env inputVar.mem_limb = input.mem_limb :=
    evalMemLimbField.trans (congrArg StoreByteChip.Inputs.mem_limb inputEq)
  have evalMemLow :
      Expression.eval env inputVar.mem_limb_low_byte = input.mem_limb_low_byte :=
    evalMemLowField.trans (congrArg StoreByteChip.Inputs.mem_limb_low_byte inputEq)
  have evalRegisterLow :
      Expression.eval env inputVar.register_low_byte = input.register_low_byte :=
    evalRegisterLowField.trans (congrArg StoreByteChip.Inputs.register_low_byte inputEq)
  have evalIncrement :
      Expression.eval env inputVar.increment = input.increment :=
    evalIncrementField.trans (congrArg StoreByteChip.Inputs.increment inputEq)
  simp only [
    evalPrior 0 (by omega), evalPrior 1 (by omega),
    evalPrior 2 (by omega), evalPrior 3 (by omega),
    evalOffset 1 (by omega), evalOffset 2 (by omega),
    evalMemLimb] at select0 select1 select2 select3
  simp only [evalOffset 0 (by omega), evalMemLimb, evalMemLow,
    evalRegisterLow, evalIncrement] at increment
  simp only [evalStoreAt 0 (by omega), evalStoreAt 1 (by omega),
    evalStoreAt 2 (by omega), evalStoreAt 3 (by omega),
    evalPrior 0 (by omega), evalPrior 1 (by omega),
    evalPrior 2 (by omega), evalPrior 3 (by omega),
    evalOffset 1 (by omega), evalOffset 2 (by omega),
    evalIncrement] at rmw0 rmw1 rmw2 rmw3
  exact ⟨⟨(by simpa using select0), (by simpa using select1),
      (by simpa using select2), (by simpa using select3)⟩,
    sub_eq_zero.mp (by
      simpa only [StoreByteChip.memHigh] using increment),
    ⟨sub_eq_zero.mp (by simpa using rmw0),
      sub_eq_zero.mp (by simpa using rmw1),
      sub_eq_zero.mp (by simpa using rmw2),
      sub_eq_zero.mp rmw3⟩⟩

private def storeByteAddressInput
    (input : StoreByteChip.Inputs (Expression (ZMod p))) :
    AddressOperation.Inputs (Expression (ZMod p)) :=
  ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0],
    input.offset_bit[1], input.offset_bit[2], input.is_real⟩

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem storeByteAddressInput_offsetBit0
    (env : Environment (ZMod p))
    (input : StoreByteChip.Inputs (Expression (ZMod p))) :
    Expression.eval env (storeByteAddressInput input).offset_bit0 =
      Expression.eval env input.offset_bit[0] := rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem storeByteAddressInput_offsetBit1
    (env : Environment (ZMod p))
    (input : StoreByteChip.Inputs (Expression (ZMod p))) :
    Expression.eval env (storeByteAddressInput input).offset_bit1 =
      Expression.eval env input.offset_bit[1] := rfl

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem storeByteAddressInput_offsetBit2
    (env : Environment (ZMod p))
    (input : StoreByteChip.Inputs (Expression (ZMod p))) :
    Expression.eval env (storeByteAddressInput input).offset_bit2 =
      Expression.eval env input.offset_bit[2] := rfl

omit [Fact (2 ^ 25 < p)] in
private theorem storeByteAddress_mem
    (input : Var StoreByteChip.Inputs (ZMod p)) (offset : ℕ) :
    ⟨offset, (AddressOperation.circuit (p := p)).toSubcircuit offset
      (storeByteAddressInput input)⟩ ∈
        ((StoreByteChip.main input).operations offset).subcircuits := by
  simp only [StoreByteChip.main, storeByteAddressInput,
    AddressOperation.circuit, circuit_norm, Nat.add_zero]

omit [Fact (2 ^ 25 < p)] in
/-- SB's full-cell write word is range-canonical before parent-chip soundness is opened.
The proof uses only the exact folded constraints, the two direct Byte pulls, and the grounded
prior Memory word. -/
theorem StoreByteChip.storeValue_isU64_of_constraints
    (env : Environment (ZMod p))
    (constraints :
      ({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } :
        Component (ZMod p)).operations.ConstraintsHold env)
    (guarantees :
      ({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } :
        Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw env)
    (real :
      (({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } :
        Component (ZMod p)).rowInput env).is_real = 1)
    (prior : Word.isU64
      (({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } :
        Component (ZMod p)).rowInput env).memory_access.prev_value) :
    Word.isU64
      (({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } :
        Component (ZMod p)).rowInput env).store_value := by
  let input : Var StoreByteChip.Inputs (ZMod p) := varFromOffset StoreByteChip.Inputs 0
  let offset := size StoreByteChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) := storeByteAddressInput input
  let component : Component (ZMod p) := { circuit := StoreByteChip.circuit, Assumptions := (StoreByteChip.circuit).Assumptions, generation := StoreByteChip.generation }
  have rowConstraints : component.rowOperations.ConstraintsHold env :=
    (Component.constraintsHold_iff env).mp constraints
  have mainConstraints :
      ((StoreByteChip.main input).operations offset).ConstraintsHold env := by
    exact rowConstraints
  have rowGuarantees :
      component.rowOperations.ChannelGuarantees byteChannel.toRaw env :=
    (Component.channelGuarantees_iff env byteChannel.toRaw).mp guarantees
  have mainGuarantees :
      ((StoreByteChip.main input).operations offset).ChannelGuarantees byteChannel.toRaw env := by
    exact rowGuarantees
  have addressConstraints := constraintsHold_generalSubcircuit_of_mem env
    ((StoreByteChip.main input).operations offset) AddressOperation.circuit
    addressInput offset (storeByteAddress_mem input offset) mainConstraints
  have offsetBools :=
    AddressOperation.offsetBits_bool_of_constraints addressInput offset env addressConstraints
  have inputEq : Eval.eval env input = component.rowInput env :=
    eval_varFromOffset_valueFromOffset StoreByteChip.Inputs 0 env
  obtain ⟨evalMemLimbField, evalMemLowField, evalRegisterLowField,
    _evalIncrementField, evalRealField⟩ :=
    StoreByteChip.evalScalarFields input env
  have evalMemLimb :
      Expression.eval env input.mem_limb = (component.rowInput env).mem_limb :=
    evalMemLimbField.trans (congrArg StoreByteChip.Inputs.mem_limb inputEq)
  have evalMemLow :
      Expression.eval env input.mem_limb_low_byte = (component.rowInput env).mem_limb_low_byte :=
    evalMemLowField.trans (congrArg StoreByteChip.Inputs.mem_limb_low_byte inputEq)
  have evalRegisterLow :
      Expression.eval env input.register_low_byte = (component.rowInput env).register_low_byte :=
    evalRegisterLowField.trans (congrArg StoreByteChip.Inputs.register_low_byte inputEq)
  have evalReal :
      Expression.eval env input.is_real = (component.rowInput env).is_real :=
    evalRealField.trans (congrArg StoreByteChip.Inputs.is_real inputEq)
  have byteBounds := StoreByteChip.byteBounds_of_mainGuarantees
    input offset env mainGuarantees (evalReal.trans real)
  obtain ⟨registerLowBound, _registerHighBound, memoryLowBound, memoryHighBound⟩ := byteBounds
  rw [evalRegisterLow] at registerLowBound
  rw [evalMemLow] at memoryLowBound
  rw [evalMemLimb, evalMemLow] at memoryHighBound
  have rawFacts := StoreByteChip.rawFacts_of_mainConstraints
    input (component.rowInput env) offset env inputEq mainConstraints
  obtain ⟨selection, increment, rmw⟩ := rawFacts
  have evalOffsetWord :
      Eval.eval env input.offset_bit = (Eval.eval env input).offset_bit := by
    rw [ProvableStruct.eval_var_eq_eval]
    rfl
  have hmapOffset := evalOffsetWord.trans (congrArg StoreByteChip.Inputs.offset_bit inputEq)
  rw [CircuitType.eval_var_fields] at hmapOffset
  have evalOffset : ∀ i (hi : i < 3),
      Expression.eval env input.offset_bit[i] = (component.rowInput env).offset_bit[i] :=
    fun i hi => by rw [← hmapOffset]; simp only [Vector.getElem_map]
  have bit0 :
      (component.rowInput env).offset_bit[0] = 0 ∨
        (component.rowInput env).offset_bit[0] = 1 := by
    have raw := offsetBools.1
    rw [storeByteAddressInput_offsetBit0 env input, evalOffset 0 (by omega)] at raw
    exact raw
  have bit1 :
      (component.rowInput env).offset_bit[1] = 0 ∨
        (component.rowInput env).offset_bit[1] = 1 := by
    have raw := offsetBools.2.1
    rw [storeByteAddressInput_offsetBit1 env input, evalOffset 1 (by omega)] at raw
    exact raw
  have bit2 :
      (component.rowInput env).offset_bit[2] = 0 ∨
        (component.rowInput env).offset_bit[2] = 1 := by
    have raw := offsetBools.2.2
    rw [storeByteAddressInput_offsetBit2 env input, evalOffset 2 (by omega)] at raw
    exact raw
  exact StoreByteChip.storeValue_isU64_of_mergeFacts
    (component.rowInput env) registerLowBound memoryLowBound
    (by simpa only [StoreByteChip.memHigh] using memoryHighBound)
    (by simpa using selection) (by simpa using increment) (by simpa using rmw)
    bit0 bit1 bit2 prior

omit [Fact (2 ^ 25 < p)] in
theorem StoreByteChip.ramTimestampContract :
    CircuitRamAccessTimestampContract (p := p) (StoreByteChip.circuit (p := p))
      StoreByteChip.rowView
      (fun input cols => some (StoreByteChip.ramAccessView input cols)) := by
  let input : Var StoreByteChip.Inputs (ZMod p) := varFromOffset StoreByteChip.Inputs 0
  let offset := size StoreByteChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
      input.offset_bit[2], input.is_real⟩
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
  · simp only [input, offset, addressInput, readerInput, StoreByteChip.circuit,
      StoreByteChip.main, Readers.MemoryAccess.circuit, AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    constructor <;>
      simp only [input, readerInput, StoreByteChip.circuit, StoreByteChip.rowView,
        StoreByteChip.ramAccessView, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem StoreByteChip.ramAddressContract :
    CircuitRamAddressContract (p := p) (StoreByteChip.circuit (p := p))
      (fun input cols => some (StoreByteChip.ramAccessView input cols))
      (fun input => input.is_real) := by
  let input : Var StoreByteChip.Inputs (ZMod p) := varFromOffset StoreByteChip.Inputs 0
  let offset := size StoreByteChip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
      input.offset_bit[2], input.is_real⟩
  refine .intro offset addressInput ?_ ?_ ?_
  · simp only [input, offset, addressInput, StoreByteChip.circuit, StoreByteChip.main,
      AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    simp only [input, offset, addressInput, StoreByteChip.circuit,
      StoreByteChip.ramAccessView, AddressOperation.alignedValue,
      AddressOperation.circuit, circuit_norm]
    simp only [FormalCircuitBase.output, circuit_norm]
  · intro env
    simp only [input, addressInput, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem StoreByteChip.immutableItypeTimestampContract :
    CircuitImmutableITypeTimestampContract (p := p) (StoreByteChip.circuit (p := p))
      StoreByteChip.rowView := by
  let input : Var StoreByteChip.Inputs (ZMod p) := varFromOffset StoreByteChip.Inputs 0
  let offset := size StoreByteChip.Inputs
  let readerInput : Var Readers.ITypeReaderImmutable.Inputs (ZMod p) :=
    ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high,
      input.state.clk_0_16 + input.state.clk_16_24 * 65536, input.state.pc, 36⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, readerInput, StoreByteChip.circuit, StoreByteChip.main,
      Readers.ITypeReaderImmutable.circuit, circuit_norm]
  · intro env
    constructor <;>
      simp only [input, readerInput, StoreByteChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView, circuit_norm]

theorem storeByteChip_viewOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    (DecodedInstructionRow.toChipRow
      ⟨storeByteChipDescriptor (p := p), physical⟩ data).view =
      circuitRowViewOf StoreByteChip.circuit StoreByteChip.generation StoreByteChip.rowView
        (Environment.fromArray physical data) := by
  chipViewOfDecoded storeByte

theorem storeByteChip_ramAccessOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    decodedRamAccess ⟨storeByteChipDescriptor (p := p), physical⟩ data =
      circuitRamAccessOf StoreByteChip.circuit StoreByteChip.generation StoreByteChip.ramAccessView
        (Environment.fromArray physical data) := by
  chipRamAccessOfDecoded storeByte

theorem storeByteChip_viewClockBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (guarantees : ({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf StoreByteChip.circuit StoreByteChip.generation StoreByteChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    ViewClockBounds (circuitRowViewOf StoreByteChip.circuit StoreByteChip.generation StoreByteChip.rowView
      (Environment.fromArray physical data)) := by
  chipViewClockBoundsEnv storeByte

theorem storeByteChip_timestampBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (guarantees : ({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf StoreByteChip.circuit StoreByteChip.generation StoreByteChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    ImmutableRamTimestampBounds
      (circuitRowViewOf StoreByteChip.circuit StoreByteChip.generation StoreByteChip.rowView
        (Environment.fromArray physical data))
      (circuitRamAccessOf StoreByteChip.circuit StoreByteChip.generation StoreByteChip.ramAccessView
        (Environment.fromArray physical data)) := by
  rw [circuitRowViewOf_eq] at real ⊢
  rw [circuitRamAccessOf_eq]
  exact immutableRamTimestampBounds_of_contracts StoreByteChip.circuit StoreByteChip.generation
    StoreByteChip.rowView StoreByteChip.ramAccessView StoreByteChip.ramTimestampContract
    StoreByteChip.immutableItypeTimestampContract data physical constraints guarantees real

omit [Fact (2 ^ 25 < p)] in
theorem storeByteChip_isRam_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf StoreByteChip.circuit StoreByteChip.generation StoreByteChip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    RamAccessIsRam
      (circuitRamAccessOf StoreByteChip.circuit StoreByteChip.generation StoreByteChip.ramAccessView
        (Environment.fromArray physical data)) := by
  chipIsRamEnv storeByte (fun input => input.is_real)

theorem storeByteChip_viewClockBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeByteChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  chipViewClockBounds storeByte

theorem storeByteChip_timestampBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeByteChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ImmutableRamTimestampBounds (decoded.toChipRow data).view
      (decodedRamAccess decoded data) := by
  chipTimestampBounds storeByte

theorem storeByteChip_isRam
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeByteChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    RamAccessIsRam (decodedRamAccess decoded data) := by
  chipIsRam storeByte

omit [Fact (2 ^ 25 < p)] in
/-- StoreByte's public exposed Memory list evaluates to the immutable RAM/I-type layout. -/
theorem storeByteChip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    ({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } : Component (ZMod p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (immutableRamMemoryInteractions
        (StoreByteChip.rowView
          (Eval.eval env (varFromOffset (F := ZMod p) StoreByteChip.Inputs 0))
          (Eval.eval env ((StoreByteChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) StoreByteChip.Inputs 0)
            (size StoreByteChip.Inputs))))
        (StoreByteChip.ramAccessView
          (Eval.eval env (varFromOffset (F := ZMod p) StoreByteChip.Inputs 0))
          (Eval.eval env ((StoreByteChip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) StoreByteChip.Inputs 0)
            (size StoreByteChip.Inputs))))).map TypedInteraction.raw := by
  chipMemoryValues p storeByte immutableRamMemoryInteractions
  simp only [ramPriorMessage, ramPushMessage, rtypePriorMessage, rtypeReadBackMessage,
    StoreByteChip.rowView, StoreByteChip.ramAccessView, AddressOperation.alignedValue,
    Circuits.Types.ITypeReader.toAdapterView, StoreByteChip.circuit, circuit_norm]
  simp only [FormalCircuitBase.output, circuit_norm]

/-- Lift StoreByte's evaluated six-message list to the folded decoded-row boundary. -/
theorem storeByteChip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = storeByteChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      immutableRamMemoryInteractions (decoded.toChipRow data).view
        (decodedRamAccess decoded data) := by
  chipTypedMemoryInteractions p storeByte immutableRamMemoryInteractions

/-- StoreByte instantiates the authenticated immutable RAM/I-type interaction shape. -/
noncomputable def storeByteChip_immutableRamMemoryInteractionShape :
    ImmutableRamMemoryInteractionShape (storeByteChipDescriptor (p := p)) where
  access := decodedRamAccess
  access_eq := by
    chipShapeAccessEq
  interactions := storeByteChip_typedMemoryInteractions_eq

end

variable [Fact (2 ^ 25 < p)]

private theorem storeByteChip_storeMemoryGroundingData_of_eq
    (chip : SupportedChip p) (shape : ImmutableRamMemoryInteractionShape chip)
    (chipEq : chip = storeByteChipDescriptor (p := p))
    (shapeEq : HEq shape
      (storeByteChip_immutableRamMemoryInteractionShape (p := p))) :
    StoreMemoryChipGroundingData chip shape := by
  subst chip
  cases shapeEq
  constructor
  · exact rfl
  · exact storeByteChip_viewClockBounds
  · exact storeByteChip_timestampBounds
  · exact storeByteChip_isRam
  · chip_field_rfl storeByteChipDescriptor (p := p)
  · chip_field_rfl storeByteChipDescriptor (p := p)
  · intro decoded data hchip real spec
    chip_subst storeByteChipDescriptor (p := p)
    let env := Environment.fromArray physical data
    let input := circuitRowInputOf (p := p) StoreByteChip.circuit StoreByteChip.generation env
    let cols := circuitRowOutputOf (p := p) StoreByteChip.circuit StoreByteChip.generation env
    have decodedSpec :
        ((storeByteChipDescriptor (p := p)).decodeRow data physical).chipSpec data :=
      spec
    have concreteSpec : StoreByteChip.Spec input cols data := by
      simpa only [input, cols, env] using
        storeByteSpec_of_decoded data physical decodedSpec
    have concreteReal : (StoreByteChip.rowView input cols).is_real = 1 := by
      simpa only [storeByteChip_viewOf_decoded, circuitRowViewOf_eq_typed,
        input, cols, env] using real
    have facts := storeByteChip_storeFacts input cols data concreteReal concreteSpec
    simpa only [storeByteChip_immutableRamMemoryInteractionShape,
      storeByteChip_viewOf_decoded, storeByteChip_ramAccessOf_decoded,
      circuitRowViewOf_eq_typed, circuitRamAccessOf_eq_typed, input, cols, env] using facts
  · intro proverData decoded hchip staticInputs real program decode memory
    have pulled := immutableRamPulledWords_isU64_of_shape
      storeByteChip_immutableRamMemoryInteractionShape decoded proverData hchip real memory
    have rowConstraints := staticInputs.constraints
    have byteG := staticInputs.byte
    chip_subst storeByteChipDescriptor (p := p)
    chip_base_immediate storeByteChip_viewOf_decoded, StoreByteChip.circuit,
      StoreByteChip.rowView
    have prior : Word.isU64
        (circuitRowInputOf StoreByteChip.circuit StoreByteChip.generation env).memory_access.prev_value := by
      have priorAccess : Word.isU64
          (circuitRamAccessOf StoreByteChip.circuit StoreByteChip.generation
            StoreByteChip.ramAccessView env).priorValue := by
        simpa only [storeByteChip_immutableRamMemoryInteractionShape,
          storeByteChip_ramAccessOf_decoded, env] using pulled.1
      rw [circuitRamAccessOf_eq_typed] at priorAccess
      simpa only [StoreByteChip.ramAccessView] using priorAccess
    have realInput :
        (circuitRowInputOf StoreByteChip.circuit StoreByteChip.generation env).is_real = 1 := by
      change
        ((DecodedInstructionRow.mk storeByteChipDescriptor physical).toChipRow
          proverData).view.is_real = 1 at real
      rw [storeByteChip_viewOf_decoded, circuitRowViewOf_eq_typed] at real
      simpa only [StoreByteChip.rowView] using real
    rw [storeByteChipDescriptor_table] at rowConstraints byteG
    have priorPhysical : Word.isU64
        (({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } :
          Component (ZMod p)).rowInput env).memory_access.prev_value := by
      rw [← circuitRowInputOf_eq_component]
      exact prior
    have realPhysical :
        (({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } :
          Component (ZMod p)).rowInput env).is_real = 1 := by
      rw [← circuitRowInputOf_eq_component]
      exact realInput
    have storeValuePhysical : Word.isU64
        (({ circuit := StoreByteChip.circuit (p := p), Assumptions := (StoreByteChip.circuit (p := p)).Assumptions, generation := StoreByteChip.generation } :
          Component (ZMod p)).rowInput env).store_value :=
      StoreByteChip.storeValue_isU64_of_constraints
        env rowConstraints byteG realPhysical priorPhysical
    have storeValue : Word.isU64
        (circuitRowInputOf StoreByteChip.circuit StoreByteChip.generation env).store_value := by
      rw [circuitRowInputOf_eq_component]
      exact storeValuePhysical
    have assumptions :=
      storeByteAssumptions_env env proverData base immediate' storeValue
    exact (storeByteChipDescriptor_assumptions_iff env).mpr assumptions
  · exact storeByteChipDescriptor_rdGuard
  · intro proverData decoded hchip staticInputs real guard program decode
      openInputs state operands sourceA pulls
    have programSpec := staticInputs.programRowSpec real
    chip_subst storeByteChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input := circuitRowInputOf (p := p) StoreByteChip.circuit StoreByteChip.generation env
    let cols := circuitRowOutputOf (p := p) StoreByteChip.circuit StoreByteChip.generation env
    have concreteAssumptions : StoreByteChip.Assumptions input proverData :=
      (storeByteChipDescriptor_assumptions_iff env).mp openInputs.assumptions
    obtain ⟨baseBound, immediateBound, _storeBound⟩ := concreteAssumptions
    have pcBound : input.state.pc[0].val < 2 ^ 16 := by
      have bound := programSpec.2.1
      change
        ((DecodedInstructionRow.mk storeByteChipDescriptor physical).toChipRow
          proverData).view.state.pc[0].val < 2 ^ 16 at bound
      rw [storeByteChip_viewOf_decoded, circuitRowViewOf_eq_typed] at bound
      simpa only [input, cols, StoreByteChip.rowView] using bound
    have sourceAInput :
        ∀ idx : BitVec 5, (idx.toNat : ZMod p) = input.adapter.op_a →
          state.get_reg? idx =
            some (Word.toBitVec64 input.adapter.op_a_memory.prev_value) := by
      unfold SourceAValueBound at sourceA
      rw [storeByteChip_viewOf_decoded, circuitRowViewOf_eq_typed] at sourceA
      simpa only [input, cols, StoreByteChip.rowView,
        Circuits.Types.ITypeReader.toAdapterView] using sourceA
    refine storeByteAdvanceReady_of_decoded proverData physical program state ?_
    change StoreByteChip.AdvanceReady input cols program state
    exact ⟨sourceAInput, baseBound, immediateBound, pcBound⟩

/-- StoreByte's residue for the shared genuine-store constructor. -/
theorem storeByteChip_storeMemoryGroundingData :
    StoreMemoryChipGroundingData
      (storeByteChipDescriptor (p := p))
      storeByteChip_immutableRamMemoryInteractionShape :=
  storeByteChip_storeMemoryGroundingData_of_eq
    storeByteChipDescriptor storeByteChip_immutableRamMemoryInteractionShape rfl (HEq.rfl)

/-- **The StoreByte bundle instance**, assembled by the shared store constructor. -/
theorem storeByteChip_groundingContracts :
    ChipGroundingContracts (storeByteChipDescriptor (p := p)) :=
  storeByteChip_storeMemoryGroundingData.toContracts

end SP1Clean.Soundness
