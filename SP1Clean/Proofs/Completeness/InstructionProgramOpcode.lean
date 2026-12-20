module

public import SP1Clean.Proofs.Completeness.InstructionProgramPass

/-! # Recovering the native opcode at a generated instruction row

The registered chip either hardwires an opcode, receives it directly, or computes it
from a family of selectors. The event compiler supplies those selectors from its
canonical native opcode route.
-/

public section

open Clean

namespace SP1Clean.TraceGen.InstructionProgram

open SP1Clean.Semantics
open Circuit Air.Flat Soundness Channels InstalledInstructionTables

/-- Opcode represented by the literal input columns of each native instruction chip. -/
@[expose] def inputOpcode : (id : InstructionChipId) → (installedInstruction id).Input SP1Field → SP1Field
  | .add, _ => 0
  | .addi, _ => 1
  | .addw, _ => 19
  | .sub, _ => 2
  | .subw, _ => 20
  | .bitwise, r => r.isXor * 3 + r.isOr * 4 + r.isAnd * 5
  | .lt, r => r.isSlt * 9 + r.isSltu * 10
  | .shiftLeft, r => r.isSll * 6 + r.isSllw * 21
  | .shiftRight, r => r.isSrl * 7 + r.isSra * 8 + r.isSrlw * 22 + r.isSraw * 23
  | .jal, _ => 46
  | .jalr, _ => 47
  | .branch, r => r.isBeq * 40 + r.isBne * 41 + r.isBlt * 42 + r.isBge * 43 + r.isBltu * 44 + r.isBgeu * 45
  | .uType, r => r.is_auipc * 48 + (1-r.is_auipc) * 49
  | .loadByte, r => r.is_lb * 29 + r.is_lbu * 32
  | .loadHalf, r => r.is_lh * 30 + r.is_lhu * 33
  | .loadWord, r => r.is_lw * 31 + r.is_lwu * 34
  | .loadDouble, _ => 35
  | .loadX0, r => LoadX0Chip.opcodeVal r
  | .storeByte, _ => 36
  | .storeHalf, _ => 37
  | .storeWord, _ => 38
  | .storeDouble, _ => 39
  | .mul, r => r.isMul * 11 + r.isMulh * 12 + r.isMulhu * 13 + r.isMulhsu * 14 + r.isMulw * 24
  | .divRem, r =>
    let f := DivRemChip.selectorFlags r.selectors
    f[1] * 16 + f[3] * 18 + f[0] * 15 + f[2] * 17 + f[4] * 25 + f[5] * 27 + f[6] * 26 + f[7] * 28
  | .aluX0, r => r.opcode

/-- Routing the event to this chip fixes the value selected by its input flags. -/
theorem packed_opcode (id : InstructionChipId) (e : id.Event)
    (route : opcode id e ∈ id.route.opcodes.map Opcode.toNat) :
    inputOpcode id (activeInput id e) = (opcode id e : SP1Field) := by
  cases id
  case add =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [0] at route
    exact (congrArg (Nat.cast (R := SP1Field)) (List.mem_singleton.mp route)).symm
  case addi =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [1] at route
    exact (congrArg (Nat.cast (R := SP1Field)) (List.mem_singleton.mp route)).symm
  case addw =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [19] at route
    exact (congrArg (Nat.cast (R := SP1Field)) (List.mem_singleton.mp route)).symm
  case sub =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [2] at route
    exact (congrArg (Nat.cast (R := SP1Field)) (List.mem_singleton.mp route)).symm
  case subw =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [20] at route
    exact (congrArg (Nat.cast (R := SP1Field)) (List.mem_singleton.mp route)).symm
  case bitwise =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [3,4,5] at route
    simp only [List.mem_cons,List.not_mem_nil,or_false] at route
    change inputOpcode .bitwise _ = (e.opcode : SP1Field)
    rcases route with h | h | h
    all_goals simp [inputOpcode, activeInput, ALUTypeEvent.toBitwiseInputs, bitwiseFlags, h]
  case lt =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [9,10] at route
    simp only [List.mem_cons,List.not_mem_nil,or_false] at route
    change inputOpcode .lt _ = (e.opcode : SP1Field)
    rcases route with h | h
    all_goals simp [inputOpcode, activeInput, ALUTypeEvent.toLtInputs, ltFlags, h]
  case shiftLeft =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [6,21] at route
    simp only [List.mem_cons,List.not_mem_nil,or_false] at route
    change inputOpcode .shiftLeft _ = (e.opcode : SP1Field)
    rcases route with h | h
    all_goals simp [inputOpcode, activeInput, ALUTypeEvent.toShiftLeftInputs, shiftLeftFlags, h]
  case shiftRight =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [7,8,22,23] at route
    simp only [List.mem_cons,List.not_mem_nil,or_false] at route
    change inputOpcode .shiftRight _ = (e.opcode : SP1Field)
    rcases route with h | h | h | h
    all_goals simp [inputOpcode, activeInput, ALUTypeEvent.toShiftRightInputs, shiftRightFlags, h]
  case jal =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [46] at route
    exact (congrArg (Nat.cast (R := SP1Field)) (List.mem_singleton.mp route)).symm
  case jalr =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [47] at route
    exact (congrArg (Nat.cast (R := SP1Field)) (List.mem_singleton.mp route)).symm
  case branch =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [40,41,42,43,44,45] at route
    simp only [List.mem_cons,List.not_mem_nil,or_false] at route
    change inputOpcode .branch _ = (e.opcode : SP1Field)
    rcases route with h | h | h | h | h | h
    all_goals simp [inputOpcode, activeInput, ITypeEvent.toBranchInputs, branchFlags, h]
  case uType =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [48,49] at route
    simp only [List.mem_cons,List.not_mem_nil,or_false] at route
    change inputOpcode .uType _ = (e.opcode : SP1Field)
    rcases route with h | h
    all_goals simp [inputOpcode, activeInput, JTypeEvent.toUTypeInputs, h]
  case loadByte =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [29,32] at route
    simp only [List.mem_cons,List.not_mem_nil,or_false] at route
    change inputOpcode .loadByte _ = (e.opcode : SP1Field)
    rcases route with h | h
    all_goals simp [inputOpcode, activeInput, MemoryEvent.toLoadByteInputs, h]
  case loadHalf =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [30,33] at route
    simp only [List.mem_cons,List.not_mem_nil,or_false] at route
    change inputOpcode .loadHalf _ = (e.opcode : SP1Field)
    rcases route with h | h
    all_goals simp [inputOpcode, activeInput, MemoryEvent.toLoadHalfInputs, h]
  case loadWord =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [31,34] at route
    simp only [List.mem_cons,List.not_mem_nil,or_false] at route
    change inputOpcode .loadWord _ = (e.opcode : SP1Field)
    rcases route with h | h
    all_goals simp [inputOpcode, activeInput, MemoryEvent.toLoadWordInputs, h]
  case loadDouble =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [35] at route
    exact (congrArg (Nat.cast (R := SP1Field)) (List.mem_singleton.mp route)).symm
  case loadX0 =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [29,32,30,33,31,34,35] at route
    simp only [List.mem_cons,List.not_mem_nil,or_false] at route
    change inputOpcode .loadX0 _ = (e.opcode : SP1Field)
    rcases route with h | h | h | h | h | h | h
    all_goals simp [inputOpcode, activeInput, MemoryEvent.toLoadX0Inputs, LoadX0Chip.opcodeVal, h]
  case storeByte =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [36] at route
    exact (congrArg (Nat.cast (R := SP1Field)) (List.mem_singleton.mp route)).symm
  case storeHalf =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [37] at route
    exact (congrArg (Nat.cast (R := SP1Field)) (List.mem_singleton.mp route)).symm
  case storeWord =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [38] at route
    exact (congrArg (Nat.cast (R := SP1Field)) (List.mem_singleton.mp route)).symm
  case storeDouble =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [39] at route
    exact (congrArg (Nat.cast (R := SP1Field)) (List.mem_singleton.mp route)).symm
  case mul =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [11,12,13,14,24] at route
    simp only [List.mem_cons,List.not_mem_nil,or_false] at route
    change inputOpcode .mul _ = (e.opcode : SP1Field)
    rcases route with h | h | h | h | h
    all_goals simp [inputOpcode, activeInput, RTypeEvent.toMulInputs, mulFlags, h]
  case divRem =>
    change e.opcode ∈ _ at route
    change e.opcode ∈ [15,16,17,18,25,26,27,28] at route
    simp only [List.mem_cons,List.not_mem_nil,or_false] at route
    change inputOpcode .divRem _ = (e.opcode : SP1Field)
    rcases route with h | h | h | h | h | h | h | h
    all_goals simp [inputOpcode, activeInput, RTypeEvent.toDivRemInputs, DivRemChip.selectorFlags, divRemSelectors, h]
  case aluX0 => rfl

end SP1Clean.TraceGen.InstructionProgram
