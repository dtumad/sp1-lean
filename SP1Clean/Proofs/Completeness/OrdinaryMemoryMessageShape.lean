import SP1Clean.Soundness.WriteRegisterPredecessors

/-! # Exact Memory records of every original ordinary chip

The original typed ledger determines both sides, including every repeated register,
the optional immediate operand, and the complete RAM transfer. The A write is kept
in its physical position at the end on writing rows and first on read-back rows.
-/

namespace SP1Clean.TraceGen.OrdinaryMemory
open Circuit Air.Flat Channels Semantics Soundness
open WriteProbe.OrdinarySources
private abbrev F := ZMod SP1Prime

/-- These physical instruction shapes republish their prior A register as a read. -/
def readsA : InstructionChipId → Bool
  | .branch | .aluX0 | .loadX0 | .storeByte | .storeHalf | .storeWord | .storeDouble => true
  | _ => false

/-- All real register posts in their actual original order. -/
def registerPosts (id : InstructionChipId) (v : Trace.RowView F) : List (MemoryMsg F) :=
  let sourceB := if v.adapter.imm_b = 0 then [rtypeReadBackMessage v v.adapter.op_b[0] v.adapter.op_b_memory 3] else []
  let sourceC := if v.adapter.imm_c = 0 then [rtypeReadBackMessage v v.adapter.op_c[0] v.adapter.op_c_memory 2] else []
  if readsA id then rtypeReadBackMessage v v.adapter.op_a v.adapter.op_a_memory 4 :: (sourceB ++ sourceC)
  else sourceB ++ sourceC ++ [rtypeWriteMessage v]

/-- Include the original RAM record only on instruction shapes carrying a RAM access. -/
noncomputable def opened (row : DecodedInstructionRow SP1Prime) (data : ProverData F) : List (MemoryMsg F) :=
  let chip := row.toChipRow data
  chip.ramAccess.toList.map ramPriorMessage ++ registerPriors chip.view

/-- All original instruction posts. Word replacement is the generated output of the native AIR. -/
noncomputable def posted (id : InstructionChipId) (row : DecodedInstructionRow SP1Prime) (data : ProverData F) : List (MemoryMsg F) :=
  let chip := row.toChipRow data
  chip.ramAccess.toList.map (ramPushMessage chip.view) ++ registerPosts id chip.view

private theorem selected {α : Type} {r i : α} {c : F} {l : α} (binary : c = 0 ∨ c = 1)
    (reg : c = 0 → l = r) (imm : c = 1 → l = i) :
    l = if c = 0 then r else i := by
  rcases binary with h | h
  · simpa only [h, ite_true] using reg h
  · simpa only [h, one_ne_zero, ite_false] using imm h

/-- Reuse the active memory shapes for both immediate settings of the ALU adapter. -/
private theorem dynamic {row : DecodedInstructionRow SP1Prime} {data : ProverData F}
    (v : Trace.RowView F) (viewEq : (row.toChipRow data).view = v)
    (binary : v.adapter.imm_c = 0 ∨ v.adapter.imm_c = 1)
    (empty : (row.toChipRow data).ramAccess = none) (b : v.adapter.imm_b = 0)
    (a : Bool) (id : InstructionChipId) (aEq : readsA id = a)
    (priors : row.consumedMemoryMessages data = if v.adapter.imm_c = 0 then
      [rtypePriorMessage v v.adapter.op_a v.adapter.op_a_memory,
       rtypePriorMessage v v.adapter.op_b[0] v.adapter.op_b_memory,
       rtypePriorMessage v v.adapter.op_c[0] v.adapter.op_c_memory]
      else [rtypePriorMessage v v.adapter.op_a v.adapter.op_a_memory,
            rtypePriorMessage v v.adapter.op_b[0] v.adapter.op_b_memory])
    (posts : row.producedMemoryMessages data =
      let aBack := rtypeReadBackMessage v v.adapter.op_a v.adapter.op_a_memory 4
      let bBack := rtypeReadBackMessage v v.adapter.op_b[0] v.adapter.op_b_memory 3
      let cBack := rtypeReadBackMessage v v.adapter.op_c[0] v.adapter.op_c_memory 2
      let write := rtypeWriteMessage v
      if v.adapter.imm_c = 0 then (if a then [aBack, bBack, cBack] else [bBack, cBack, write])
      else (if a then [aBack, bBack] else [bBack, write])) :
    row.consumedMemoryMessages data = opened row data ∧
      row.producedMemoryMessages data = posted id row data := by
  constructor
  · rw [priors]
    simp only [opened, empty, Option.toList_none, List.map_nil, List.nil_append, viewEq, registerPriors]
    change _ = _ ++ (if v.adapter.imm_b = 0 then _ else _) ++ (if v.adapter.imm_c = 0 then _ else _)
    rcases binary with h | h <;> simp [h, b]
  · rw [posts]
    simp only [posted, empty, Option.toList_none, List.map_nil, List.nil_append, viewEq]
    change _ = registerPosts id v
    cases a <;> rcases binary with h | h <;> simp [registerPosts, aEq, b, h]

/-- Structural equality with the two actual physical typed lists, preserving multiplicities.
The selector is binary on active generated inputs even for immediate-capable ALU chips. -/
theorem active (id : InstructionChipId) (row : DecodedInstructionRow SP1Prime) (data : ProverData F)
    (registered : row.chip = supportedChipFor id)
    (checked : row.chip.table.operations.ConstraintsHold (row.environment data))
    (real : (row.toChipRow data).view.is_real = 1)
    (binary : (row.toChipRow data).view.adapter.imm_c = 0 ∨ (row.toChipRow data).view.adapter.imm_c = 1) :
    row.consumedMemoryMessages data = opened row data ∧ row.producedMemoryMessages data = posted id row data := by
  obtain ⟨chip,cells⟩ := row
  dsimp only at registered
  subst chip
  cases id with
  | add =>
    constructor
    · exact (consumedMemoryMessages_eq_of_rtypeShape addChip_rtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_rtypeShape addChip_rtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | sub =>
    constructor
    · exact (consumedMemoryMessages_eq_of_rtypeShape subChip_rtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_rtypeShape subChip_rtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | subw =>
    constructor
    · exact (consumedMemoryMessages_eq_of_rtypeShape subwChip_rtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_rtypeShape subwChip_rtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | mul =>
    constructor
    · exact (consumedMemoryMessages_eq_of_rtypeShape mulChip_rtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_rtypeShape mulChip_rtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | divRem =>
    constructor
    · exact (consumedMemoryMessages_eq_of_rtypeShape divRemChip_rtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_rtypeShape divRemChip_rtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | addi =>
    constructor
    · exact (consumedMemoryMessages_eq_of_itypeShape addiChip_itypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_itypeShape addiChip_itypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | jalr =>
    constructor
    · exact (consumedMemoryMessages_eq_of_itypeShape jalrChip_itypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_itypeShape jalrChip_itypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | branch =>
    constructor
    · exact (consumedMemoryMessages_eq_of_immutableItypeShape branchChip_immutableItypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_immutableItypeShape branchChip_immutableItypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | jal =>
    constructor
    · exact (consumedMemoryMessages_eq_of_jtypeShape jalChip_jtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_jtypeShape jalChip_jtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | uType =>
    constructor
    · exact (consumedMemoryMessages_eq_of_jtypeShape uTypeChip_jtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_jtypeShape uTypeChip_jtypeMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | loadByte =>
    constructor
    · exact (consumedMemoryMessages_eq_of_loadShape loadByteChip_loadMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_loadShape loadByteChip_loadMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | loadHalf =>
    constructor
    · exact (consumedMemoryMessages_eq_of_loadShape loadHalfChip_loadMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_loadShape loadHalfChip_loadMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | loadWord =>
    constructor
    · exact (consumedMemoryMessages_eq_of_loadShape loadWordChip_loadMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_loadShape loadWordChip_loadMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | loadDouble =>
    constructor
    · exact (consumedMemoryMessages_eq_of_loadShape loadDoubleChip_loadMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_loadShape loadDoubleChip_loadMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | loadX0 =>
    constructor
    · exact (consumedMemoryMessages_eq_of_immutableRamShape loadX0Chip_immutableRamMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_immutableRamShape loadX0Chip_immutableRamMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | storeByte =>
    constructor
    · exact (consumedMemoryMessages_eq_of_immutableRamShape storeByteChip_immutableRamMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_immutableRamShape storeByteChip_immutableRamMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | storeHalf =>
    constructor
    · exact (consumedMemoryMessages_eq_of_immutableRamShape storeHalfChip_immutableRamMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_immutableRamShape storeHalfChip_immutableRamMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | storeWord =>
    constructor
    · exact (consumedMemoryMessages_eq_of_immutableRamShape storeWordChip_immutableRamMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_immutableRamShape storeWordChip_immutableRamMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | storeDouble =>
    constructor
    · exact (consumedMemoryMessages_eq_of_immutableRamShape storeDoubleChip_immutableRamMemoryInteractionShape _ _ rfl real).trans (by rfl)
    · exact (producedMemoryMessages_eq_of_immutableRamShape storeDoubleChip_immutableRamMemoryInteractionShape _ _ rfl real).trans (by rfl)
  | addw =>
    apply dynamic _ rfl binary rfl rfl false _ rfl
    · exact selected binary (consumedMemoryMessages_eq_of_aluType_register addwChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
        (consumedMemoryMessages_eq_of_aluType_immediate addwChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
    · exact selected binary (producedMemoryMessages_eq_of_aluType_register addwChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
        (producedMemoryMessages_eq_of_aluType_immediate addwChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
  | bitwise =>
    apply dynamic _ rfl binary rfl rfl false _ rfl
    · exact selected binary (consumedMemoryMessages_eq_of_aluType_register bitwiseChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
        (consumedMemoryMessages_eq_of_aluType_immediate bitwiseChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
    · exact selected binary (producedMemoryMessages_eq_of_aluType_register bitwiseChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
        (producedMemoryMessages_eq_of_aluType_immediate bitwiseChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
  | lt =>
    apply dynamic _ rfl binary rfl rfl false _ rfl
    · exact selected binary (consumedMemoryMessages_eq_of_aluType_register ltChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
        (consumedMemoryMessages_eq_of_aluType_immediate ltChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
    · exact selected binary (producedMemoryMessages_eq_of_aluType_register ltChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
        (producedMemoryMessages_eq_of_aluType_immediate ltChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
  | shiftLeft =>
    apply dynamic _ rfl binary rfl rfl false _ rfl
    · exact selected binary (consumedMemoryMessages_eq_of_aluType_register shiftLeftChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
        (consumedMemoryMessages_eq_of_aluType_immediate shiftLeftChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
    · exact selected binary (producedMemoryMessages_eq_of_aluType_register shiftLeftChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
        (producedMemoryMessages_eq_of_aluType_immediate shiftLeftChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
  | shiftRight =>
    apply dynamic _ rfl binary rfl rfl false _ rfl
    · exact selected binary (consumedMemoryMessages_eq_of_aluType_register shiftRightChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
        (consumedMemoryMessages_eq_of_aluType_immediate shiftRightChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
    · exact selected binary (producedMemoryMessages_eq_of_aluType_register shiftRightChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
        (producedMemoryMessages_eq_of_aluType_immediate shiftRightChip_aluTypeMemoryInteractionShape.constrained _ _ rfl checked real)
  | aluX0 =>
    apply dynamic _ rfl binary rfl rfl true _ rfl
    · exact selected binary (consumedMemoryMessages_eq_of_immutableAlu_register aluX0Chip_immutableALUTypeMemoryInteractionShape _ _ rfl real)
        (consumedMemoryMessages_eq_of_immutableAlu_immediate aluX0Chip_immutableALUTypeMemoryInteractionShape _ _ rfl real)
    · exact selected binary (producedMemoryMessages_eq_of_immutableAlu_register aluX0Chip_immutableALUTypeMemoryInteractionShape _ _ rfl real)
        (producedMemoryMessages_eq_of_immutableAlu_immediate aluX0Chip_immutableALUTypeMemoryInteractionShape _ _ rfl real)

end SP1Clean.TraceGen.OrdinaryMemory
