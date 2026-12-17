import SP1Clean.Proofs.Completeness.InstructionProgramOpcode

/-! # Physical instruction Program messages -/

namespace SP1Clean.TraceGen.InstructionProgram

open SP1Clean.Semantics
open Circuit Air.Flat Soundness Channels InstalledInstructionTables
private abbrev F := ZMod SP1Prime
private abbrev installed := ProtectedOrdinaryReceipt.component (p := SP1Prime)

private noncomputable def viewOpcode (id : InstructionChipId) (env : Environment F) : F :=
  let chip := supportedChipFor (p := SP1Prime) id
  (chip.kind.view ((installed id).rowInput env) (chip.table.rowOutput env)).opcode

private theorem projected_opcode (id : InstructionChipId) (env : Environment F) (direct : id ≠ .divRem) :
    viewOpcode id env = inputOpcode id ((installed id).rowInput env) := by
  cases id
  case add => rfl
  case addi => rfl
  case addw => rfl
  case sub => rfl
  case subw => rfl
  case bitwise =>
    let v := varFromOffset (F := F) BitwiseChip.Inputs 0
    let off := size BitwiseChip.Inputs
    have fromInput : (installed .bitwise).rowInput env = Eval.eval env v := (eval_varFromOffset_valueFromOffset ..).symm
    have fromOutput : (supportedChipFor (p := SP1Prime) .bitwise).table.rowOutput env = Eval.eval env ((BitwiseChip.circuit (p := SP1Prime)).output v off) := by
      change (({ circuit := BitwiseChip.circuit (p := SP1Prime), Assumptions := (BitwiseChip.circuit (p := SP1Prime)).Assumptions, generation := BitwiseChip.generation } : Component F).rowOutput env) = _
      simp only [v, off, Component.rowOutput, circuit_norm]
    change (let cs := (supportedChipFor (p := SP1Prime) .bitwise).table.rowOutput env; cs.is_xor * 3 + cs.is_or * 4 + cs.is_and * 5) =
      (let rs := (installed .bitwise).rowInput env; rs.isXor * 3 + rs.isOr * 4 + rs.isAnd * 5)
    rw [fromInput,fromOutput]
    change (let cs := Eval.eval env ((BitwiseChip.elaborated (p := SP1Prime)).output v off); cs.is_xor * 3 + cs.is_or * 4 + cs.is_and * 5) = _
    simp only [v,off,circuit_norm]
  case lt =>
    let v := varFromOffset (F := F) LtChip.Inputs 0
    let off := size LtChip.Inputs
    have fromInput : (installed .lt).rowInput env = Eval.eval env v := (eval_varFromOffset_valueFromOffset ..).symm
    have fromOutput : (supportedChipFor (p := SP1Prime) .lt).table.rowOutput env = Eval.eval env ((LtChip.circuit (p := SP1Prime)).output v off) := by
      change (({ circuit := LtChip.circuit (p := SP1Prime), Assumptions := (LtChip.circuit (p := SP1Prime)).Assumptions, generation := LtChip.generation } : Component F).rowOutput env) = _
      simp only [v, off, Component.rowOutput, circuit_norm]
    change (let cs := (supportedChipFor (p := SP1Prime) .lt).table.rowOutput env; cs.is_slt * 9 + cs.is_sltu * 10) =
      (let rs := (installed .lt).rowInput env; rs.isSlt * 9 + rs.isSltu * 10)
    rw [fromInput,fromOutput]
    change (let cs := Eval.eval env ((LtChip.elaborated (p := SP1Prime)).output v off); cs.is_slt * 9 + cs.is_sltu * 10) = _
    simp only [v,off,circuit_norm]
  case shiftLeft =>
    let v := varFromOffset (F := F) ShiftLeftChip.Inputs 0
    let off := size ShiftLeftChip.Inputs
    have fromInput : (installed .shiftLeft).rowInput env = Eval.eval env v := (eval_varFromOffset_valueFromOffset ..).symm
    have fromOutput : (supportedChipFor (p := SP1Prime) .shiftLeft).table.rowOutput env = Eval.eval env ((ShiftLeftChip.circuit (p := SP1Prime)).output v off) := by
      change (({ circuit := ShiftLeftChip.circuit (p := SP1Prime), Assumptions := (ShiftLeftChip.circuit (p := SP1Prime)).Assumptions, generation := ShiftLeftChip.generation } : Component F).rowOutput env) = _
      simp only [v, off, Component.rowOutput, circuit_norm]
    change (let cs := (supportedChipFor (p := SP1Prime) .shiftLeft).table.rowOutput env; cs.is_sll * 6 + cs.is_sllw * 21) =
      (let rs := (installed .shiftLeft).rowInput env; rs.isSll * 6 + rs.isSllw * 21)
    rw [fromInput,fromOutput]
    change (let cs := Eval.eval env ((ShiftLeftChip.elaborated (p := SP1Prime)).output v off); cs.is_sll * 6 + cs.is_sllw * 21) = _
    simp only [ShiftLeftChip.directOutput_eq,v,off,circuit_norm]
  case shiftRight =>
    let v := varFromOffset (F := F) ShiftRightChip.Inputs 0
    let off := size ShiftRightChip.Inputs
    have fromInput : (installed .shiftRight).rowInput env = Eval.eval env v := (eval_varFromOffset_valueFromOffset ..).symm
    have fromOutput : (supportedChipFor (p := SP1Prime) .shiftRight).table.rowOutput env = Eval.eval env ((ShiftRightChip.circuit (p := SP1Prime)).output v off) := by
      change (({ circuit := ShiftRightChip.circuit (p := SP1Prime), Assumptions := (ShiftRightChip.circuit (p := SP1Prime)).Assumptions, generation := ShiftRightChip.generation } : Component F).rowOutput env) = _
      simp only [v, off, Component.rowOutput, circuit_norm]
    change (let cs := (supportedChipFor (p := SP1Prime) .shiftRight).table.rowOutput env; cs.is_srl * 7 + cs.is_sra * 8 + cs.is_srlw * 22 + cs.is_sraw * 23) =
      (let rs := (installed .shiftRight).rowInput env; rs.isSrl * 7 + rs.isSra * 8 + rs.isSrlw * 22 + rs.isSraw * 23)
    rw [fromInput,fromOutput]
    change (let cs := Eval.eval env ((ShiftRightChip.elaborated (p := SP1Prime)).output v off); cs.is_srl * 7 + cs.is_sra * 8 + cs.is_srlw * 22 + cs.is_sraw * 23) = _
    simp only [ShiftRightChip.directOutput_eq,v,off,circuit_norm]
  case jal => rfl
  case jalr => rfl
  case branch =>
    let v := varFromOffset (F := F) BranchChip.Inputs 0
    let off := size BranchChip.Inputs
    have fromInput : (installed .branch).rowInput env = Eval.eval env v := (eval_varFromOffset_valueFromOffset ..).symm
    have fromOutput : (supportedChipFor (p := SP1Prime) .branch).table.rowOutput env = Eval.eval env ((BranchChip.circuit (p := SP1Prime)).output v off) := by
      change (({ circuit := BranchChip.circuit (p := SP1Prime), Assumptions := (BranchChip.circuit (p := SP1Prime)).Assumptions, generation := BranchChip.generation } : Component F).rowOutput env) = _
      simp only [v, off, Component.rowOutput, circuit_norm]
    change (let cs := (supportedChipFor (p := SP1Prime) .branch).table.rowOutput env; cs.is_beq * 40 + cs.is_bne * 41 + cs.is_blt * 42 + cs.is_bge * 43 + cs.is_bltu * 44 + cs.is_bgeu * 45) =
      (let rs := (installed .branch).rowInput env; rs.isBeq * 40 + rs.isBne * 41 + rs.isBlt * 42 + rs.isBge * 43 + rs.isBltu * 44 + rs.isBgeu * 45)
    rw [fromInput,fromOutput]
    change (let cs := Eval.eval env ((BranchChip.elaborated (p := SP1Prime)).output v off); cs.is_beq * 40 + cs.is_bne * 41 + cs.is_blt * 42 + cs.is_bge * 43 + cs.is_bltu * 44 + cs.is_bgeu * 45) = _
    simp only [v,off,circuit_norm]
  case uType => rfl
  case loadByte => rfl
  case loadHalf => rfl
  case loadWord => rfl
  case loadDouble => rfl
  case loadX0 => rfl
  case storeByte => rfl
  case storeHalf => rfl
  case storeWord => rfl
  case storeDouble => rfl
  case mul =>
    let v := varFromOffset (F := F) MulChip.Inputs 0
    let off := size MulChip.Inputs
    have fromInput : (installed .mul).rowInput env = Eval.eval env v := (eval_varFromOffset_valueFromOffset ..).symm
    have fromOutput : (supportedChipFor (p := SP1Prime) .mul).table.rowOutput env = Eval.eval env ((MulChip.circuit (p := SP1Prime)).output v off) := by
      change (({ circuit := MulChip.circuit (p := SP1Prime), Assumptions := (MulChip.circuit (p := SP1Prime)).Assumptions, generation := MulChip.generation } : Component F).rowOutput env) = _
      simp only [v, off, Component.rowOutput, circuit_norm]
    change (let cs := (supportedChipFor (p := SP1Prime) .mul).table.rowOutput env; cs.is_mul * 11 + cs.is_mulh * 12 + cs.is_mulhu * 13 + cs.is_mulhsu * 14 + cs.is_mulw * 24) =
      (let rs := (installed .mul).rowInput env; rs.isMul * 11 + rs.isMulh * 12 + rs.isMulhu * 13 + rs.isMulhsu * 14 + rs.isMulw * 24)
    rw [fromInput,fromOutput]
    change (let cs := Eval.eval env ((MulChip.elaborated (p := SP1Prime)).output v off); cs.is_mul * 11 + cs.is_mulh * 12 + cs.is_mulhu * 13 + cs.is_mulhsu * 14 + cs.is_mulw * 24) = _
    simp only [v,off,circuit_norm]
  case divRem => exact (direct rfl).elim
  case aluX0 =>
    have eq := aluX0ViewOf_opcode env
    rw [eval_varFromOffset_valueFromOffset] at eq
    exact eq

private theorem selected_sum {cols : DivRemChip.Columns F} {c : DivRemContract.Case}
    (selected : DivRemContract.Selected cols c) :
    cols.is_div + cols.is_divu + cols.is_rem + cols.is_remu + cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw = 1 := by
  have hDiv := selected.flag_eq .div
  have hDivu := selected.flag_eq .divu
  have hRem := selected.flag_eq .rem
  have hRemu := selected.flag_eq .remu
  have hDivw := selected.flag_eq .divw
  have hRemw := selected.flag_eq .remw
  have hDivuw := selected.flag_eq .divuw
  have hRemuw := selected.flag_eq .remuw
  cases c <;>
    simp [DivRemContract.Case.flag] at hDiv hDivu hRem hRemu hDivw hRemw hDivuw hRemuw <;>
    simp [hDiv, hDivu, hRem, hRemu, hDivw, hRemw, hDivuw, hRemuw]

private theorem divRem_projected (env : Environment F) {c : DivRemContract.Case}
    (selected : DivRemContract.Selected (Soundness.DivRemChip.physicalCols env) c) :
    viewOpcode .divRem env = inputOpcode .divRem ((installed .divRem).rowInput env) := by
  let v := varFromOffset (F := F) DivRemChip.Inputs 0
  let off := size DivRemChip.Inputs
  let cols := Soundness.DivRemChip.physicalCols env
  have sum := selected_sum selected
  have inputEq : (installed .divRem).rowInput env = Eval.eval env v :=
    (eval_varFromOffset_valueFromOffset ..).symm
  have outputEq : cols = Eval.eval env ((DivRemChip.circuit (p := SP1Prime)).output v off) := by
    simp only [cols, Soundness.DivRemChip.physicalCols, Component.rowOutput, v, off, circuit_norm]
  rw [DivRemChip.circuit_output_eq] at outputEq
  have hDiv : cols.is_div = ((installed .divRem).rowInput env).selectors[0] := by
    rw [outputEq, DivRemChip.eval_divRemCols_isDiv_verifier, CircuitType.eval_expr,
      DivRemChip.populatedRowAt_isDiv_eq, inputEq]
    simp only [v, circuit_norm]
  have hRem : cols.is_rem = ((installed .divRem).rowInput env).selectors[1] := by
    rw [outputEq, DivRemChip.eval_divRemCols_isRem_verifier, CircuitType.eval_expr,
      DivRemChip.populatedRowAt_isRem_eq, inputEq]
    simp only [v, circuit_norm]
  have hRemu : cols.is_remu = ((installed .divRem).rowInput env).selectors[2] := by
    rw [outputEq, DivRemChip.eval_divRemCols_isRemu_verifier, CircuitType.eval_expr,
      DivRemChip.populatedRowAt_isRemu_eq, inputEq]
    simp only [v, circuit_norm]
  have hDivw : cols.is_divw = ((installed .divRem).rowInput env).selectors[3] := by
    rw [outputEq, DivRemChip.eval_divRemCols_isDivw_verifier, CircuitType.eval_expr,
      DivRemChip.populatedRowAt_isDivw_eq, inputEq]
    simp only [v, circuit_norm]
  have hRemw : cols.is_remw = ((installed .divRem).rowInput env).selectors[4] := by
    rw [outputEq, DivRemChip.eval_divRemCols_isRemw_verifier, CircuitType.eval_expr,
      DivRemChip.populatedRowAt_isRemw_eq, inputEq]
    simp only [v, circuit_norm]
  have hDivuw : cols.is_divuw = ((installed .divRem).rowInput env).selectors[5] := by
    rw [outputEq, DivRemChip.eval_divRemCols_isDivuw_verifier, CircuitType.eval_expr,
      DivRemChip.populatedRowAt_isDivuw_eq, inputEq]
    simp only [v, circuit_norm]
  have hRemuw : cols.is_remuw = ((installed .divRem).rowInput env).selectors[6] := by
    rw [outputEq, DivRemChip.eval_divRemCols_isRemuw_verifier, CircuitType.eval_expr,
      DivRemChip.populatedRowAt_isRemuw_eq, inputEq]
    simp only [v, circuit_norm]
  change DivRemContract.encodedOpcode cols = _
  simp only [DivRemContract.encodedOpcode, inputOpcode, DivRemChip.selectorFlags, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  rw [hDiv, hRem, hRemu, hDivw, hRemw, hDivuw, hRemuw] at sum ⊢
  linear_combination 16 * sum

private theorem selected_of_spec (env : Environment F) (spec : (installed .divRem).Spec env)
    (real : ((installed .divRem).rowInput env).is_real = 1) :
    ∃ c, DivRemContract.Selected (Soundness.DivRemChip.physicalCols env) c := by
  have out : (installed .divRem).rowOutput env = (supportedChipFor .divRem).table.rowOutput env := rfl
  rw [Component.Spec, out] at spec
  change DivRemChip.Spec ((installed .divRem).rowInput env) ((supportedChipFor .divRem).table.rowOutput env) env.data at spec
  exact spec.2.selection real

private theorem divRem_assumptions (e : InstructionChipId.divRem.Event) (data : ProverData F) :
    (installed .divRem).circuit.Assumptions (activeInput .divRem e) data :=
  ⟨wordOfNat_isU64 _, wordOfNat_isU64 _⟩

private theorem divRem_opcode (e : InstructionChipId.divRem.Event)
    (valid : InstructionChipId.divRem.Valid e) (data : ProverData F) (hint : ProverHint F) :
    let cells := (installed .divRem).buildRow (activeInput .divRem e) data hint
    let env := Environment.fromArray cells data
    viewOpcode .divRem env = inputOpcode .divRem ((installed .divRem).rowInput env) := by
  intro cells env
  let input := activeInput .divRem e
  have spec : (installed .divRem).Spec env := ((installed .divRem).buildRow_spec_requirements input data hint
    ((compiler .divRem).active_valid e valid data hint)
    (divRem_assumptions e data)).1
  have real : ((installed .divRem).rowInput env).is_real = 1 := by
    rw [show (installed .divRem).rowInput env = input from (installed .divRem).rowInput_buildRow ..]
    rfl
  obtain ⟨c, selected⟩ := selected_of_spec env spec real
  exact divRem_projected env selected

/-- Every generated, routed ordinary instruction row carries its complete event Program message. -/
theorem active_payload (id : InstructionChipId) (e : id.Event) (valid : id.Valid e)
    (route : opcode id e ∈ id.route.opcodes.map Opcode.toNat)
    (gen evaluation : ProverData F) (hint : ProverHint F) :
    programPayload id evaluation ((installed id).buildRow (activeInput id e) gen hint) = message id e := by
  let cells := (installed id).buildRow (activeInput id e) gen hint
  let env := Environment.fromArray cells gen
  let view := ((supportedChipFor id).decodeRow gen cells).view
  have physical : viewOpcode id env = inputOpcode id ((installed id).rowInput env) := by
    by_cases direct : id = .divRem
    · subst id
      exact divRem_opcode e valid gen hint
    · exact projected_opcode id env direct
  rw [show (installed id).rowInput env = activeInput id e from (installed id).rowInput_buildRow ..,
    packed_opcode id e route] at physical
  have op : view.opcode = ((fields id e).opcode : F) := physical
  have parts := active_parts id e gen gen hint
  change (view.state.pc, view.adapter) = _ at parts
  obtain ⟨pc, adapter⟩ := Prod.mk.inj parts
  change programMessageOfView (((supportedChipFor id).decodeRow evaluation cells).view) = _
  rw [SupportedChip.decodeRow_setData _ evaluation gen]
  change programMessageOfView view = _
  simp only [programMessageOfView, message, Fields.message, pc, adapter, op]

end SP1Clean.TraceGen.InstructionProgram
