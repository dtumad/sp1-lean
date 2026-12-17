module

meta import SP1Clean.Semantics.Execution.ControlSnapshot
public import SP1Clean.Semantics.Execution.ControlSnapshot

/-! # Finite control-transfer replay -/

public section

namespace SP1CleanTest.Core.ControlSnapshot
open SP1Clean.Semantics LeanRV64D

def source : SailSnapshot where
  registers := (((∅ : SailRegisterFile.Map).insert Register.PC 65536).insert Register.x1 65545).insert Register.minstret 41
  memory := ⟨[(70000, 42)]⟩

/-- JALR reads its original source register even when it also writes the link there. -/
example : (source.controlRetire? 65536 (.JALR (0, .Regidx 1, .Regidx 1))).any (fun final =>
    final.registers.get? Register.PC == some 65544 && final.skeleton.get_reg? 1 == some 65540 &&
    final.registers.get? Register.minstret == some 42 && final.memory.read 70000 == 42) = true := by native_decide

/-- A branch with an unselected misaligned offset retires when it falls through. Selecting the
same offset traps, as does a JAL to that address even when the link is discarded. -/
example :
    (source.controlRetire? 65536 (.BTYPE (2, .Regidx 0, .Regidx 1, .BEQ))).any
      (fun final => final.registers.get? Register.PC == some 65540) = true ∧
    (source.controlRetire? 65536 (.BTYPE (2, .Regidx 0, .Regidx 1, .BNE))).isNone = true ∧
    (source.controlRetire? 65536 (.JAL (2, .Regidx 0))).isNone = true := by native_decide

end SP1CleanTest.Core.ControlSnapshot
