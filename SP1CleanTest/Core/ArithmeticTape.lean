import SP1Clean.Semantics.Execution.ArithmeticTape
import SP1Clean.Math.SP1Field

/-! # Executing interleaved arithmetic and HINT_READ from sparse input bytes -/

namespace SP1CleanTest.Core.ArithmeticTape
open SP1Clean SP1Clean.Semantics SP1Clean.Machine SP1Clean.Soundness.Target LeanRV64D

private def image : ProgramImage where
  entry := 65536
  rom := [(65536, 0x00500093), (65540, 0x73), (65544, 0x00508013)]
  image := []

private def source : ExecutionSnapshot where
  sail := {
    registers := (((((((∅ : SailRegisterFile.Map).insert Register.PC 65536).insert
      Register.x5 241).insert Register.x10 70000).insert Register.x11 8).insert
      Register.nextPC 80000).insert Register.minstret (-1)).insert Register.x1 0
    memory := ⟨[(80000, 42)]⟩
    cycleCount := 29
    output := #["prior Sail output"] }
  host := { io.hints := [[1, 2, 3, 4, 5, 6, 7, 8]], stdout := [11] }
  clock := 1001

private def policy : HostPolicy := ⟨⟨image.readOnly, NativeLayout.guestMemory⟩, SP1Prime⟩
private def call : CoreSyscallEvent := ⟨1009, 65540, 65544, 241, 70000, 8, 241⟩

/-- The two generated ADDI actions surround a genuine eight-byte output from HINT_READ. The
last ADDI discards its write to x0, and the retiring counter wraps across the first instruction. -/
example : (source.replayArithmetic? policy image.program [.ordinary, .syscall call, .ordinary]).any (fun final =>
    final.clock == 1281 && final.sail.registers.get? Register.PC == some 65548 &&
    final.sail.registers.get? Register.nextPC == some 65548 && final.sail.skeleton.get_reg? 1 == some 5 &&
    final.sail.skeleton.get_reg? 0 == some 0 && final.sail.registers.get? Register.minstret == some 1 &&
    final.sail.memory.readBytes 70000 8 == [1, 2, 3, 4, 5, 6, 7, 8] && final.sail.memory.read 80000 == 42 &&
    final.host.io.hints.isEmpty && final.host.stdout == [11] && final.sail.cycleCount == 29 &&
    final.sail.output == #["prior Sail output"]) = true := by native_decide

/-- An ECALL cannot impersonate ordinary retirement, and forged host results fail during replay. -/
example :
    (source.replayArithmetic? policy image.program [.ordinary, .ordinary]).isNone = true ∧
    (source.replayArithmetic? policy image.program [.ordinary, .syscall { call with result := 0 }]).isNone = true := by
  native_decide

end SP1CleanTest.Core.ArithmeticTape
