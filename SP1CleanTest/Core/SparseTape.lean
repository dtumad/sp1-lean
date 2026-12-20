module

meta import SP1Clean.FormalModel.Shard
meta import SP1Clean.Semantics.Execution.SparseTape
public import SP1Clean.Semantics.Execution.SparseTape
public import SP1Clean.FormalModel.Shard
public import SP1Clean.Math.SP1Field

/-! # Sparse replay across a host call, ordinary RAM, branches and jumps -/

public section

namespace SP1CleanTest.Core.SparseTape
open SP1Clean SP1Clean.Semantics SP1Clean.Machine LeanRV64D

/-- Guest program covering a hint read, a RAM copy, a taken branch and linked jumps. -/
@[expose] def image : ProgramImage where
  entry := 65536
  rom := [(65536, 0x00500093), (65540, 0x73), (65544, 0x00053103), (65548, 0x00253423),
    (65552, 0x00000463), (65560, 0x008000ef), (65564, 0x00508013), (65568, 0x00008067)]
  image := [(80000, 42)]

/-- Start of the segment with an eight-byte hint, existing output and a wrapping instruction counter. -/
@[expose] def source : ExecutionSnapshot where
  sail := {
    registers := (((((configuredState 65536).regs.insert Register.x5 241).insert Register.x10 70000).insert
      Register.x11 8).insert Register.nextPC 80000).insert Register.minstret (-1)
    memory := image.initialMemory
    cycleCount := 29
    output := #["prior Sail output"] }
  host := { io.hints := [[1, 2, 3, 4, 5, 6, 7, 8]], stdout := [11] }
  clock := 1001

/-- The native shard policy for this guest image and the SP1 field. -/
@[expose] def policy := FormalModel.Shard.policy SP1Prime image
private def call : CoreSyscallEvent := ⟨1009, 65540, 65544, 241, 70000, 8, 241⟩
/-- Eight retirements with the HINT_READ call in the second position. -/
def tape : List ExecutionEvent := [.ordinary, .syscall call, .ordinary, .ordinary, .ordinary,
  .ordinary, .ordinary, .ordinary]

theorem source_valid : ExecutionSourceValid image source :=
  (checkExecutionSource_iff _ _).mp (by native_decide)

/-- Check the post-segment clock, control flow, copied bytes, drained hint and retained output. -/
@[expose] def observed (final : ExecutionSnapshot) : Bool :=
  final.clock == 1321 && final.sail.registers.get? Register.PC == some 65568 &&
    final.sail.registers.get? Register.nextPC == some 65568 && final.sail.skeleton.get_reg? 1 == some 65564 &&
    final.sail.skeleton.get_reg? 2 == some 0x0807060504030201 && final.sail.skeleton.get_reg? 0 == some 0 &&
    final.sail.registers.get? Register.minstret == some 6 && final.sail.memory.readBytes 70008 8 == [1,2,3,4,5,6,7,8] &&
    final.sail.memory.read 80000 == 42 && final.host.io.hints.isEmpty && final.host.stdout == [11] &&
    final.sail.cycleCount == 29 && final.sail.output == #["prior Sail output"]

/-- HINT_READ supplies the bytes consumed by LD and copied by SD. BEQ skips an absent word.
JAL writes the link used by JALR. The final ADDI discards its destination and the counter wraps. -/
theorem mixed_replay : (source.replayNative? policy image.program tape).any observed = true := by native_decide

/-- Invalid event labels, executing ECALL as an ordinary instruction, and misphased nonempty
tapes fail. An empty segment still represents identity at the same misphased boundary. -/
example : let shifted := { source with clock := 1000 }
    (source.replayNative? policy image.program [.ordinary, .ordinary]).isNone &&
    (source.replayNative? policy image.program [.ordinary, .syscall { call with result := 0 }]).isNone &&
    (shifted.replayNative? policy image.program [.ordinary]).isNone &&
    (shifted.replayNative? policy image.program []).isSome := by native_decide

end SP1CleanTest.Core.SparseTape
