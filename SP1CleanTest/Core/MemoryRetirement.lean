module

meta import SP1Clean.Semantics.Execution.MemoryRetirement
public import SP1Clean.Semantics.Execution.MemoryRetirement

/-! # Sparse RAM retirement at every released memory width -/

public section

namespace SP1CleanTest.Core.MemoryRetirement
open SP1Clean.Semantics LeanRV64D

def source : SailSnapshot where
  registers := ((((∅ : SailRegisterFile.Map).insert Register.PC 65536).insert Register.x1 70000).insert
    Register.x2 0x8887868584838281).insert Register.minstret 5
  memory := ⟨[(70000, 0x81), (70001, 0x82), (70002, 0x83), (70003, 0x84), (70004, 0x85),
    (70005, 0x86), (70006, 0x87), (70007, 0x88), (69999, 19), (70008, 23)]⟩

private def load (width : word_width) (unsigned : Bool) (rd : BitVec 5 := 2) (offset : BitVec 12 := 0) :=
  source.memoryRetire? 65536 (.LOAD (offset, .Regidx 1, .Regidx rd, unsigned, width))

private def loaded (width : word_width) (unsigned : Bool) (expected : BitVec 64) :=
  (load width unsigned).any fun s => s.skeleton.get_reg? 2 == some expected &&
    s.registers.get? Register.PC == some 65540 && s.registers.get? Register.minstret == some 6

example : loaded 1 false (-127) && loaded 1 true 0x81 && loaded 2 false 0xffffffffffff8281 &&
    loaded 2 true 0x8281 && loaded 4 false 0xffffffff84838281 && loaded 4 true 0x84838281 &&
    loaded 8 false 0x8887868584838281 := by native_decide

private def stored (width : word_width) (s : SailSnapshot) (expected : List (BitVec 8)) :=
  (s.memoryRetire? 65536 (.STORE (0, .Regidx 2, .Regidx 1, width))).any fun final =>
    final.memory.readBytes 70000 8 == expected && final.memory.read 69999 == 19 && final.memory.read 70008 == 23

example : let s := { source with memory := ⟨[(69999, 19), (70008, 23)]⟩ }
    stored 1 s [129,0,0,0,0,0,0,0] && stored 2 s [129,130,0,0,0,0,0,0] &&
    stored 4 s [129,130,131,132,0,0,0,0] && stored 8 s [129,130,131,132,133,134,135,136] := by native_decide

example : (load 8 false 0).any (fun s => s.skeleton.get_reg? 0 == some 0) &&
    (load 8 false 0 1).isNone &&
    (source.memoryRetire? 65536 (.STORE (0, .Regidx 2, .Regidx 0, 1))).isNone := by native_decide

end SP1CleanTest.Core.MemoryRetirement
