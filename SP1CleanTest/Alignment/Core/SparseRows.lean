module

meta import SP1Clean.Proofs.Completeness.SparseRows
meta import SP1CleanTest.Core.SparseTape
public import SP1Clean.Proofs.Completeness.SparseRows
import SP1CleanTest.Core.SparseTape

/-! # Actual chip routes, full RAM words and predecessor times across a mixed host tape -/

public section

namespace SP1CleanTest.Alignment.Core.SparseRows
open SP1Clean SP1Clean.Semantics SP1Clean.TraceGen SP1CleanTest.Core.SparseTape

def observed (result : SparseTape.CompiledTape) : Bool :=
  let routes := result.rows.map fun row => match row with
    | .ordinary r => some r.routed.id
    | .syscall .. => none
  let memory := result.rows.flatMap fun row => match row with
    | .syscall .. => []
    | .ordinary r => r.stamped.filter (·.touch.slot == .ram)
  let bytes : BitVec 64 := 0x0807060504030201
  routes == [some .addi, none, some .loadDouble, some .storeDouble, some .branch, some .jal, some .jalr, some .aluX0] &&
    memory.map (·.previous) == [1010, 1010] && memory.map (·.touch.pulled) == [bytes, 0] &&
    memory.map (·.touch.pushed) == [bytes, bytes] && result.frontier (.ram 8750) == 1274 &&
    result.frontier (.ram 8751) == 1282 && result.frontier (.reg 0) == 1317 &&
    SP1CleanTest.Core.SparseTape.observed result.final

/-- The HINT_READ pads one extra word, giving both subsequent RAM records the host timestamp.
LD copies its source word and SD replaces the padded zero word in the adjacent cell. -/
example : (SparseTape.compileRows? policy image.program source AccessFrontier.initial tape).any observed = true := by native_decide

end SP1CleanTest.Alignment.Core.SparseRows
