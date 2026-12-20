module

meta import SP1Clean.Proofs.Completeness.SparseInstructionTables
meta import SP1CleanTest.Core.SparseTape
import SP1Clean.Proofs.Completeness.SparseInstructionTables
import SP1CleanTest.Core.SparseTape

/-! # Executing the 26 installed instruction-table generators on the heterogeneous tape -/

public section

open Clean

namespace SP1CleanTest.Alignment.Core.SparseInstructionTables
open SP1Clean SP1Clean.Semantics SP1Clean.TraceGen SP1Clean.Soundness SP1CleanTest.Core.SparseTape

def observed : Bool := (SparseTape.compileRows? policy image.program source AccessFrontier.initial tape).any fun result =>
  result.instructionTables?.any fun tables =>
    let ordinary := InstructionChipId.all.map fun id => (tables.ordinary id).table.length
    let loads := (tables.ordinary .loadDouble).table.map fun cells =>
      valueFromOffset LoadDoubleChip.Inputs 0 (Environment.fromArray cells (tables.ordinary .loadDouble).data)
    let calls := tables.ecall.table.map fun row => syscallEventOfRow (HostCallLedger.input (Environment.fromArray row tables.ecall.data))
    ordinary.sum == 7 && loads.map (fun r => Word.toNat r.memory_access.prev_value) == [0x0807060504030201] &&
      loads.map (fun r => r.memory_access.access_timestamp.prev_low.val) == [1010] &&
      (tables.ordinary .divRem).table.isEmpty && calls.map (·.clock) == [1009] &&
      calls.map (·.rawCode) == [241] && calls.map (·.arg1) == [70000]

/-- All 25 ordinary tables and the ECALL table can be evaluated on the finite fixture. The live host
row decodes from its generated field cells, and unvisited instruction tables retain zero height. -/
example : observed = true := by native_decide

end SP1CleanTest.Alignment.Core.SparseInstructionTables
