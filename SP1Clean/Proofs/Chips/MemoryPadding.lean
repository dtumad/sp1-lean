module

import SP1Clean.FormalModel.TraceGen.Inputs
import SP1Clean.Native.Readers.ITypeReaderImmutable
import SP1Clean.Native.Readers.ITypeReader
import SP1Clean.Native.Readers.MemoryAccess
import SP1Clean.Native.Readers.CPUState

/-! # Proving the common inactive memory-reader contract at the registered zero row -/

public section

namespace SP1Clean

/-- Discharge the register, address and range contracts of the all-zero inactive memory row. -/
scoped macro (name := memoryPadding) "memory_padding" : tactic => `(tactic| (
  simp [SP1Clean.Readers.CPUState.Spec, SP1Clean.Readers.CPUState.sequential,
    SP1Clean.Readers.MemoryAccess.Spec,
    SP1Clean.Readers.ITypeReader.Spec, SP1Clean.Readers.ITypeReaderImmutable.Spec,
    SP1Clean.Readers.RegisterAccessCols.Spec, SP1Clean.Readers.RegisterAccessTimestamp.Spec,
    SP1Clean.TraceGen.zeroITypeReaderCols, SP1Clean.TraceGen.zeroAccessCols,
    SP1Clean.TraceGen.zeroMemoryAccessCols, SP1Clean.Word.toNat, SP1Clean.Word.isU64_zero]))

end SP1Clean
