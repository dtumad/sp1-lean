module

import SP1Clean.FormalModel.TraceGen.InstructionCompiler
import SP1Clean.Native.Readers.ITypeReaderImmutable
import SP1Clean.Semantics.Specs.U16MSB
import SP1Clean.Native.Readers.ITypeReader
import SP1Clean.Native.Readers.MemoryAccess
import SP1Clean.Native.Readers.CPUState

/-! # Proving the common inactive memory-reader contract at the registered zero row -/

public section

namespace SP1Clean

/-- Discharge the register, address and range contracts of the all-zero inactive memory row. -/
scoped macro (name := memoryPadding) "memory_padding" : tactic => `(tactic| (
  unfold SP1Clean.Word.isU64 SP1Clean.Readers.CPUState.Spec SP1Clean.Readers.MemoryAccess.Spec
  first | unfold SP1Clean.Readers.ITypeReader.Spec | unfold SP1Clean.Readers.ITypeReaderImmutable.Spec
  unfold SP1Clean.Readers.RegisterAccessCols.Spec SP1Clean.Readers.RegisterAccessTimestamp.Spec
  try unfold SP1Clean.U16MSBOperation.Spec
  unfold SP1Clean.Word.isU64
  repeat' apply And.intro
  all_goals decide +kernel))

end SP1Clean
