module

import BootTables

/-! # From success above the error threshold to a release witness for the same tape

The two layouts may have different capacities. The file and tape agree.
-/

open SP1Clean.Semantics SP1Clean.FormalModel SP1Clean.Export
open SP1Clean.Export.BootExecution SP1Clean.Export.BootTables

example {policy : Packed.Policy} {elf : ElfBootClaim}
    (s : Practical.Setup policy elf) (hs : List Bytes)
    (above : s.ReferenceAboveError (fun w => s.suffix w = hs)) :
    ∃ v, (Public.extract releaseLayout).wit elf () () v = hs ∧
      (Public.system releaseLayout).satisfies elf () () v := by
  have run := s.executes_of_above hs ((s.same_tapes hs).mpr above)
  exact (Public.elf_executes_iff elf s.preset hs).mp run
