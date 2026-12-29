import SP1CleanTest.Alignment.Core.BootProtocol
import SP1CleanTest.Alignment.Core.ByteMutation

/-! Run the weighted-byte mutation and the two full-disclosure ELF replays. -/

def main : IO Unit := do
  unless SP1CleanTest.Core.ByteMutation.check () do
    throw (IO.userError "SP1Byte mutation regression failed")
  IO.println "PASS weighted SP1Byte mutation"
  SP1CleanTest.Core.BootElf.Protocol.run
