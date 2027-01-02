import SP1CleanTest.Alignment.Core.BootProtocol
import SP1CleanTest.Alignment.Core.ByteMutation

/-! # Replay the two ELF branches and check a weighted byte mutation

Fixed challenges exercise the implementations. They cannot establish the
probability premise in the companion proof in BootRelease.lean.
-/

def main : IO Unit := do
  unless SP1CleanTest.Core.ByteMutation.check () do
    throw (IO.userError "SP1Byte mutation regression failed")
  IO.println "PASS weighted SP1Byte mutation"
  SP1CleanTest.Core.BootElf.Protocol.run
