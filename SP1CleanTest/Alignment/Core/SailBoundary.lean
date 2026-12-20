module

meta import SP1Clean.Soundness.HostSailBoundary
meta import SP1CleanTest.Alignment.Support.LocalCoreFixture
meta import SP1CleanTest.Core.ComponentExport
import SP1Clean.Soundness.HostSailBoundary
public import SP1CleanTest.Alignment.Support.LocalCoreFixture
import SP1CleanTest.Core.ComponentExport

/-! # Target Sail fields checked by the real verifier subcircuit

The ADD fixture supplies a complete initialized source. These checks execute the new circuit's
assertions, including its actual public-field equations. Missing zero-valued GPRs are kept distinct
from their Memory projection, and range tests precede field conversion.
-/

public section

open Clean

namespace SP1CleanTest.Alignment.Core.SailBoundary

open Circuit Air.Flat SP1Clean SP1Clean.Semantics LeanRV64D

private def image := SP1CleanTest.Core.LocalCore.Fixture.image
def source := SP1CleanTest.Core.LocalCore.Fixture.source
def header := SP1CleanTest.Core.LocalCore.Fixture.publicInput

def target : ExecutionSnapshot :=
  { source with
    sail := { source.sail with registers := (source.sail.registers.insert .x1 123).insert .PC 65540 }
    clock := 17 }

def check (target : ExecutionSnapshot) (input : SP1PublicIO SP1Field := header) : Bool :=
  (SP1CleanTest.Core.LocalCore.Fixture.evaluate image source
    (SP1CleanTest.Core.ComponentExport.component (SP1Clean.SailBoundary.circuit source target)) (toElements input).toList []).1

/-- The outgoing ADD state supplies the existing header's real PC/clock and preserves its frame. -/
theorem activeAcceptance : check target = true := by native_decide

/-- An empty segment preserves arbitrary initialized register/runtime values. -/
theorem identityAcceptance : check source
    { header with final_clk_0_16 := 9, final_pc0 := 0, is_execution_shard := 0 } = true := by
  native_decide

/-- An unchanged timestamp binds the full optional retirement count and next PC. -/
theorem identityBookkeepingMutations :
    let input := { header with final_clk_0_16 := 9, final_pc0 := 0, is_execution_shard := 0 }
    let counter := (source.sail.registers.get? Register.minstret : Option (BitVec 64)).getD 0
    let next := (source.sail.registers.get? Register.nextPC : Option (BitVec 64)).getD 0
    [check { source with sail.registers := source.sail.registers.insert .minstret (counter + 1) } input,
     check { source with sail.registers := source.sail.registers.erase .minstret } input,
     check { source with sail.registers := source.sail.registers.insert .nextPC (next + 2 ^ 48) } input] =
      [false, false, false] := by native_decide

/-- Swapping the flags of a running identity and an active step violates both public statements. -/
theorem executionFlagMutations :
    check source { header with final_clk_0_16 := 9, final_pc0 := 0, is_execution_shard := 1 } = false ∧
    check target { header with is_execution_shard := 0 } = false := by native_decide

def missingZero : ExecutionSnapshot :=
  { target with sail := { target.sail with registers := target.sail.registers.erase .x31 } }

/-- The missing zero-valued GPR is invisible to the Memory projection but rejected by this circuit. -/
theorem missingPresence :
    missingZero.sail.memorySnapshot.registers = target.sail.memorySnapshot.registers ∧
      check missingZero = false := by native_decide

/-- Preserved CSRs, key presence, runtime, canonical endpoints and pre-field bounds are enforced. -/
theorem mutations :
    [check missingZero,
     check { target with sail := { target.sail with registers := target.sail.registers.erase .mtvec } },
     check { target with sail := { target.sail with registers := target.sail.registers.erase .PC } },
     check { target with sail := { target.sail with registers := target.sail.registers.insert .mcountinhibit 1 } },
     check { target with sail := { target.sail with cycleCount := target.sail.cycleCount + 1 } },
     check { target with sail := { target.sail with output := target.sail.output.push "changed" } },
     check { target with clock := 18 },
     check { target with sail := { target.sail with registers := target.sail.registers.insert .PC 65544 } },
     check { target with sail := { target.sail with registers := target.sail.registers.insert .PC (65540 + 2 ^ 48) } },
     check { target with clock := target.clock + SP1Prime * 2 ^ 24 }] = List.replicate 10 false := by
  native_decide

end SP1CleanTest.Alignment.Core.SailBoundary
