module

meta import SP1Clean.Export.BootPayloadTerminal
meta import SP1Clean.Export.BootQueueTerminal
meta import SP1CleanTest.Alignment.Core.LocalAssertion
import SP1Clean.Export.BootPayloadTerminal
public import SP1Clean.Export.BootQueueTerminal
import SP1CleanTest.Alignment.Core.LocalAssertion

/-! # Terminal counter checks on honest and forged assignments -/

public section

open Clean

namespace SP1CleanTest.Core.BootTerminals
open Circuit Gadgets SP1Clean SP1Clean.Export

-- Empty and exactly aligned buffers both contribute an extra word.
private def tape := ByteChunks.pack (p := SP1Prime) 14 [[], [1,2,3,4,5,6,7,8], [0,9]]
example : BootQueueCounts.counts tape = (4, 3) := by native_decide
example : BootQueueCounts.counts (ByteChunks.pack (p := SP1Prime) 0 []) = (0, 0) := by native_decide

-- At a vacant or register slot even a nonzero source byte contributes nothing.
example : checkLocal BootRamLanes.lane (0, 255, 0) = true := by native_decide
example : checkLocal BootRamLanes.lane (0, 255, 1) = false := by native_decide
example : checkLocal BootRamLanes.lane (1, 0, 1) = false := by native_decide
example : checkLocal BootRamLanes.lane (1, 255, 1) = true := by native_decide
example : checkLocal BootRamLanes.lane (1, 255, 0) = false := by native_decide

private def addition (a b total : Nat) : Bool :=
  checkLocal AddressSum.circuit
    (⟨Address.ofNat a, Address.ofNat b, Address.ofNat total⟩ : AddressSum.Inputs SP1Field)

-- The same scalar in the base field can denote a different allocation limit.
example : ((SP1Prime - 1 : Nat) : SP1Field) + 3 = 2 := by native_decide
example : addition (SP1Prime - 1) 3 (SP1Prime + 2) = true := by native_decide
example : addition (SP1Prime - 1) 3 2 = false := by native_decide
example : addition (2^48 - 1) 1 0 = false := by native_decide

-- The semantic statement rejects this wrapped total even with arbitrary slack and carries.
theorem rejects_field_wrap : ¬ BootTotals.Delta BootWordCheck.coordinate AddressSum.Spec (SP1Prime-1) 0
    [0] [((SP1Prime-1 : Nat) : SP1Field), 3] (Address.ofNat 2) := by
  have h := BootTotals.delta_iff (limit := SP1Prime-1) (base := 0) (result := SP1Prime+2)
    (ds := [0]) (cs := [SP1Prime-1, 3]) (by decide) (by decide)
    (by simp [SP1Prime]) (by simp [SP1Prime]) (by decide) (Address.ofNat 2)
  rw [show ([((SP1Prime-1 : Nat) : SP1Field), 3] : List SP1Field) =
    [SP1Prime-1, 3].map (fun k : Nat => (k : SP1Field)) by simp]
  exact fun ok => (by decide : ¬ SP1Prime+2 ≤ SP1Prime-1) (h.mp ok).2.1

end SP1CleanTest.Core.BootTerminals
