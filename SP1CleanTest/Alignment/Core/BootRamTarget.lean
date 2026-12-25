module

meta import SP1Clean.Export.BootRamTarget
meta import SP1CleanTest.Alignment.Core.LocalAssertion
import SP1CleanTest.Alignment.Core.LocalAssertion
public import SP1Clean.Export.BootRamTarget
import ToClean.Air.EnsembleCheck

/-! # Independent checks on the public RAM provider

One nonzero byte in an otherwise empty image creates three real intervals,
one occupied padding row and one spare slot. The tests isolate what is
authenticated by the lane checks, the shape circuit and the edge ledger.
-/

public section

open Clean

namespace SP1CleanTest.Core.BootRamTarget
open Air.Flat Circuit SP1Clean SP1Clean.Semantics SP1Clean.FinalMemoryChange SP1Clean.Export
open SP1Clean.Export.BootRamShape

def edit (v : SP1Field) : BootRamBytes.Input 1 SP1Field :=
  let old := ((BootChangeSource.bank zeroSnapshot)[32]!).2
  let bytes : BootRamBytes.Witness SP1Field :=
    ⟨PrivateRamByte.populateWindow 0, Vector.replicate 8 0, #v[0, v, 0, 0, 0, 0, 0, 0]⟩
  ((#v[live (.ram 0, 0x700)], #v[old]), #v[bytes])

private def bank (b : BitVec 8) : BootRamShape.Input 5 SP1Field :=
  (#v[1, 1, 1, 1, 0],
    #v[active ⟨0, 1, 0⟩, active ⟨1, 2, b⟩, active ⟨2, 2^48, 0⟩, blank, blank])

private def inspect {n m : Nat} (x : BootRamBytes.Input n SP1Field) (y : BootRamShape.Input m SP1Field) : Bool × Bool × Bool :=
  let ports := BootRamTarget.ports zeroSnapshot (const (M := BootRamBytes.Input n) x)
    (const (M := BootRamShape.Input m) y)
  (checkLocal (BootRamBytes.circuit n) x, checkLocal (BootRamShape.circuit m) y,
    checkLogUpBalance (ports.map (AbstractInteraction.eval (Environment.fromArray #[] (.empty SP1Field)))))

example : inspect (edit 7) (bank 7) = (true, true, true) := by native_decide

-- A forged byte can agree with the endpoint weights but disagree with the edited word.
example : inspect (edit 8) (bank 8) = (false, true, true) := by native_decide

-- Two valid local openings need not agree on the content of the final bank.
example : inspect (edit 7) (bank 8) = (true, true, false) := by native_decide

-- Extra adjacent zero-valued runs have no effect on the ledger.
example : inspect (edit 7) ((bank 7).1,
    #v[active ⟨0, 1, 0⟩, active ⟨1, 2, 7⟩, active ⟨2, 3, 0⟩, active ⟨3, 2^48, 0⟩, blank]) =
    (true, false, true) := by native_decide

-- Removing eligibility from the last real zero run also preserves edge weights.
example : inspect (edit 7) ((bank 7).1, (bank 7).2.set 2 (0, (bank 7).2[2].2)) =
    (true, false, true) := by native_decide

-- An occupied padding row cannot be dropped even when every byte agrees.
example : inspect (edit 7) (#v[1, 1, 1, 0, 0], (bank 7).2) = (true, false, true) := by native_decide

-- At exact capacity a virtual successor still checks the exclusive endpoint.
example : inspect (n := 0) (m := 1) ((#v[], #v[]), #v[]) (#v[1], #v[active ⟨0, 2^48, 0⟩]) =
    (true, true, true) := by native_decide

end SP1CleanTest.Core.BootRamTarget
