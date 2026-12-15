import SP1Clean.Export.BootChangeCheck
import ToClean.Air.EnsembleCheck

/-! # Clean witnesses and evaluated channels for a four-slot boot opening -/

namespace SP1CleanTest.Core.BootChangeCheck
open Air.Flat Circuit SP1Clean SP1Clean.Semantics SP1Clean.FinalMemoryChange SP1Clean.Export
open SP1Clean.Export.BootChangeCheck
private abbrev Fp := ZMod SP1Prime

-- The all-zero source has 32 singleton register intervals and one RAM run.
private def intervals : BootChangeRows.Advice 4 Fp :=
  let rows := BootChangeSource.bank zeroSnapshot
  let reg := (rows[0]!).2
  let ram := (rows[32]!).2
  #v[ram, reg, reg, ram]

private def weights (ram : Fp) : Counts zeroSnapshot Fp :=
  Vector.ofFn fun i => if i.val = 0 then 2 else if i.val = 32 then ram else 0

-- Exercise the real witness builder and all arithmetic assertions. A lookup or
-- interaction hidden in the arithmetic circuit would also fail this check.
private def inspect (x : Input 4 Fp) (ram : Fp := 2) : Bool × Bool × Bool :=
  let wires := varFromOffset (Input 4) 0
  let program := (circuit 4).main wires
  let env := (program.proverEnvironment (.empty _) (ProverHint.empty Fp) (toElements x).toList).toEnvironment
  let localChecks := (program.operations (size (Input 4))).toFlat.all fun op =>
    match op with
    | .assert e => env e == 0
    | .witness .. => true
    | _ => false
  let reads := BootChangeSource.ports zeroSnapshot (const (M := Counts zeroSnapshot) (weights ram))
    (BootChangeRows.queries wires.1)
  let copies := BootChangeOrder.ports wires.1.1 wires.2
  (localChecks, checkLogUpBalance (reads.map (AbstractInteraction.eval env)),
    checkLogUpBalance (copies.map (AbstractInteraction.eval env)))

private def reg : Entry Fp := live (.reg 0, 19)
private def low : Entry Fp := live (.ram 0, 27)
private def last : Entry Fp := live (.ram (BitVec.ofNat 61 (2^45 - 1)), 13)
private def vacancy : Entry Fp := encodeSlot none

private def opening (first : Entry Fp) : Input 4 Fp :=
  ((#v[first, vacancy, reg, low], intervals), #v[vacancy, reg, low, first])

-- Unsorted edits include the last aligned word and RAM zero with the same
-- numeric address as the register. Both RAM words are outside any populated ROM.
example : inspect (opening last) = (true, true, true) := by native_decide

-- Both channel checks still pass for duplicate or unchanged edits.
example : inspect (opening low) = (false, true, true) := by native_decide
example : inspect (opening (live (.ram 1, 0))) = (false, true, true) := by native_decide

-- Address 9 lies in the zero interval, but it is not a word boundary.
example : inspect (opening ((1, ⟨1, Soundness.Target.bitVecToWord 9⟩), last.2)) =
    (false, true, true) := by native_decide

-- Neither an oversized address nor hidden data in a disabled slot may survive.
example : inspect (opening (live (.ram (BitVec.ofNat 61 (2^45 + 1)), 13))) =
    (false, true, true) := by native_decide

example :
    let hidden : Entry Fp := (vacancy.1, low.2)
    inspect ((#v[last, hidden, reg, low], intervals), #v[hidden, reg, low, last]) =
      (false, true, true) := by native_decide

-- Removing one read payment or changing the value only in the sorted copy
-- preserves the local checks and fails exactly the corresponding ledger.
example : inspect (opening last) 1 = (true, false, true) := by native_decide
example : inspect ((opening last).1, #v[vacancy, reg, low, (last.1, low.2)]) =
    (true, true, false) := by native_decide

end SP1CleanTest.Core.BootChangeCheck
