import SP1Clean.Export.BootChangeZero

/-! # Arithmetic checks for the boot memory x0 assertion -/

namespace SP1CleanTest.Core.BootChangeZero
open Circuit SP1Clean SP1Clean.Semantics SP1Clean.FinalMemoryChange SP1Clean.Export.BootChangeZero
private abbrev Fp := ZMod SP1Prime

-- Exercise the witness program and every generated constraint. This assertion
-- must rely on the shared input alone, with no extra lookups or interactions.
private def checked {n : Nat} (words : Opening n Fp) : Bool :=
  let program := (circuit n).main (varFromOffset (Opening n) 0)
  let env := (program.proverEnvironment (.empty _) (ProverHint.empty Fp) (toElements words).toList).toEnvironment
  (program.operations (size (Opening n))).toFlat.all fun op =>
    match op with
    | .witness .. => true
    | .assert e => env e == 0
    | _ => false

-- RAM address zero and a vacancy share x0's zero low limb. A nonzero register
-- checks the division witness, and the upper register boundary checks the tag.
example : checked #v[live (.reg 1, 7), live (.ram 0, 9), encodeSlot none, live (.reg 31, 8)] = true := by
  native_decide

-- Changing only the tag of the zero address must be detected.
example : checked #v[live (.reg 1, 7), live (.reg 0, 9), encodeSlot none, live (.reg 31, 8)] = false := by
  native_decide

-- A nonzero low RAM limb still has zero register weight.
example : checked #v[live (.ram 1, 4)] = true := by native_decide

example : checked (n := 0) #v[] = true := by native_decide

end SP1CleanTest.Core.BootChangeZero
