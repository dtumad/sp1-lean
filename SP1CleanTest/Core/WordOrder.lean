module

meta import Clean.Circuit.WitnessExport
meta import SP1Clean.Math.SP1Field
meta import SP1Clean.Native.Operations.WordOrder
public import SP1Clean.Native.Operations.WordOrder
public import SP1Clean.Math.SP1Field
public import Clean.Circuit.WitnessExport

/-! # Native unsigned ordering witnesses

Check equal endpoints and every carry boundary in both directions with the actual
local witness programs. The last boundary exercises the fourth word limb.
-/

public section

open Clean

namespace SP1CleanTest.Core.WordOrder
open Circuit SP1Clean

/-- info: exportable ✓ (22 witness cells) -/
#guard_msgs in
#assert_exportable (SP1Clean.WordOrder.circuit (p := SP1Prime) false)

/-- info: exportable ✓ (22 witness cells) -/
#guard_msgs in
#assert_exportable (SP1Clean.WordOrder.circuit (p := SP1Prime) true)

def accepts (strict : Bool) (lo hi : Word SP1Field) : Bool :=
  let inputs := ProvablePair Word Word
  let program := SP1Clean.WordOrder.main strict (varFromOffset inputs 0)
  let env := (program.proverEnvironment (.empty _) (.empty _) (lo.toList ++ hi.toList)).toEnvironment
  ((program.operations (size inputs)).toFlat).all fun op => match op with
    | .witness .. => true
    | .assert e => env e == 0
    | _ => false

/-- Equal endpoints at the minimum and maximum, and carries across 16, 32 and 48 bits. -/
theorem boundaryWitnesses :
    ([#v[0,0,0,0],#v[65535,65535,65535,65535]] : List (Word SP1Field)).all
        (fun w => accepts false w w && !accepts true w w) = true ∧
      ([(#v[65535,0,0,0],#v[0,1,0,0]),(#v[65535,65535,0,0],#v[0,0,1,0]),
        (#v[65535,65535,65535,0],#v[0,0,0,1])] : List (Word SP1Field × Word SP1Field)).all
        (fun (lo,hi) => accepts true lo hi && accepts false lo hi &&
          !accepts true hi lo && !accepts false hi lo) = true := by
  native_decide

end SP1CleanTest.Core.WordOrder
