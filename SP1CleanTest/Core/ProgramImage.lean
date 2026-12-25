module

meta import SP1Clean.Semantics.Execution.Boot
public import SP1Clean.Semantics.Execution.Boot

/-! # Finite program-image validation regressions -/

public section

namespace SP1CleanTest.Core.ProgramImage

open SP1Clean.Semantics

def image : ProgramImage :=
  ⟨[(65536, 0x00000073)], 65536, [(65536, 0x73), (65540, 42)]⟩

example : image.check.isSome = true := by native_decide

private theorem image_valid : image.Valid := by native_decide

/-- An accepted finite input constructs a configured boot state with its ROM loaded and zeroed
registers. -/
theorem checkedImage_boot :
    SP1Clean.Semantics.SailConfigured image.initialSailState ∧
      SP1Clean.Semantics.RomLoaded (image.toGuestProgram (by exact image_valid)) image.initialSailState ∧
      SP1Clean.Machine.RegistersZero image.initialSailState :=
  ⟨image.initialSailState_configured, image.initialSailState_romLoaded image_valid,
    image.initialSailState_registersZero⟩

example : ({ image with entry := 65540 }).check.isSome = false := by native_decide

example : ({ image with rom := image.rom ++ image.rom }).check.isSome = false := by native_decide

example : ({ image with rom := [(65538, 0x73)] }).check.isSome = false := by native_decide

example : ({ image with rom := [(65536, 0x00)] }).check.isSome = false := by native_decide

example : ({ image with image := [(65536, 0xff)] }).check.isSome = false := by native_decide

example : ({ image with image := [(65540, 42), (65540, 42)] }).check.isSome = false := by native_decide

example : ({ image with image := [(2 ^ 48, 42)] }).check.isSome = false := by native_decide

example : image.initialMemory.readBytes 65536 6 = [0x73, 0, 0, 0, 42, 0] := by native_decide

example : [65535, 65536, 65539, 65540].map image.readOnly = [false, true, true, false] := by
  native_decide

end SP1CleanTest.Core.ProgramImage
