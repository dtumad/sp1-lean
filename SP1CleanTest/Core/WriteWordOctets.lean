module

meta import Clean.Circuit.WitnessExport
meta import SP1Clean.Proofs.Operations.WriteEffects
meta import SP1CleanTest.Core.ComponentExport
public import SP1Clean.Proofs.Operations.WriteEffects
public import SP1CleanTest.Core.ComponentExport
public import Clean.Circuit.WitnessExport

/-! # Executable native WRITE decoder

Run the exported witness recipe on four distinguishable little-endian limb pairs and on
a limb just outside the admissible range. Check the generated local assertions directly.
-/

public section

open Clean

namespace SP1CleanTest.Core.WriteWordOctets
open Circuit SP1Clean

/-- info: exportable ✓ (64 witness cells) -/
#guard_msgs in
#assert_exportable (WriteEffects.WordOctets.circuit (p := SP1Prime))

/-- info: exportable ✓ (64 witness cells) -/
#guard_msgs in
#assert_exportable (WriteEffects.wordComponent (p := SP1Prime)).circuit

/-- Native AIR and every witness block lower through the pinned Plonky3 Rust emitter. -/
theorem lowersToRust : (ComponentExport.exportRust (WriteEffects.WordOctets.circuit (p := SP1Prime))).isOk = true ∧
    (ComponentExport.exportRust (WriteEffects.wordComponent (p := SP1Prime)).circuit).isOk = true := by
  native_decide

def evaluate (input : Word SP1Field) : Bool × Vector SP1Field 8 :=
  let program := WriteEffects.WordOctets.main (varFromOffset Word 0)
  let env := (program.proverEnvironment (.empty _) (.empty _) input.toList).toEnvironment
  let ops := (program.operations 4).toFlat
  let valid := ops.all fun op => match op with
    | .witness .. => true
    | .assert e => env e == 0
    | _ => false
  (valid,(program.output 4).map env)

/-- Exercise both endpoints, the byte carry and a word with eight distinct output lanes. -/
theorem littleEndian :
    evaluate #v[0,0x00ff,0x0100,0xffff] = (true,#v[0,0,255,0,0,1,255,255]) ∧
      evaluate #v[0x3210,0x7654,0xba98,0xfedc] = (true,#v[0x10,0x32,0x54,0x76,0x98,0xba,0xdc,0xfe]) := by
  native_decide

/-- The generated 16-bit witnesses cannot accommodate a seventeenth input bit. -/
theorem rejectsWideLimb : (evaluate #v[0,0,0x10000,0]).1 = false := by native_decide

end SP1CleanTest.Core.WriteWordOctets
