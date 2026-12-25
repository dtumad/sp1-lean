module

meta import Clean.Air.Balance
meta import SP1CleanTest.Alignment.Support.ProgramDecodeExamples
meta import SP1CleanTest.Core.NonVacuityReal
public import Clean.Air.Balance
public import SP1CleanTest.Alignment.Support.ProgramDecodeExamples
public import SP1CleanTest.Core.NonVacuityReal

/-! # Independent-audit regression: one committed-window ADD row

The general real-row battery proves each chip's local constraint system satisfiable, but its
representative program counters predate the committed guest-program window. This audit anchor uses
the retained `ADD x1, x2, x3` example at `0x10000`, proves the full native Add circuit constraints,
and freezes the complete evaluated interaction list across all four buses.

This anchor's scope is the one-ADD row's own constraints and interactions. The joint satisfiability
of `SupportedCoreNativeRelation` is witnessed separately (`Audit/JointNonVacuity.lean`, the empty
shard), and the per-family `decodedInROM` satisfiability by the 18 examples in
`Support/ProgramDecodeExamples.lean`. The
exact interaction list below makes the provider/boundary content of a real row visible.
-/

public section

open Clean

namespace SP1Clean.Audit.OneAddNativePremises

open Air.Flat Circuit
open SP1Clean.NonVacuityRealTests SP1Clean.TraceGenTests
open LeanRV64D

/-- `ADD x1, x2, x3` at the first legal committed code address. The source values are `100` and
`23`; the destination receives `123`. -/
@[expose] def event : AluEventRec :=
  { clk := 9, pc := 0x10000, a := 123, b := 100, c := 23, opA := 1, opB := 2, opC := 3,
    tsA := 13, prevTsA := 0, prevA := 0, tsB := 12, prevTsB := 0, tsC := 11, prevTsC := 0 }

@[expose] def inputs : List (ZMod SP1Prime) := rTypeEventInputs event

@[expose] def environment : Environment (ZMod SP1Prime) :=
  chipEnvironment AddChip.Inputs AddChip.main inputs

@[expose] def operations : Operations (ZMod SP1Prime) :=
  chipOperations AddChip.Inputs AddChip.main inputs

/-- A stable, decidable projection of Clean's heterogeneous evaluated interaction. -/
@[expose] def interactionView (interaction : Interaction (ZMod SP1Prime)) : String × Nat × List Nat :=
  (interaction.channel.name, interaction.signedMult.val, interaction.msg.toList.map ZMod.val)

@[expose] def interactionViews : List (String × Nat × List Nat) :=
  (operations.interactionValues environment).map interactionView

/-- The committed-window row still satisfies every flattened Add-chip constraint, including its
true Clean subcircuits. -/
theorem constraints_hold : operations.ConstraintsHold environment :=
  constraintsHold_of_check (by native_decide)

/-- The exact four-bus footprint of the row. Signed multiplicity `SP1Prime - 1` is field `-1` (a pull),
and multiplicity `1` is a push. Besides guarding interaction layout, this records the finite
provider rows that a future joint non-vacuity witness must balance. -/
theorem interactions_exact :
    interactionViews =
      [ ("SP1Byte", SP1Prime - 1, [6, 1, 13, 0]),
        ("SP1Byte", SP1Prime - 1, [3, 0, 0, 0]),
        ("SP1State", SP1Prime - 1, [0, 9, 0, 1, 0]),
        ("SP1State", 1, [0, 17, 4, 1, 0]),
        ("SP1Byte", SP1Prime - 1, [6, 123, 16, 0]),
        ("SP1Byte", SP1Prime - 1, [6, 0, 16, 0]),
        ("SP1Byte", SP1Prime - 1, [6, 0, 16, 0]),
        ("SP1Byte", SP1Prime - 1, [6, 0, 16, 0]),
        ("SP1Byte", SP1Prime - 1, [6, 12, 16, 0]),
        ("SP1Byte", SP1Prime - 1, [3, 0, 0, 0]),
        ("SP1Byte", SP1Prime - 1, [6, 11, 16, 0]),
        ("SP1Byte", SP1Prime - 1, [3, 0, 0, 0]),
        ("SP1Byte", SP1Prime - 1, [6, 10, 16, 0]),
        ("SP1Byte", SP1Prime - 1, [3, 0, 0, 0]),
        ("SP1Program", SP1Prime - 1, [0, 1, 0, 0, 1, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0]),
        ("SP1Memory", SP1Prime - 1, [0, 0, 1, 0, 0, 0, 0, 0, 0]),
        ("SP1Memory", SP1Prime - 1, [0, 0, 2, 0, 0, 100, 0, 0, 0]),
        ("SP1Memory", 1, [0, 12, 2, 0, 0, 100, 0, 0, 0]),
        ("SP1Memory", SP1Prime - 1, [0, 0, 3, 0, 0, 23, 0, 0, 0]),
        ("SP1Memory", 1, [0, 11, 3, 0, 0, 23, 0, 0, 0]),
        ("SP1Memory", 1, [0, 13, 1, 0, 0, 123, 0, 0, 0]) ] := by
  native_decide

/-- The retained semantic projection agrees with the fetched Program-bus row. Consequently the
remaining concrete Program-provider seam is specifically evaluation of the generated official
decoder on `0x003100B3`, rather than an SP1 opcode/operand projection mismatch. -/
theorem program_projection :
    Semantics.instrToProgramRow' (p := SP1Prime) #v[0, 1, 0]
        (.RTYPE (.Regidx 3#5, .Regidx 2#5, .Regidx 1#5, .ADD)) =
      some (SP1CleanTest.ProgramDecode.addRow (p := SP1Prime)) := by
  rfl

end SP1Clean.Audit.OneAddNativePremises
