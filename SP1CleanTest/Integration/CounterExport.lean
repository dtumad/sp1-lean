module

meta import Clean.Circuit.WitnessExport
meta import ToClean.Examples.Counter
import ToClean.Examples.Counter
public import Clean.Circuit.WitnessExport

/-! # Clean witness export checks for the counter example -/

public section

open Clean

open Air.Flat.CounterExample

/-- info: exportable ✓ (0 witness cells) -/
#guard_msgs in
#assert_exportable transition

/-- info: exportable ✓ (0 witness cells) -/
#guard_msgs in
#assert_exportable verifier
