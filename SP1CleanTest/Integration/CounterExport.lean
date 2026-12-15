import ToClean.Examples.Counter
import Clean.Circuit.WitnessExport

/-! # Clean witness export checks for the counter example -/

open Air.Flat.CounterExample

/-- info: exportable ✓ (0 witness cells) -/
#guard_msgs in
#assert_exportable transition

/-- info: exportable ✓ (0 witness cells) -/
#guard_msgs in
#assert_exportable verifier
