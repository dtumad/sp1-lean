import SP1CleanTest.Alignment.Core.BootExecution
import Clean.Backends.Circom.R1CS

/-! Compile one standalone challenge scan for every channel capacity of the branching guest.
This measures the channel equations before wiring the source chip expressions into them. -/

open Air.Flat Backends.Circom SP1Clean SP1CleanTest.Core.BootExecution

private def compileSize (arity slots : Nat) : Except String (Nat × Nat) := do
  let input := LogUpCircuit.Fingerprint.ScanInput arity slots
  let n := size input
  let wires := varFromOffset (F := ZMod SP1Prime) input 0
  let ops := ((LogUpCircuit.Fingerprint.circuit arity slots).main wires).operations n
  let (rows, signals) ← processOps (VarMap.init n 1 SP1Prime) ops.toFlat {nextSignal := n + 1}
  return (rows.length, signals)

def main : IO Unit := do
  let some (_, target) := claim.run? [[0]] | throw (IO.userError "branching guest did not halt")
  let ens := Export.NativeShard.SpatialReads.Payload.assembly (Export.BootExecution.context claim [[0]] target)
  let mut slots := 0
  let mut pairs := 0
  let mut constraints := 0
  for ch in ens.channels do
    let n := ens.interactionCount ch.name slotBudget.toList
    let (rows, signals) ← IO.ofExcept (compileSize ch.arity n)
    slots := slots + n
    pairs := pairs + n * n
    constraints := constraints + rows
    IO.println s!"{ch.name} width={ch.arity} slots={n} constraints={rows} signals={signals}"
  IO.println s!"{ens.channels.length} channels, {slots} slots, {pairs} exact message pairs, {constraints} one-round scan constraints"
