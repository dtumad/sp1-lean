import SP1CleanTest.Alignment.Core.BootExecution
import ToClean.Air.SlotChannelScan
import Clean.Backends.Circom.R1CS

/-! Compile one standalone challenge scan for every channel capacity of the branching guest.
Pass 0 or 1 to select the private hint (default 0). This measures the emitted O0 channel
equations before wiring the source chip expressions into them. -/

open Clean Air.Flat Backends.Circom SP1Clean SP1CleanTest.Core.BootExecution

private def compileSize (arity slots : Nat) : Except String (Nat × Nat) := do
  let input := LogUpCircuit.Fingerprint.ScanInput arity slots
  let n := size input
  let wires := varFromOffset (F := ZMod SP1Prime) input 0
  let ops := ((LogUpCircuit.Fingerprint.circuit arity slots).main wires).operations n
  let plan ← prepareCircuitPlan "profileChannelScans" SP1Prime n [] [] ops 1
  let cc ← compileConstraintsFromPlan plan
  return (cc.constraints.length, cc.nVars)

def main (args : List String) : IO Unit := do
  let hint : BitVec 8 ← match args with
    | [] | ["0"] => pure 0
    | ["1"] => pure 1
    | _ => throw (IO.userError "usage: profileChannelScans.lean [0|1]")
  let hints := [[hint]]
  let some (_, target) := claim.run? hints | throw (IO.userError "branching guest did not halt")
  let ctx := Export.BootExecution.context claim hints target
  let ens := Export.NativeShard.SpatialReads.Payload.assembly ctx
  let caps := Export.BootExecution.capacities ctx slotBudget
  let verifierSlots := ens.verifierOperations.interactions
  IO.println s!"hint={hint.toNat} committedFields={SlotEnsemble.width ens caps} coefficientsPerRound={challengeWidth ens}"
  let mut slots := 0
  let mut pairs := 0
  let mut constraints := 0
  for ch in ens.channels do
    let n := ens.interactionCount ch.name slotBudget.toList
    let (rows, signals) ← IO.ofExcept (compileSize ch.arity n)
    slots := slots + n
    pairs := pairs + n * n
    constraints := constraints + rows
    let verifierCount := verifierSlots.countP (·.channel.name == ch.name)
    IO.println s!"{ch.name} width={ch.arity} slots={n} verifierSlots={verifierCount} constraints={rows} signals={signals}"
  IO.println s!"{ens.channels.length} channels, {slots} slots, {pairs} exact message pairs, {constraints} one-round scan constraints"
