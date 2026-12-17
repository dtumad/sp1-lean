module

public import SP1Clean.Native.Chips.Keccak.ControllerWitness
import ToClean.Air.GuardedDemandTable
public import ToClean.Air.HintIndex

/-! # Physical supervisor precompile components and their demand modes

The controller answers syscall 9 and initiates the permutation. Each unfinished boundary
requests a round at the same call clock. Private rows are checked by the component circuits.
-/

public section

open Clean

namespace SP1Clean.Native.Keccak
open Circuit Air.Flat WitnessGeneration

variable {p : ℕ} [Fact p.Prime] [large : Fact (2 ^ 24 < p)]
local instance : Fact (2 ^ 16 < p) := ⟨by have := large.out; omega⟩

/-- Dynamic round rows indexed by the complete syscall clock and round number. -/
@[expose] def Permute.component : Component (F p) where
  circuit := Permute.circuit
  generation := .demand {
    channel := Permute.channel
    trigger := .push
    guard msg := msg.index.val <? 24
    input msg := do
      let index ← Witgen.letU (Witgen.HintIndex.rowKeys "KeccakPermute" [msg.clkHigh.val, msg.clkLow.val, msg.index.val])
      pure (fromElements (Vector.ofFn fun i => .witness (.hintGet "KeccakPermute" (size Permute.Inputs) index i)))
    padding := Permute.row (fun _ _ => 0) (fun _ _ => 0) 0 0 0 #v[0,0,0] false }

/-- Dynamic controller rows indexed by the complete syscall clock. -/
@[expose] def Controller.component : Component (F p) where
  circuit := Controller.circuit
  Assumptions := Controller.circuit.Assumptions
  generation := .demand {
    channel := Channels.syscallChannel
    trigger := .push
    guard msg := msg.syscall_id.val =? 9
    input msg := do
      let index ← Witgen.letU (Witgen.HintIndex.rowKeys "KeccakPermuteControl" [msg.clk_high.val, msg.clk_low.val])
      pure (fromElements (Vector.ofFn fun i => .witness (.hintGet "KeccakPermuteControl" (size Controller.Inputs) index i))) }

end SP1Clean.Native.Keccak
