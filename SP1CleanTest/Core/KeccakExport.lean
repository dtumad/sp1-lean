import SP1Clean.Native.Chips.Keccak.ControllerWitness
import SP1CleanTest.Core.ComponentExport
import SP1Clean.Native.Chips.Keccak.Chain

/-! # Clean Rust export of the physical SP1 permutation row -/

namespace SP1CleanTest.Core.KeccakExport
open ComponentExport SP1Clean.Native.Keccak

local instance : Fact (2 ^ 16 < SP1Clean.SP1Prime) := ⟨by decide⟩

def rust : Except String String := do
  let zero := fun (_ _ : Fin 5) => (0 : BitVec 64)
  let padding := Permute.row (p := SP1Clean.SP1Prime) zero zero 0 0 0 #v[0, 0, 0] false
  exportRust Permute.circuit (toElements padding).toArray

local instance : Fact (2 ^ 17 < SP1Clean.SP1Prime) := ⟨by decide⟩

def controllerRust : Except String String := exportRust Controller.circuit

/-- Two consecutive calls after the eleven ordinary instructions that load x5, x10 and x11. -/
def controllerRows : Array (Array ℕ) := Id.run do
  let ptr := 70000
  let first := Controller.populate (p := SP1Clean.SP1Prime) {} ptr 89 (fun _ => 0)
  let memory := SP1Clean.Semantics.Keccak.write {} ptr
  let second := Controller.populate (p := SP1Clean.SP1Prime) memory ptr 353 (fun _ => 90)
  return #[first, second].map fun row => (toElements row).toArray.map (·.val)

/-- All 48 active permutation rows of the two-call guest in execution order. -/
def roundRows : Array (Array ℕ) := Id.run do
  let ptr := SP1Clean.Address.ofNat (p := SP1Clean.SP1Prime) 70000
  let first := (SP1Clean.Semantics.Keccak.input {} 70000).toState
  let second := Specs.Keccak256.keccakPermutation first
  let rows state clk := (Array.finRange 24).map fun i =>
    (toElements (Permute.chain (SP1Clean.Semantics.Keccak.ofState state) 0 clk ptr i)).toArray.map (·.val)
  return rows first 89 ++ rows second 353

end SP1CleanTest.Core.KeccakExport
