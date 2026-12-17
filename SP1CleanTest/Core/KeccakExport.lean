module

public import SP1Clean.Proofs.Completeness.KeccakRows
public import SP1Clean.Native.Chips.Keccak.Permission
public import SP1CleanTest.Core.ComponentExport

/-! # Clean Rust export of the physical SP1 permutation row -/

public section

namespace SP1CleanTest.Core.KeccakExport
open ComponentExport SP1Clean SP1Clean.Native.Keccak SP1Clean.Semantics SP1Clean.Machine LeanRV64D

local instance : Fact (2 ^ 16 < SP1Clean.SP1Prime) := ⟨by decide⟩

@[expose] def rust : Except String String := do
  let zero := fun (_ _ : Fin 5) => (0 : BitVec 64)
  let padding := Permute.row (p := SP1Clean.SP1Prime) zero zero 0 0 0 #v[0, 0, 0] false
  exportRust Permute.circuit (toElements padding).toArray

local instance : Fact (2 ^ 17 < SP1Clean.SP1Prime) := ⟨by decide⟩

@[expose] def controllerRust : Except String String := exportRust Controller.circuit

/-- Export the protected controller through the same Clean lowering as the stock component. -/
@[expose] def protectedControllerRust : Except String String := exportRust Permission.circuit

private def entry : BitVec 64 := 0x78000000

private def imm (rd rs funct value : ℕ) : BitVec 32 :=
  BitVec.ofNat 32 (value * 2^20 + rs * 2^15 + funct * 2^12 + rd * 2^7 + 0x13)

/-- The same legal ADDI/SLLI register setup, two ECALLs and LD as the pinned Rust executor. -/
private def guest : ProgramImage :=
  let words : List (BitVec 32) := [imm 5 0 0 1, imm 5 5 1 8, imm 5 5 0 1, imm 5 5 1 8, imm 5 5 0 9,
    imm 10 0 0 1, imm 10 10 1 8, imm 10 10 0 17, imm 10 10 1 8, imm 10 10 0 112,
    imm 11 0 0 0, 0x73, 0x73, 0x00053103]
  ⟨words.mapIdx (fun i w => (entry + BitVec.ofNat 64 (4 * i), w)), entry, []⟩

/-- Witness cells taken directly from the chronological compiler for its two real ECALLs. -/
structure PhysicalRows where
  cpu : Array (Array ℕ) := #[]
  controllers : Array (Array ℕ) := #[]
  rounds : Array (Array ℕ) := #[]

def physicalRows : Except String PhysicalRows := do
  let s : ExecutionSnapshot := ⟨{ registers := (configuredState entry).regs, memory := guest.initialMemory }, {}, 1⟩
  let labels := List.replicate 11 ExecutionEvent.ordinary ++
    [.syscall (Semantics.Keccak.event 89 (entry + 44) 70000), .syscall (Semantics.Keccak.event 353 (entry + 48) 70000), .ordinary]
  let some tape := TraceGen.SparseTape.Supervisor.compile? (FormalModel.Shard.policy SP1Prime guest) guest.program s
      AccessFrontier.initial labels | throw "Keccak guest failed chronological row compilation"
  let mut out : PhysicalRows := {}
  for row in tape.rows do
    if let .keccak cpu controller rounds := row then
      out := { cpu := out.cpu.push ((toElements cpu).toArray.map (·.val))
               controllers := out.controllers.push ((toElements controller).toArray.map (·.val))
               rounds := out.rounds ++ (Array.finRange 24).map (fun i => (toElements (rounds i)).toArray.map (·.val)) }
  return out

end SP1CleanTest.Core.KeccakExport
