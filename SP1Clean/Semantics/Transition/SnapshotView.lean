module

public import SP1Clean.Semantics.Memory.SailMemory
public import SP1Clean.Semantics.Execution.ControlSnapshot
public import SP1Clean.Semantics.Transition.TransitionView
public import SP1Clean.Semantics.ISA.InstructionDecode

/-! # Sparse snapshots as inputs to the canonical SP1 transition projection

The instruction access planner observes only register values and aligned RAM words. Its two
location readers are computed on sparse snapshots, using the same byte window as realization.
The verified parser supplies the fetched constructor to the common SP1 view builder.
-/

@[expose] public section

namespace SP1Clean.Semantics.SailSnapshot
open LeanRV64D Semantics

/-- Read exactly the locations visible in the realized Sail state, including absent registers
and RAM cells beyond the native address window. -/
def locationValues (s : SailSnapshot) : LocationValues
  | .reg i => s.skeleton.get_reg? i
  | .ram cell =>
    let address := cell.toNat * 8
    if address < 2 ^ 48 then some (s.memory.readWord address) else none

/-- The complete sparse location reader agrees with the semantic memory bus at every location. -/
theorem locationValues_eq (s : SailSnapshot) : s.locationValues = locContent s.realize := by
  funext loc
  cases loc with
  | reg i => exact congrFun (get_reg?_realize s).symm i
  | ram cell =>
    have base : cell.baseAddr.toNat = cell.toNat * 8 := by
      exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by have := cell.isLt; omega))
    change (if cell.toNat * 8 < 2 ^ 48 then some (s.memory.readWord (cell.toNat * 8)) else none) =
      ramWord64? s.realize cell.baseAddr
    split
    next small =>
      have bytes (index : Fin 8) :
          s.realize.mem.get? (cell.baseAddr.toNat + index.val) = some (s.memory.read (cell.baseAddr.toNat + index.val)) := by
        change (s.memory.toSailMemory (2 ^ 48)).get? _ = _
        rw [ByteMemory.toSailMemory_get?, ite_eq_left (by rw [base]; have := index.isLt; omega)]
      rw [s.memory.ramWord64?_of_bytes s.realize cell.baseAddr bytes, base]
    next outside =>
      have missing : s.realize.mem.get? cell.baseAddr.toNat = none := by
        change (s.memory.toSailMemory (2 ^ 48)).get? _ = none
        rw [ByteMemory.toSailMemory_get?, base, ite_eq_right outside]
      simp only [ramWord64?, missing, Option.bind_eq_bind, Option.bind_none]

/-- The finite instruction view uses exactly the same adapter plan, decode guards and table route
as the semantic projection. It reads only the committed instruction word and relevant locations. -/
def projectInstruction? (program : GuestProgram) (source target : SailSnapshot) : Option SP1TransitionView := do
  let pc ← source.registers.get? .PC
  let word ← program.fetchWord pc
  let i ← InstructionDecode.decode word
  SP1TransitionView.ofDecoded? pc word i (instructionAccessPlanFrom? i source.locationValues target.locationValues)

end SP1Clean.Semantics.SailSnapshot
