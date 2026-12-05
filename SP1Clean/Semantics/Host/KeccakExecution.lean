module

public import SP1Clean.Semantics.Host.Keccak
public import SP1Clean.Semantics.Execution.ControlSnapshot

/-! # Supervisor Keccak on a complete Sail, host and clock state

The finite interpreter realizes this step in both directions, including all registers, RAM
bytes and Sail runtime fields. The existing execution relation supplies ordinary and inline
host steps in the extended profile.
-/

@[expose] public section

namespace SP1Clean.Semantics.Keccak
open LeanRV64D Machine Soundness.Target Specs.Keccak256

/-- Read the guest lanes directly from the Sail-side memory map. -/
def sailInput (state : SailState) (ptr : ℕ) : Lanes := fun x y =>
  Word.bytesValue (Vector.ofFn fun b : Fin 8 =>
    (state.mem.get? (ptr + laneOffset x y + b.val)).getD 0)

attribute [local irreducible] permute Word.bytesValue

private theorem sailInput_realize (snapshot : SailSnapshot) (ptr : ℕ) (h : ptr + 200 < 2 ^ 48) :
    sailInput snapshot.realize ptr = input snapshot.memory ptr := by
  funext x y
  change Word.bytesValue _ = Word.bytesValue _
  apply congrArg Word.bytesValue
  apply Vector.ext
  intro i hi
  simp only [SailSnapshot.realize, ByteMemory.wordBytes, Vector.getElem_ofFn,
    Option.getD_some, ByteMemory.toSailMemory_get?, ite_eq_left (show ptr + laneOffset x y + i < 2 ^ 48 by unfold laneOffset; omega)]

/-- Advance the clock and PC and replace the 200-byte guest state with the permutation output. -/
def sailRetire (source : ExecutionState) (pc ptr : BitVec 64) : ExecutionState :=
  let payload : HostMemoryWrite := ⟨ptr.toNat, (bytes (permute (sailInput source.sail ptr.toNat))).toList⟩
  { source with clock := source.clock + syscallSchedule.duration
                sail := { source.sail with
                  regs := (source.sail.regs.insert Register.x5 code).insert Register.PC (pc + 4)
                  mem := source.sail.mem.insertMany payload.entries } }

theorem retire_realize (source : ExecutionSnapshot) (pc ptr : BitVec 64) (h : ptr.toNat + 200 < 2 ^ 48) :
    (retire source pc ptr).realize = sailRetire source.realize pc ptr := by
  let payload : HostMemoryWrite := ⟨ptr.toNat, (bytes (permute (input source.sail.memory ptr.toNat))).toList⟩
  have len : payload.bytes.length = 200 := by simp only [payload, Vector.length_toList]
  have same := payload.realize source.sail.memory (2 ^ 48) (by rw [len]; exact Nat.le_of_lt h)
  have read : sailInput source.realize.sail ptr.toNat = input source.sail.memory ptr.toNat :=
    sailInput_realize source.sail ptr.toNat h
  unfold sailRetire
  rw [read]
  simp only [ExecutionSnapshot.realize, SailSnapshot.realize, SailSnapshot.skeleton, retire, write]
  simp only [payload] at same
  rw [same]

/-- One complete nontrapping supervisor Keccak step. -/
def Step (policy : HostPolicy) (program : GuestProgram) (source : ExecutionState)
    (label : CoreSyscallEvent) (next : ExecutionState) : Prop :=
  ∃ pc ptr, source.sail.regs.get? Register.PC = some pc ∧ source.sail.get_reg? 10 = some ptr ∧
    source.host.exitCode = none ∧ program.fetchWord pc = some ECALL_ENC ∧
    source.sail.get_reg? 5 = some code ∧ source.sail.get_reg? 11 = some 0 ∧
    allowed policy.memory ptr.toNat ∧ sailRetire source pc ptr = next ∧ event source.clock pc ptr = label

/-- Exact finite execution of the full-state semantic step. -/
theorem step_iff (source : ExecutionSnapshot) (policy : HostPolicy) (program : GuestProgram)
    (label : CoreSyscallEvent) (target : ExecutionState) :
    Step policy program source.realize label target ↔
      ∃ next, step? source policy program = some (next, label) ∧ next.realize = target := by
  have reg : source.realize.sail.get_reg? = source.sail.skeleton.get_reg? := source.sail.get_reg?_realize
  simp only [Step, reg]
  constructor
  · rintro ⟨pc, ptr, atPC, atPtr, running, fetch, raw, zero, ok, rfl, rfl⟩
    have bound := (Bool.and_eq_true_iff.mp ok).1
    simp only [decide_eq_true_eq] at bound
    exact ⟨_, (step?_eq_some_iff ..).mpr ⟨pc, ptr, atPC, atPtr, running, fetch, raw, zero, ok, rfl, rfl⟩,
      retire_realize source pc ptr bound.2.2⟩
  · rintro ⟨next, ran, rfl⟩
    obtain ⟨pc, ptr, atPC, atPtr, running, fetch, raw, zero, ok, rfl, rfl⟩ := (step?_eq_some_iff ..).mp ran
    have bound := (Bool.and_eq_true_iff.mp ok).1
    simp only [decide_eq_true_eq] at bound
    exact ⟨pc, ptr, atPC, atPtr, running, fetch, raw, zero, ok, (retire_realize source pc ptr bound.2.2).symm, rfl⟩

/-- The ordinary and eight inline cases are supplied by the canonical execution transition. -/
def supervisorStep (policy : HostPolicy) (program : GuestProgram) (source : ExecutionState)
    (label : ExecutionEvent) (target : ExecutionState) : Prop :=
  match label with
  | .ordinary => ExecutionStep policy program source .ordinary target
  | .syscall call => if call.rawCode = code then Step policy program source call target
    else ExecutionStep policy program source (.syscall call) target

end SP1Clean.Semantics.Keccak
