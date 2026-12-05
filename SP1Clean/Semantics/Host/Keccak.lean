module

public import SP1Clean.Semantics.Host.HostSnapshot
public import SP1Clean.Semantics.Memory.MemoryWord
public import ToClean.Specs.Keccak256BitVec

/-! # Supervisor Keccak-f[1600] on a finite guest snapshot

SP1 v6.10.0 reads 25 little-endian words before writing any of the output.
The address check in SyscallAddrOperation uses a strict upper bound on the end.
-/

@[expose] public section

namespace SP1Clean.Semantics.Keccak

open LeanRV64D Machine Soundness.Target Specs.Keccak256

/-- The complete supervisor code in x5. -/
def code : BitVec 64 := 0x00010109

/-- SP1 serializes the five x coordinates of a row consecutively. -/
def laneOffset (x y : Fin 5) : ℕ := 8 * (5 * y.val + x.val)

/-- Input lanes of the permutation, taken from the incoming memory. -/
def input (memory : ByteMemory) (ptr : ℕ) : Lanes := fun x y =>
  memory.readWord (ptr + laneOffset x y)

/-- Guest byte order of the output lanes. -/
def bytes (state : Lanes) : Vector (BitVec 8) 200 :=
  Vector.ofFn fun i =>
    (state ⟨i.val / 8 % 5, by omega⟩ ⟨i.val / 40, by omega⟩).extractLsb' (8 * (i.val % 8)) 8

theorem byte_at (state : Lanes) (x y : Fin 5) (b : Fin 8) :
    (bytes state)[laneOffset x y + b.val]'(by unfold laneOffset; omega) =
      (state x y).extractLsb' (8 * b.val) 8 := by
  simp only [bytes, Vector.getElem_ofFn, laneOffset]
  congr 2 <;> first | apply Fin.ext; dsimp; omega | omega

/-- Recover bitvector lanes from Clean's x-major spec state. -/
def ofState (state : Vector ℕ 25) : Lanes := fun x y =>
  BitVec.ofNat 64 (state[5 * x.val + y.val]'(by omega))

theorem ofState_toState (state : Lanes) : ofState state.toState = state := by
  funext x y
  simp only [ofState, Lanes.toState, Vector.getElem_ofFn]
  have hx : (5 * x.val + y.val) / 5 = x.val := by omega
  have hy : (5 * x.val + y.val) % 5 = y.val := by omega
  simp [hx, hy]

/-- Materialize the 25 lanes at each round in Clean's executable vector specification. -/
def permute (state : Lanes) : Lanes := ofState (keccakPermutation state.toState)

theorem permute_eq (state : Lanes) : permute state = state.permutation := by
  rw [permute, Lanes.keccakPermutation_toState, ofState_toState]

/-- One atomic guest write containing the complete permuted state. -/
def write (memory : ByteMemory) (ptr : ℕ) : ByteMemory :=
  memory.writeBytes ptr (bytes (permute (input memory ptr))).toList

private theorem read_bytes_at (memory : ByteMemory) (ptr : ℕ) (state : Lanes)
    (x y : Fin 5) (b : Fin 8) :
    (memory.writeBytes ptr (bytes state).toList).read (ptr + (laneOffset x y + b.val)) =
      (state x y).extractLsb' (8 * b.val) 8 := by
  have h : laneOffset x y + b.val < (bytes state).toList.length := by
    simp only [Vector.length_toList, laneOffset]
    omega
  exact (memory.read_writeBytes_inside ptr _ _ h).trans
    ((Vector.getElem_toList ..).trans (byte_at state x y b))

theorem read_written (memory : ByteMemory) (ptr : ℕ) (x y : Fin 5) (b : Fin 8) :
    (write memory ptr).read (ptr + (laneOffset x y + b.val)) =
      ((Lanes.permutation (input memory ptr)) x y).extractLsb' (8 * b.val) 8 := by
  unfold write
  rw [read_bytes_at, permute_eq]

theorem read_outside (memory : ByteMemory) (ptr query : ℕ)
    (outside : query < ptr ∨ ptr + 200 ≤ query) :
    (write memory ptr).read query = memory.read query :=
  ByteMemory.read_writeBytes_of_outside _ _ _ _ (by simpa using outside)

/-- The released successful supervisor controller and native write-permission conditions. -/
def allowed (policy : HostMemoryPolicy) (ptr : ℕ) : Bool :=
  decide (ptr % 8 = 0 ∧ 2 ^ 16 ≤ ptr ∧ ptr + 200 < 2 ^ 48) && policy.permits ptr 200

/-- The architectural label returned by the released nontrapping precompile. -/
def event (clock : ℕ) (pc ptr : BitVec 64) : CoreSyscallEvent :=
  ⟨clock, pc, pc + 4, code, ptr, 0, code⟩

theorem event_rowLaw {policy : HostMemoryPolicy} {ptr : BitVec 64} (ok : allowed policy ptr.toNat)
    (clock : ℕ) (pc : BitVec 64) : (event clock pc ptr).RowLaw := by
  have bound := (Bool.and_eq_true_iff.mp ok).1
  simp only [decide_eq_true_eq] at bound
  refine ⟨Or.inr (show (0x10109 : Nat) / 256 % 256 = 1 by decide), ?_, ?_, ?_⟩
  · rw [CoreSyscallEvent.ResultLaw, show (event clock pc ptr).syscallId = 9 by change (0x10109 : Nat) % 256 = 9; decide]
    simp [enterUnconstrainedSyscallId, hintLenSyscallId, event]
  · rw [CoreSyscallEvent.PcLaw, show (event clock pc ptr).syscallId = 9 by change (0x10109 : Nat) % 256 = 9; decide]
    simp [haltSyscallId, event]
  · intro _
    exact ⟨(show ptr.toNat < 2 ^ 48 by omega), (show (0 : Nat) < 2 ^ 48 by decide)⟩

/-- Architectural retirement after the 25 reads and 25 writes. -/
def retire (source : ExecutionSnapshot) (pc ptr : BitVec 64) : ExecutionSnapshot :=
  { source with clock := source.clock + syscallSchedule.duration
                sail := { source.sail with
                  registers := (source.sail.registers.insert Register.x5 code).insert Register.PC (pc + 4)
                  memory := write source.sail.memory ptr.toNat } }

/-- Execute a committed Keccak ECALL using only the incoming machine state. -/
def step? (source : ExecutionSnapshot) (policy : HostPolicy) (program : GuestProgram) :
    Option (ExecutionSnapshot × CoreSyscallEvent) := do
  let pc ← source.sail.registers.get? Register.PC
  let ptr ← source.sail.skeleton.get_reg? 10
  if source.host.exitCode.isNone && program.fetchWord pc == some ECALL_ENC &&
      source.sail.skeleton.get_reg? 5 == some code && source.sail.skeleton.get_reg? 11 == some 0 &&
      allowed policy.memory ptr.toNat then
    some (retire source pc ptr, event source.clock pc ptr)
  else none

/-- Exact success criterion for a submitted event and complete finite successor. -/
theorem step?_eq_some_iff (source next : ExecutionSnapshot) (policy : HostPolicy)
    (program : GuestProgram) (label : CoreSyscallEvent) :
    step? source policy program = some (next, label) ↔
      ∃ pc ptr, source.sail.registers.get? Register.PC = some pc ∧
        source.sail.skeleton.get_reg? 10 = some ptr ∧ source.host.exitCode = none ∧
        program.fetchWord pc = some ECALL_ENC ∧ source.sail.skeleton.get_reg? 5 = some code ∧
        source.sail.skeleton.get_reg? 11 = some 0 ∧ allowed policy.memory ptr.toNat ∧
        retire source pc ptr = next ∧ event source.clock pc ptr = label := by
  cases pc : source.sail.registers.get? Register.PC with
  | none => simp [step?, pc]
  | some pc' =>
    cases ptr : source.sail.skeleton.get_reg? 10#5 with
    | none => simp [step?, pc, ptr]
    | some ptr' =>
      simp [step?, pc, ptr, ite_eq_iff, and_assoc]


end SP1Clean.Semantics.Keccak
