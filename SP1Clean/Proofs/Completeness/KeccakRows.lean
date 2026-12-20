module

public import SP1Clean.Proofs.Completeness.SparseRows
public import SP1Clean.Proofs.Completeness.KeccakTape
import SP1Clean.Proofs.Completeness.MixedSyscallArms
public import SP1Clean.Proofs.Completeness.MixedSyscallCoordinates
public import SP1Clean.Native.Chips.Keccak.Syscall
public import SP1Clean.Math.SP1Field
public import SP1Clean.Native.Chips.Keccak.PhysicalRounds

/-! # Chronological supervisor row compilation

One sparse tape supplies the instruction rows, controller inputs and all 24 permutation rounds
of each call. The incoming RAM timestamps come from the same frontier that subsequent ordinary
loads and the existing eight inline calls use.
-/

public section

open Clean

namespace SP1Clean.TraceGen.SparseTape.Supervisor
open Semantics Machine ExecutionSnapshot Native.Keccak

/-- Physical RAM key of a Keccak lane, in the same word-address space as ordinary LD and SD. -/
@[expose] def laneCell (ptr : ℕ) (i : Fin 25) : RamCell := BitVec.ofNat 61 (ptr / 8 + i.val)

/-- Apply the three ECALL register accesses and the 25 final in-place writes. -/
@[expose] def afterCall (before : AccessFrontier) (clk : ℕ) (call : CoreSyscallEvent) : AccessFrontier
  | .reg index => syscallFrontier before clk call (.reg index)
  | .ram cell => if call.arg1.toNat / 8 ≤ cell.toNat ∧ cell.toNat < call.arg1.toNat / 8 + 25
    then clk + 1 else before (.ram cell)

private theorem laneCell_toNat {ptr : ℕ} (bound : ptr + 200 < 2 ^ 48) (i : Fin 25) :
    (laneCell ptr i).toNat = ptr / 8 + i.val := by
  rw [laneCell, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem afterCall_lane (before : AccessFrontier) (clk : ℕ) (call : CoreSyscallEvent)
    (bound : call.arg1.toNat + 200 < 2 ^ 48) (i : Fin 25) :
    afterCall before clk call (.ram (laneCell call.arg1.toNat i)) = clk + 1 := by
  simp only [afterCall, laneCell_toNat bound, Nat.le_add_right, true_and, Nat.add_lt_add_iff_left, i.isLt, ite_true]

theorem afterCall_outside (before : AccessFrontier) (clk : ℕ) (call : CoreSyscallEvent)
    (cell : RamCell) (outside : cell.toNat < call.arg1.toNat / 8 ∨ call.arg1.toNat / 8 + 25 ≤ cell.toNat) :
    afterCall before clk call (.ram cell) = before (.ram cell) := by
  exact ite_eq_right (by omega)

/-- The chronological CPU input satisfies every supervisor circuit prover assumption, including
the active syscall dispatch and three ordered register accesses. It decodes to the guest label. -/
theorem physical_cpu {policy : HostMemoryPolicy} (before : AccessFrontier) (pc ptr : BitVec 64) (clk : ℕ)
    (allowed : Semantics.Keccak.allowed policy ptr.toNat) (phase : activeClockPhase clk)
    (clockBound : clk < 2 ^ 48) (pcBound : pc.toNat < 2 ^ 48) (prior : before.BoundedAt clk) :
    let call := Semantics.Keccak.event clk pc ptr
    let row := syscallInstruction (p := SP1Prime) before call
    Soundness.syscallEventOfRow row = call ∧ ∀ data hint, Syscall.hostCircuit.ProverAssumptions row data hint := by
  let call := Semantics.Keccak.event clk pc ptr
  let row := syscallInstruction (p := SP1Prime) before call
  have law := Semantics.Keccak.event_rowLaw allowed clk pc
  have decoded : Soundness.syscallEventOfRow row = call :=
    syscallEventOfRow_syscallInstruction before call law.2.2.1 clockBound pcBound
  have byte := Soundness.tableByte_syscallEventOfRow row (syscallInstruction_selectors before call) rfl
  rw [decoded] at byte
  have one : call.tableByte = 1 := by change (0x10109 : ℕ) / 256 % 256 = 1; decide
  have on : SyscallInstrsChip.tableByte row = 1 := by
    apply ZMod.val_injective
    exact byte.symm.trans (one.trans (by decide))
  have bounds := law.2.2.2 one
  have arm : SyscallInstrsChip.DispatchArm.Spec (SyscallInstrsChip.toDispatchArm row) := fun _ =>
    ⟨Word.ofNat_limb3_eq_zero bounds.1, Word.ofNat_limb3_eq_zero bounds.2⟩
  have id : call.syscallId = 9 := by change (0x10109 : ℕ) % 256 = 9; decide
  obtain ⟨gates, sel, writeA, writeS, dispatchA, dispatchS, bA, bS, cA, cS, commitA, commitS, bytes⟩ :=
    syscallInstruction_arms before call ⟨Or.inr on, arm⟩ law.2.1
      (by simp [id, SyscallInstrsChip.haltCode]) (by simp [id, SyscallInstrsChip.commitCode, SyscallInstrsChip.commitDeferredCode])
      (by simp [id, SyscallInstrsChip.commitCode]) (by simp [id, SyscallInstrsChip.commitDeferredCode])
  obtain ⟨cpu, a, b, c⟩ := syscallInstruction_readers (p := SP1Prime) before call phase
    (scheduleAccessPlan_previous_lt (syscallRegisterPlan_wellFormed call) prior)
  obtain ⟨pcA, pcS⟩ := syscallInstruction_pcArm (p := SP1Prime) before call
  refine ⟨decoded, fun _ _ => ⟨?_, Or.inr rfl, fun _ => Or.inr ?_⟩⟩
  · exact ⟨gates, cpu, a, b, c, sel, writeA, writeS, pcA, pcS, dispatchA, dispatchS, bA, bS,
      cA, cS, commitA, commitS, syscallInstruction_pulledFacts before call, bytes⟩
  · change Word.ofNat Semantics.Keccak.code.toNat = Word.ofBitVec64 (p := SP1Prime) Semantics.Keccak.code
    apply Word.eq_of_toBitVec64_eq (Word.isU64_ofNat _) (Word.isU64_ofBitVec64 _)
    rw [Word.toBitVec64_ofNat, Word.toBitVec64_ofBitVec64, BitVec.ofNat_toNat]
    rfl

/-- The physical controller and its rounds can be built from the current RAM frontier. -/
theorem physical_call (memory : ByteMemory) (before : AccessFrontier) (ptr clk : ℕ)
    (allowed : ptr % 8 = 0 ∧ 2 ^ 16 ≤ ptr ∧ ptr + 200 < 2 ^ 48)
    (phase : clk % 8 = 1) (bounded : clk < 2 ^ 48) (prior : before.BoundedAt (clk - 1)) :
    let c := Controller.populate (p := SP1Prime) memory ptr clk (fun i => before (.ram (laneCell ptr i)))
    let r := Permute.chain (Semantics.Keccak.input memory ptr) c.clkHigh c.clkLow c.stateAddr.addr
    Controller.Assumptions c ∧ Controller.Spec c ∧ (∀ i : Fin 24, Permute.Spec (r i)) ∧
      Controller.RoundLedger {c} ↑(List.ofFn r) := by
  obtain ⟨a, s, valid, paid⟩ := Controller.populate_complete (p := SP1Prime) memory ptr clk
    (fun i => before (.ram (laneCell ptr i))) allowed.1 allowed.2.1 allowed.2.2 phase bounded
    (fun i => by have := prior (.ram (laneCell ptr i)); omega)
  exact ⟨a, s, fun i => valid _ (List.mem_ofFn.mpr ⟨i, rfl⟩), paid⟩

/-- The instruction at this cut and, for Keccak, the extra physical inputs demanded by it. -/
inductive Row where
  /-- Ordinary instructions and inline ECALLs use the original compiler and access scheduler. -/
  | core (row : MixedCompiledRow)
  /-- The incoming register timestamps also determine the CPU's physical ECALL input. -/
  | keccak (cpu : SyscallInstrsChip.Inputs SP1Field) (controller : Controller.Inputs SP1Field)
      (rounds : Fin 24 → Permute.Inputs SP1Field)

/-- Outputs from one successful semantic supervisor retirement. -/
@[expose] def compileRow? (program : GuestProgram) (s next : ExecutionSnapshot) (before : AccessFrontier)
    (label : ExecutionEvent) : Option (Row × AccessFrontier) := do
  if let .syscall call := label then
    if call.rawCode = Semantics.Keccak.code then
      let ptr := call.arg1.toNat
      let controller := Controller.populate (p := SP1Prime) s.sail.memory ptr s.clock (fun i => before (.ram (laneCell ptr i)))
      let rounds := Permute.chain (Semantics.Keccak.input s.sail.memory ptr) controller.clkHigh controller.clkLow controller.stateAddr.addr
      return (.keccak (syscallInstruction before call) controller rounds, afterCall before s.clock call)
  let (compiled, after) ← SparseTape.compileRow? program s next before label
  return (.core compiled, after)

/-- All chronological inputs and the complete outgoing snapshot and timestamp frontier. -/
structure Tape where
  /-- One output per input event, in execution order. -/
  rows : List Row
  /-- Complete state after the last retirement. -/
  final : ExecutionSnapshot
  /-- Most recent access timestamp at every RAM and register key. -/
  frontier : AccessFrontier

/-- Compile against actual replayed states, threading the final word writes into the next row. -/
@[expose] def compile? (host : HostPolicy) (program : GuestProgram) (s : ExecutionSnapshot) (before : AccessFrontier) :
    List ExecutionEvent → Option Tape
  | [] => some ⟨[], s, before⟩
  | event :: rest => do
    let next ← supervisorStep? host program s event
    let (row, after) ← compileRow? program s next before event
    let suffix ← compile? host program next after rest
    return { suffix with rows := row :: suffix.rows }

/-- Every successful compilation returns one row per event and exactly the replayed final state. -/
theorem compile_replay {host : HostPolicy} {program : GuestProgram} {s : ExecutionSnapshot} {before : AccessFrontier}
    {events : List ExecutionEvent} {tape : Tape} (built : compile? host program s before events = some tape) :
    tape.rows.length = events.length ∧ replaySupervisor? host program s events = some tape.final := by
  induction events generalizing s before tape with
  | nil =>
    obtain rfl := Option.some.inj built
    exact ⟨rfl, rfl⟩
  | cons e rest ih =>
    obtain ⟨next, head, ran⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨⟨row, out⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨suffix, compiled, same⟩ := Option.bind_eq_some_iff.mp ran
    cases Option.some.inj same
    obtain ⟨length, final⟩ := ih compiled
    exact ⟨congrArg Nat.succ length, Option.bind_eq_some_iff.mpr ⟨next, head, final⟩⟩

open FormalModel.Shard LeanRV64D

private theorem compile_of_replay (p : ℕ) (image : ProgramImage) (valid : image.Valid)
    (decodable : image.Decodable) (source final : ExecutionSnapshot) (events : List ExecutionEvent)
    (before : AccessFrontier) (cfg : SailConfigured source.realize.sail)
    (loaded : RomLoaded (image.toGuestProgram valid) source.realize.sail)
    (ran : replaySupervisor? (policy p image) (image.toGuestProgram valid) source events = some final) :
    ∃ tape, compile? (policy p image) (image.toGuestProgram valid) source before events = some tape ∧ tape.final = final := by
  let program := image.toGuestProgram valid
  let host := policy p image
  induction events generalizing source before with
  | nil => exact ⟨_, rfl, Option.some.inj ran⟩
  | cons e rest ih =>
    obtain ⟨next, first, later⟩ := Option.bind_eq_some_iff.mp ran
    have ⟨step, encoded⟩ := (supervisor_one_iff valid decodable (host := host) rfl cfg loaded e).mp
      ⟨next, first, rfl⟩
    have frame := supervisor_frame step cfg loaded
    have found : ∃ pair, compileRow? program source next before e = some pair := by
      cases e with
      | syscall call =>
        by_cases k : call.rawCode = Semantics.Keccak.code <;> simp [compileRow?, k, SparseTape.compileRow?]
      | ordinary =>
        have present (address : ℕ) (inside : address < NativeLayout.sailMemory.upper) :
            (source.realize.sail.mem.get? address).isSome := by
          change ((source.sail.memory.toSailMemory (2 ^ 48)).get? address).isSome
          rw [ByteMemory.toSailMemory_get?, ite_eq_left inside]
          rfl
        obtain ⟨view, plan, projected, accesses, _, _⟩ := ExecutionStep.project_ordinary step cfg loaded (encoded.2 rfl) present
        obtain ⟨row, generated⟩ := instructionEventReady_iff.mp
          (instructionEventReady_of_projection projected accesses before source.clock)
        have actual := (projectInstruction?_eq decodable source.sail next.sail cfg).trans projected
        exact ⟨(.core (.ordinary row), row.nextFrontier), by simp [compileRow?, SparseTape.compileRow?, actual, generated, program]⟩
    obtain ⟨⟨row, outgoing⟩, made⟩ := found
    obtain ⟨suffix, built, same⟩ := ih next outgoing frame.1 (image.romLoaded_of_readOnly valid frame.2 loaded) later
    exact ⟨{ suffix with rows := row :: suffix.rows }, by simp [compile?, first, made, built, program], same⟩

/-- For any incoming frontier, the chronological compiler constructs a tape at a specified
full endpoint exactly when the encoded supervisor has that mixed execution. -/
theorem compile_iff_execution (p : ℕ) (image : ProgramImage) (source : ExecutionSnapshot)
    (target : ExecutionState) (events : List ExecutionEvent) (before : AccessFrontier)
    (initial : ExecutionSourceValid image source) :
    (∃ tape, compile? (policy p image) image.program source before events = some tape ∧ tape.final.realize = target) ↔
      (Semantics.Keccak.machine (policy p image) image.program).Trace source.realize events target := by
  rw [← replay_withKeccak_iff p image source target events initial]
  constructor
  · rintro ⟨tape, built, final⟩
    exact ⟨_, (compile_replay built).2, final⟩
  · rintro ⟨final, ran, same⟩
    rw [image.program_eq initial.1.1] at ran ⊢
    obtain ⟨tape, built, last⟩ := compile_of_replay p image initial.1.1 initial.1.2.1 source final events before
      initial.configured initial.romLoaded ran
    exact ⟨tape, built, last ▸ same⟩

end SP1Clean.TraceGen.SparseTape.Supervisor
