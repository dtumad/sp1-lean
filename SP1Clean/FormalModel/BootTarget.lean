/-
Authors: Devon Tuma
-/
module

public import SP1Clean.FormalModel.BootFrame
public import SP1Clean.Semantics.Memory.MemoryPatch

/-! # Opening a boot endpoint over its public RAM image

The endpoint contains writable register values, changed RAM words, the execution clock
and private host streams. Boot supplies the preserved Sail state, exit status, public
output and both commitment banks.
-/

public section

namespace SP1Clean.FormalModel.BootClaim
open Semantics Machine

/-- Private endpoint data for a boot claim. RAM cell indices address aligned eight-byte words. -/
structure TargetOpening where
  /-- Final writable integer registers, program counters and retirement values. -/
  registers : BootRegisters
  /-- Distinct aligned RAM cells whose final values differ from the boot image. -/
  ram : List (RamCell × BitVec 64)
  /-- Final native execution clock. -/
  clock : Nat
  /-- Unconsumed hint buffers and external hook replies. -/
  remaining : HostInputs
  /-- Requests recorded by the host. -/
  requests : List HookRequest
  /-- Bytes written to standard output. -/
  stdout : Bytes
  /-- Bytes written to standard error. -/
  stderr : Bytes

namespace TargetOpening

/-- Keep the cell index and value of a tagged RAM edit, discarding register edits. -/
@[expose] def ramWord : MemLoc × BitVec 64 → Option (RamCell × BitVec 64)
  | (.ram cell, word) => some (cell, word)
  | (.reg _, _) => none

/-- Tagged changes for the existing native sparse-memory decoder. -/
@[expose] def entries (o : TargetOpening) : List (MemLoc × BitVec 64) :=
  o.ram.map fun e => (.ram e.1, e.2)

/-- Rebuild every endpoint field before installing its physical providers. -/
@[expose] def snapshot (o : TargetOpening) (c : BootClaim) : ExecutionSnapshot :=
  { sail := { (c.boot []).sail with
        registers := o.registers.restore c
        memory := (c.image.memorySnapshot.applyPatch o.entries).memory }
    host := { io := ⟨o.remaining.hints, c.output⟩, replies := o.remaining.replies, requests := o.requests,
              stdout := o.stdout, stderr := o.stderr, exitCode := some c.exitCode,
              committed := c.commitments.committed, deferred := c.commitments.deferred }
    clock := o.clock }

/-- Open each changed RAM word once and project the writable Sail registers. -/
@[expose] def ofSnapshot (c : BootClaim) (t : ExecutionSnapshot) : TargetOpening :=
  { registers := BootRegisters.capture t.sail
    ram := (c.image.memorySnapshot.patch t.sail.memorySnapshot).filterMap ramWord
    clock := t.clock
    remaining := ⟨t.host.io.hints, t.host.replies⟩, requests := t.host.requests,
    stdout := t.host.stdout, stderr := t.host.stderr }

/-- Retagging the projected list keeps exactly the RAM subsequence in its original order. -/
theorem ramOnly (es : List (MemLoc × BitVec 64)) :
    (es.filterMap ramWord).map (fun e => (MemLoc.ram e.1, e.2)) =
      es.filter (fun e => match e.1 with | .ram _ => true | .reg _ => false) := by
  induction es with
  | nil => rfl
  | cons e es ih => rcases e with ⟨(_ | _), _⟩ <;> simp [List.filterMap_cons, ramWord, ih]

/-- The honest opening contains exactly the RAM part of the minimal native change inventory. -/
theorem minimal (c : BootClaim) (t : ExecutionSnapshot) :
    c.image.memorySnapshot.minimalPatch (ofSnapshot c t).entries = true := by
  have source := MemorySnapshot.minimalPatch_patch c.image.memorySnapshot t.sail.memorySnapshot
  simp only [entries, ofSnapshot, ramOnly, MemorySnapshot.minimalPatch, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at source ⊢
  exact ⟨source.1.sublist ((List.filter_sublist ..).map _), fun e he => source.2 e (List.mem_of_mem_filter he)⟩

/-- Applying just the RAM subsequence preserves the entire sparse byte history. -/
theorem ramMemory (s : MemorySnapshot) (es : List (MemLoc × BitVec 64)) :
    (s.applyPatch ((es.filterMap ramWord).map fun e => (.ram e.1, e.2))).memory = (s.applyPatch es).memory := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨(_ | cell), word⟩
    · rw [List.filterMap_cons_none (by rfl)]
      exact ih
    · rw [List.filterMap_cons_some (b := (cell, word)) (by rfl)]
      exact congrArg (fun m : ByteMemory => m.writeBytes (cell.toNat * 8) (MemorySnapshot.wordBytes word).toList) ih

/-- Host observations can be restored before proving anything about the Sail path. -/
theorem snapshot_host (c : BootClaim) (t : ExecutionSnapshot) {events : List ExecutionEvent}
    (obs : c.observes t.host events = true) : ((ofSnapshot c t).snapshot c).host = t.host := by
  simp only [observes, observesCalls, Bool.and_eq_true, beq_iff_eq] at obs
  obtain ⟨⟨⟨⟨⟨ex, out⟩, committed⟩, deferred⟩, _⟩, _⟩ := obs
  change HostState.mk ⟨t.host.io.hints, c.output⟩ t.host.replies _ _ t.host.requests t.host.stdout t.host.stderr _ = t.host
  simp only [← ex, ← out, ← committed, ← deferred]

private theorem restored_memory (c : BootClaim) (t : ExecutionSnapshot) :
    ∀ a < 2^48, (c.image.memorySnapshot.applyPatch (ofSnapshot c t).entries).memory.read a =
      t.sail.memory.read a := by
  simp only [ofSnapshot, entries, ramMemory]
  let s := c.image.memorySnapshot
  let dst := t.sail.memorySnapshot
  change ∀ a < 2^48, (s.applyPatch (s.patch dst)).memory.read a = dst.memory.read a
  exact (MemorySnapshot.patch_roundtrip s dst).2

-- Keep the register insertion fold abstract when projecting the assembled state.
private theorem restore_fields (boot t : SailSnapshot) (regs : SailRegisterFile.Map) (ram : ByteMemory)
    (frame : regs = t.registers ∧ boot.cycleCount = t.cycleCount ∧ boot.output = t.output)
    (memory : ∀ a < 2^48, ram.read a = t.memory.read a) :
    ({boot with registers := regs, memory := ram} : SailSnapshot).realize = t.realize :=
  (SailSnapshot.realize_eq_iff ..).mpr ⟨frame.1, memory, frame.2⟩

private theorem restored_sail (c : BootClaim) (t : ExecutionSnapshot) {hints : List Bytes} {events : List ExecutionEvent}
    (run : Shard.ReleaseStatementExecution c.limits SP1Prime c.commitments c.image (c.boot hints) t events) :
    ((ofSnapshot c t).snapshot c).sail.realize = t.sail.realize :=
  restore_fields (c.boot []).sail t.sail ((BootRegisters.capture t.sail).restore c)
    (c.image.memorySnapshot.applyPatch (ofSnapshot c t).entries).memory
    (BootRegisters.restore_frame c t run) (restored_memory c t)

/-- Restore the complete realized execution state from an honest release path.
Shadowed writes and out-of-window addresses in the sparse history remain immaterial. -/
theorem snapshot_realize (c : BootClaim) (t : ExecutionSnapshot) {hints : List Bytes} {events : List ExecutionEvent}
    (run : Shard.ReleaseStatementExecution c.limits SP1Prime c.commitments c.image (c.boot hints) t events)
    (obs : c.observes t.host events = true) : ((ofSnapshot c t).snapshot c).realize = t.realize := by
  have clock : ((ofSnapshot c t).snapshot c).clock = t.clock := rfl
  simp only [ExecutionSnapshot.realize, restored_sail c t run, snapshot_host c t obs, clock]

end TargetOpening
end SP1Clean.FormalModel.BootClaim
