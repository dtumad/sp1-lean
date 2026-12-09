/-
Authors: Devon Tuma
-/
import SP1Clean.FormalModel.BootClaim
import SP1Clean.Semantics.Memory.MemoryPatch

/-! # Opening a boot endpoint over its public RAM image

Only changed RAM words travel with the final Sail register file and private host streams.
The boot claim supplies the exit status, public output and both commitment banks.
-/

namespace SP1Clean.FormalModel.BootClaim
open Semantics Machine

/-- Private endpoint data for a boot claim. RAM cell indices address aligned eight-byte words. -/
structure TargetOpening where
  /-- The complete final Sail register file, including non-GPR registers. -/
  registers : SailRegisterFile.Map
  /-- Distinct aligned RAM cells whose final values differ from the boot image. -/
  ram : List (RamCell × BitVec 64)
  /-- Final Sail cycle count. -/
  cycleCount : Nat
  /-- Diagnostic output accumulated by Sail. -/
  sailOutput : Array String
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

private def ramWord : MemLoc × BitVec 64 → Option (RamCell × BitVec 64)
  | (.ram cell, word) => some (cell, word)
  | (.reg _, _) => none

/-- Tagged changes for the existing native sparse-memory decoder. -/
def entries (o : TargetOpening) : List (MemLoc × BitVec 64) :=
  o.ram.map fun e => (.ram e.1, e.2)

/-- Rebuild every endpoint field before installing its physical providers. -/
def snapshot (o : TargetOpening) (c : BootClaim) : ExecutionSnapshot :=
  { sail := ⟨o.registers, (c.image.memorySnapshot.applyPatch o.entries).memory, o.cycleCount, o.sailOutput⟩
    host := { io := ⟨o.remaining.hints, c.output⟩, replies := o.remaining.replies, requests := o.requests,
              stdout := o.stdout, stderr := o.stderr, exitCode := some c.exitCode,
              committed := c.commitments.committed, deferred := c.commitments.deferred }
    clock := o.clock }

/-- Open each changed RAM word once. The full Sail register file preserves optional and non-GPR registers. -/
def ofSnapshot (c : BootClaim) (t : ExecutionSnapshot) : TargetOpening :=
  { registers := t.sail.registers, ram := (c.image.memorySnapshot.patch t.sail.memorySnapshot).filterMap ramWord
    cycleCount := t.sail.cycleCount, sailOutput := t.sail.output, clock := t.clock
    remaining := ⟨t.host.io.hints, t.host.replies⟩, requests := t.host.requests,
    stdout := t.host.stdout, stderr := t.host.stderr }

private theorem ramOnly (es : List (MemLoc × BitVec 64)) :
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

private theorem ramMemory (s : MemorySnapshot) (es : List (MemLoc × BitVec 64)) :
    (s.applyPatch ((es.filterMap ramWord).map fun e => (.ram e.1, e.2))).memory = (s.applyPatch es).memory := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨(_ | cell), word⟩
    · rw [List.filterMap_cons_none (by rfl)]
      exact ih
    · rw [List.filterMap_cons_some (b := (cell, word)) (by rfl)]
      exact congrArg (fun m : ByteMemory => m.writeBytes (cell.toNat * 8) (MemorySnapshot.wordBytes word).toList) ih

private theorem restored_sail (c : BootClaim) (t : ExecutionSnapshot) :
    ((ofSnapshot c t).snapshot c).sail.realize = t.sail.realize := by
  rw [SailSnapshot.realize_eq_iff]
  simp only [snapshot, ofSnapshot, entries, ramMemory, true_and, and_true, eq_self]
  let s := c.image.memorySnapshot
  let dst := t.sail.memorySnapshot
  change ∀ a < 2 ^ 48, (s.applyPatch (s.patch dst)).memory.read a = dst.memory.read a
  exact (MemorySnapshot.patch_roundtrip s dst).2

/-- Restore the complete realized execution state, even if the supplied sparse byte history
contains shadowed writes or out-of-window addresses. -/
theorem snapshot_realize (c : BootClaim) (t : ExecutionSnapshot) {events : List ExecutionEvent}
    (obs : c.observes t.host events = true) : ((ofSnapshot c t).snapshot c).realize = t.realize := by
  simp only [observes, observesCalls, Bool.and_eq_true, beq_iff_eq] at obs
  obtain ⟨⟨⟨⟨⟨ex, out⟩, committed⟩, deferred⟩, _⟩, _⟩ := obs
  have host : ((ofSnapshot c t).snapshot c).host = t.host := by
    change HostState.mk ⟨t.host.io.hints, c.output⟩ t.host.replies _ _ t.host.requests t.host.stdout t.host.stderr _ = t.host
    simp only [← ex, ← out, ← committed, ← deferred]
  have clock : ((ofSnapshot c t).snapshot c).clock = t.clock := by simp only [snapshot, ofSnapshot]
  simp only [ExecutionSnapshot.realize, restored_sail, host, clock]

end TargetOpening
end SP1Clean.FormalModel.BootClaim
