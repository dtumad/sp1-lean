module

public import SP1Clean.FormalModel.BootTarget

/-! # One memory opening for a boot endpoint

The private control and host data carry no integer register vector or byte memory.
A single sequence of tagged edits supplies both. Restoring a valid patch preserves
the precise sparse byte history and every architectural register.
-/

public section

namespace SP1Clean.FormalModel.BootClaim
open Semantics Machine

/-- The header supplies the final PC and clock. A single position in the public reply queue
supplies both the guest requests and the remaining replies. -/
structure EndpointData (c : BootClaim) where
  /-- Saved successor of the latest ordinary instruction. -/
  nextPC : BitVec 64
  /-- Final Sail instruction counter. -/
  retired : BitVec 64
  /-- Sail's retirement flag. -/
  increment : Bool
  /-- Outstanding hints, including any delivered by WRITE. -/
  remainingHints : List Bytes
  /-- How many of the supplied hook replies were consumed, in order. -/
  consumed : Fin (c.publicInputs.replies.length + 1)
  /-- Standard output. -/
  stdout : Bytes
  /-- Standard error. -/
  stderr : Bytes

namespace EndpointData

/-- Project the residual fields and count consumed replies. -/
@[expose] def ofOpening (c : BootClaim) (o : TargetOpening) : EndpointData c :=
  ⟨o.registers.nextPC, o.registers.retired, o.registers.increment, o.remaining.hints,
    ⟨c.publicInputs.replies.length - o.remaining.replies.length, by omega⟩, o.stdout, o.stderr⟩

/-- Read x1 through x31 from the patched image and retain the RAM subsequence
in the original order. Neither projection canonicalizes the submitted list. -/
@[expose] def opening {c : BootClaim} (d : EndpointData c) (pc : BitVec 64) (clock : Nat)
    (es : List (MemLoc × BitVec 64)) : TargetOpening :=
  let m := c.image.memorySnapshot.applyPatch es
  { registers := ⟨BootRegisters.writable m, pc, d.nextPC, d.retired, d.increment⟩
    ram := es.filterMap TargetOpening.ramWord
    clock := clock
    remaining := ⟨d.remainingHints, c.publicInputs.replies.drop d.consumed.val⟩
    requests := (c.publicInputs.replies.take d.consumed.val).map HookReply.request
    stdout := d.stdout
    stderr := d.stderr }

/-- The architectural x0 constraint supplies the only word missing from the 31
writable registers. -/
private theorem registers_eq {s m : MemorySnapshot} (left : s.Valid) (right : m.Valid)
    (eq : BootRegisters.writable s = BootRegisters.writable m) : s.registers = m.registers := by
  apply Vector.ext
  intro i hi
  cases i with
  | zero => exact left.trans right.symm
  | succ j =>
    have same := congrArg (fun v => v[j]'(by omega)) eq
    simpa only [BootRegisters.writable, Vector.getElem_ofFn] using same

private theorem memory_eq {s m : MemorySnapshot} (left : s.Valid) (right : m.Valid)
    (regs : BootRegisters.writable s = BootRegisters.writable m) (ram : s.memory = m.memory) :
    s = m := by
  have equal := registers_eq left right regs
  cases s
  cases m
  exact congrArg₂ MemorySnapshot.mk equal ram

/-- Recover the exact patched native snapshot for any edit list. The x0 check
is necessary because an attempted write to x0 is discarded by the Sail projection. -/
theorem snapshot_memory {c : BootClaim} (d : EndpointData c) (pc : BitVec 64) (clock : Nat)
    (es : List (MemLoc × BitVec 64))
    (valid : (c.image.memorySnapshot.applyPatch es).Valid) :
    ((d.opening pc clock es).snapshot c).sail.memorySnapshot = c.image.memorySnapshot.applyPatch es := by
  apply memory_eq (SailSnapshot.memorySnapshot_valid _) valid
  · exact BootRegisters.writable_restore (d.opening pc clock es).registers c _ rfl
  · simp only [opening, TargetOpening.snapshot, SailSnapshot.memorySnapshot,
      TargetOpening.entries, TargetOpening.ramMemory]

/-- Every canonical patch to a Sail endpoint respects x0, regardless of its RAM history. -/
theorem valid_patch (c : BootClaim) (t : ExecutionSnapshot) :
    (c.image.memorySnapshot.applyPatch (c.image.memorySnapshot.patch t.sail.memorySnapshot)).Valid := by
  rw [MemorySnapshot.Valid, (MemorySnapshot.patch_roundtrip ..).1]
  exact t.sail.memorySnapshot_valid

/-- Opening an honest endpoint from its canonical memory patch recovers the exact
target data, including the order of RAM cells, control registers and host streams. -/
theorem opening_ofSnapshot (c : BootClaim) (t : ExecutionSnapshot) (used : List HookReply)
    (replies : c.publicInputs.replies = used ++ t.host.replies)
    (requests : t.host.requests = used.map HookReply.request) :
    let o := TargetOpening.ofSnapshot c t
    (ofOpening c o).opening o.registers.pc o.clock (c.image.memorySnapshot.patch t.sail.memorySnapshot) =
      TargetOpening.ofSnapshot c t := by
  intro o
  have eq : BootRegisters.writable (c.image.memorySnapshot.applyPatch (c.image.memorySnapshot.patch t.sail.memorySnapshot)) =
      BootRegisters.writable t.sail.memorySnapshot := by
    unfold BootRegisters.writable
    rw [(MemorySnapshot.patch_roundtrip ..).1]
  have consumed : c.publicInputs.replies.length - t.host.replies.length = used.length := by
    rw [replies, List.length_append]
    omega
  have suffix : c.publicInputs.replies.drop (c.publicInputs.replies.length - t.host.replies.length) =
      t.host.replies := by rw [consumed, replies, List.drop_left]
  have prefixEq : (c.publicInputs.replies.take (c.publicInputs.replies.length - t.host.replies.length)).map
      HookReply.request = t.host.requests := by rw [consumed, replies, List.take_left, requests]
  simp only [opening, o, eq, ofOpening, TargetOpening.ofSnapshot, BootRegisters.capture, suffix, prefixEq]

end EndpointData
end SP1Clean.FormalModel.BootClaim
