import SP1Clean.FormalModel.BootTarget

/-! # One memory opening for a boot endpoint

The private control and host data carry no integer register vector or byte memory.
A single sequence of tagged edits supplies both. Restoring a valid patch preserves
the precise sparse byte history and every architectural register.
-/

namespace SP1Clean.FormalModel.BootClaim
open Semantics Machine

/-- Control and host data left after placing the writable integer registers and RAM
in the same memory opening. -/
structure EndpointData where
  /-- Current program counter. -/
  pc : BitVec 64
  /-- Saved successor of the latest ordinary instruction. -/
  nextPC : BitVec 64
  /-- Final Sail instruction counter. -/
  retired : BitVec 64
  /-- Sail's retirement flag. -/
  increment : Bool
  /-- Native execution clock. -/
  clock : Nat
  /-- Unconsumed hints and host replies. -/
  remaining : HostInputs
  /-- Accumulated hook requests. -/
  requests : List HookRequest
  /-- Standard output. -/
  stdout : Bytes
  /-- Standard error. -/
  stderr : Bytes

namespace EndpointData

/-- Preserve all fields of an endpoint that do not belong to the memory opening. -/
def ofOpening (o : TargetOpening) : EndpointData :=
  ⟨o.registers.pc, o.registers.nextPC, o.registers.retired, o.registers.increment,
    o.clock, o.remaining, o.requests, o.stdout, o.stderr⟩

/-- Read x1 through x31 from the patched image and retain the RAM subsequence
in the original order. Neither projection canonicalizes the submitted list. -/
def opening (d : EndpointData) (c : BootClaim) (es : List (MemLoc × BitVec 64)) : TargetOpening :=
  let m := c.image.memorySnapshot.applyPatch es
  { registers := ⟨BootRegisters.writable m, d.pc, d.nextPC, d.retired, d.increment⟩
    ram := es.filterMap TargetOpening.ramWord
    clock := d.clock
    remaining := d.remaining
    requests := d.requests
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
theorem snapshot_memory (d : EndpointData) (c : BootClaim) (es : List (MemLoc × BitVec 64))
    (valid : (c.image.memorySnapshot.applyPatch es).Valid) :
    ((d.opening c es).snapshot c).sail.memorySnapshot = c.image.memorySnapshot.applyPatch es := by
  apply memory_eq (SailSnapshot.memorySnapshot_valid _) valid
  · exact BootRegisters.writable_restore (d.opening c es).registers c _ rfl
  · simp only [opening, TargetOpening.snapshot, SailSnapshot.memorySnapshot,
      TargetOpening.entries, TargetOpening.ramMemory]

/-- Every canonical patch to a Sail endpoint respects x0, regardless of its RAM history. -/
theorem valid_patch (c : BootClaim) (t : ExecutionSnapshot) :
    (c.image.memorySnapshot.applyPatch (c.image.memorySnapshot.patch t.sail.memorySnapshot)).Valid := by
  rw [MemorySnapshot.Valid, (MemorySnapshot.patch_roundtrip ..).1]
  exact t.sail.memorySnapshot_valid

/-- Opening an honest endpoint from its canonical memory patch recovers the exact
target data, including the order of RAM cells, control registers and host streams. -/
theorem opening_ofSnapshot (c : BootClaim) (t : ExecutionSnapshot) :
    (ofOpening (TargetOpening.ofSnapshot c t)).opening c (c.image.memorySnapshot.patch t.sail.memorySnapshot) =
      TargetOpening.ofSnapshot c t := by
  have eq : BootRegisters.writable (c.image.memorySnapshot.applyPatch (c.image.memorySnapshot.patch t.sail.memorySnapshot)) =
      BootRegisters.writable t.sail.memorySnapshot := by
    unfold BootRegisters.writable
    rw [(MemorySnapshot.patch_roundtrip ..).1]
  simp only [opening, eq, ofOpening, TargetOpening.ofSnapshot, BootRegisters.capture]

end EndpointData
end SP1Clean.FormalModel.BootClaim
