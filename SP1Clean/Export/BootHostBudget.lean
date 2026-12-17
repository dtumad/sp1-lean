/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.BootAdvice
public import SP1Clean.Semantics.Resources.ExecutionResources
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Host bytes at the two boot boundaries

The host charges six length words, two 32-byte commitment banks and five
exit-status bytes before counting variable payloads. A live queue position
already pays for one byte of a marker's eight-byte length word. Both formulas
use the decoded advice, without assuming that a run produced it.
-/

public section

namespace SP1Clean.Export.BootHostBudget

open Gadgets Semantics Machine FormalModel BootClaim BootExecution

/-- Hook records retained after consuming the indicated public prefix. -/
@[expose] def hooks (c : BootClaim) (used : Nat) : Nat :=
  ((c.publicInputs.replies.drop used).map HookReply.payloadCost).sum +
    (((c.publicInputs.replies.take used).map HookReply.request).map HookRequest.payloadCost).sum

/-- A consumed reply keeps its request. Only its hint list leaves this charge. -/
theorem hooks_add_used (c : BootClaim) (used : Nat) :
    hooks c used + ((c.publicInputs.replies.take used).map fun r => hintPayloadCost r.hints).sum =
      (c.publicInputs.replies.map HookReply.payloadCost).sum := by
  have split := congrArg (fun rs : List HookReply => (rs.map HookReply.payloadCost).sum)
    (List.take_append_drop used c.publicInputs.replies)
  rw [List.map_append, List.sum_append] at split
  have cost (rs : List HookReply) :
      (rs.map HookReply.payloadCost).sum =
        (rs.map (HookRequest.payloadCost ∘ HookReply.request)).sum +
          (rs.map fun r => hintPayloadCost r.hints).sum :=
    List.sum_map_add (l := rs) (f := HookRequest.payloadCost ∘ HookReply.request)
      (g := fun r => hintPayloadCost r.hints)
  rw [← split, cost (c.publicInputs.replies.take used), hooks, List.map_map]
  omega

/-- Each queue marker occupies one live slot, even for an empty buffer. -/
theorem queue_cost (xs : List Bytes) :
    (xs.map bytePayloadCost).sum = 7 * xs.length + ByteChunks.cost xs := by
  induction xs with
  | nil => rfl
  | cons bs xs ih =>
    simp only [List.map_cons, List.sum_cons, bytePayloadCost, ByteChunks.cost, List.length_cons] at *
    omega

/-- At boot, the marker and live counts describe just the private suffix. -/
@[expose] def initial (c : BootClaim) (markers live : Nat) : Nat :=
  117 + (c.publicInputs.hints.map bytePayloadCost).sum +
    (c.publicInputs.replies.map HookReply.payloadCost).sum + 7 * markers + live

/-- At HALT, the queue counts describe the whole remaining queue. -/
@[expose] def final (c : BootClaim) (markers live stdout stderr used : Nat) : Nat :=
  117 + c.output.length + 7 * markers + live + stdout + stderr + hooks c used

private theorem host (h : HostState) :
    h.payloadCost = 117 + (h.io.hints.map bytePayloadCost).sum + h.io.publicOutput.length +
      h.stdout.length + h.stderr.length +
      ((h.replies.map HookReply.payloadCost).sum + (h.requests.map HookRequest.payloadCost).sum) := by
  simp only [HostState.payloadCost, hintPayloadCost, bytePayloadCost]
  omega

variable {cap : AdviceCapacity} (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)

theorem initial_eq :
    (c.boot (ByteChunks.opened x.source)).host.payloadCost =
      initial c (ByteChunks.opened x.source).length (ByteChunks.cost (ByteChunks.opened x.source)) := by
  rw [host, initial]
  change 117 + ((c.publicInputs.hints ++ ByteChunks.opened x.source).map bytePayloadCost).sum +
    (c.publicInputs.replies.map HookReply.payloadCost).sum = _
  rw [List.map_append, List.sum_append, queue_cost (ByteChunks.opened x.source)]
  omega

theorem final_eq (pc : BitVec 64) (clock : Nat) (es : List (MemLoc × BitVec 64)) :
    (((Advice.endpoint c x).opening pc clock es).snapshot c).host.payloadCost =
      final c (ByteChunks.opened x.target).length (ByteChunks.cost (ByteChunks.opened x.target))
        (ByteBuffer.opened x.stdout).length (ByteBuffer.opened x.stderr).length
        (PrefixMask.length x.repliesUsed) := by
  rw [host, final]
  change 117 + ((ByteChunks.opened x.target).map bytePayloadCost).sum + c.output.length +
    (ByteBuffer.opened x.stdout).length + (ByteBuffer.opened x.stderr).length +
    hooks c (PrefixMask.length x.repliesUsed) = _
  rw [queue_cost]
  omega

/-- Both boot openings have an empty Sail output array. Its length word
is charged separately from the host and RAM. -/
theorem boundary_eq (s : ExecutionSnapshot) (empty : s.sail.output = #[]) :
    s.resources .boundaryBytes =
      (s.sail.memory.supportBelow NativeLayout.sailMemory.upper).card + s.host.payloadCost + 8 := by
  simp [ExecutionSnapshot.resources, empty]

end SP1Clean.Export.BootHostBudget
