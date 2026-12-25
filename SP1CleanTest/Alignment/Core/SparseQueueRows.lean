module

meta import SP1Clean.Proofs.Completeness.SparseQueueRows
meta import SP1Clean.Proofs.Completeness.WriteAllocationSix
import SP1Clean.Proofs.Completeness.SparseQueueRows
public import SP1Clean.Proofs.Completeness.WriteAllocationSix

/-! # Mixed queue-clock regression with a pop, an empty hook and stdout -/

public section

namespace SP1CleanTest.Alignment.Core.SparseQueueRows
open SP1Clean SP1Clean.Semantics SP1Clean.TraceGen SP1Clean.Machine LeanRV64D

/-- Instructions for the mixed queue and three-descriptor WRITE fixture. -/
@[expose] def image : ProgramImage where
  entry := 65536
  rom := [(65536, 0x73), (65540, 0x0f100293), (65544, 0x73), (65548, 0x0f000293),
    (65552, 0x73), (65556, 0x00200293), (65560, 0x00e00513), (65564, 0x00008593),
    (65568, 0x73), (65572, 0x00f00513), (65576, 0x73), (65580, 0x00100513), (65584, 0x73)]
  image := [(71001, 9), (71002, 7)]

/-- Incoming empty hint, unaligned two-byte guest buffer and one supplied hook reply. -/
@[expose] def source : ExecutionSnapshot where
  sail := {
    registers := (((((configuredState 65536).regs.insert .x5 240).insert .x10 70000).insert
      .x11 0).insert .x12 2).insert .x1 71001
    memory := image.initialMemory }
  host := { io.hints := [[]], replies := [⟨⟨15, [9,7]⟩, []⟩] }
  clock := 1

private def call (clock : Nat) (pc : BitVec 64) (kind : SyscallKind) (x10 x11 result : BitVec 64) : ExecutionEvent :=
  .syscall ⟨clock,pc,pc+4,kind.code,x10,x11,result⟩

/-- HINT_LEN, HINT_READ and ordinary updates, followed by direct, hook and stdout WRITEs. -/
def events : List ExecutionEvent :=
  [call 1 65536 .hintLength 70000 0 0, .ordinary, call 273 65544 .hintRead 70000 0 241,
   .ordinary, call 545 65552 .hintLength 70000 0 (-1), .ordinary, .ordinary, .ordinary,
   call 833 65568 .write 14 71001 2, .ordinary, call 1105 65576 .write 15 71001 2,
   .ordinary, call 1377 65584 .write 1 71001 2]

private def boundary (q : HostHintQueue.State (ZMod SP1Prime)) : Nat × Nat × Nat :=
  (q.clk_low.val, Address.toNat q.head, Address.toNat q.allocated)

private def observed (result : List SparseQueue.Rows × SparseQueue.Cursor) : Bool :=
  let (rows, out) := result
  let hints := (rows.filterMap SparseQueue.Rows.hint).map fun r => match r with
    | .length empty r => (if empty then 0 else 1, boundary r.previous, boundary r.next)
    | .read r => (2, boundary r.previous, boundary r.next)
  let writes := rows.filterMap SparseQueue.Rows.write
  let opens := (writes.filterMap WriteEffects.Witness.Prepared.opening?).map fun o => (boundary o.previous, boundary o.outgoing)
  hints == [(1, (0,1,1), (1,1,1)), (2,(1,1,1),(273,0,1)), (0,(273,0,1),(545,0,1))] &&
    opens == [((545,0,1),(833,2,2)),((833,2,2),(1105,2,2))] &&
    writes.map (fun w => (w.packet.1, w.packet.2)) == List.replicate 3 (2, [0x070900]) &&
    out.queueClock == 1105 && out.dispatchClock == 1378 && out.state.clock == 1641 &&
    out.positions == ⟨2,0,0,1⟩ && out.state.host.io.hints == [[9,7]] && out.state.host.stdout == [9,7] &&
    out.store.1.size == 2 && out.store.2 == 2 && out.state.host.replies.isEmpty

/-- Popping an empty hint preserves the allocation frontier. The direct WRITE reuses the live
head and allocates at a fresh pointer. The empty hook advances the queue clock while stdout
advances only the dispatch clock. Every WRITE observes the same unaligned two-byte slice. -/
example : (SparseQueue.collect? image (SparseQueue.Cursor.initial source) events).any observed = true := by native_decide

private def allocationIndices (result : List SparseQueue.Rows × SparseQueue.Cursor) : Bool := Id.run do
  let (rows, out) := result
  let entries := (rows.filterMap SparseQueue.Rows.write).map
    (fun w => w.entry ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩)
  let some scheduled := WriteEffects.Witness.sixTables? entries source.host out.state.host | return false
  let some last := entries.getLast? | return false
  let some (_, repeated, _) := WriteEffects.Witness.blockIndices? (entries ++ [last]) source.host out.state.host | return false
  return scheduled.direct.map Fin.val == [0] && scheduled.publicReads.map Fin.val == [1,0] &&
    scheduled.returns.isEmpty && repeated.map Fin.val == [1,0,0]

/-- The direct hint uses its actual new word. The hook and stdout use distinct fixed rows
despite identical bytes, and repeating the stdout demand charges the same row again. -/
example : (SparseQueue.collect? image (SparseQueue.Cursor.initial source) events).any allocationIndices = true := by native_decide

end SP1CleanTest.Alignment.Core.SparseQueueRows
