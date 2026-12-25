module

public import SP1Clean.Proofs.Completeness.MemoryPayload
public import SP1Clean.Semantics.Resources.HostPayloadChange

/-! # Exact complete-boundary byte changes at mixed instruction cuts

The two frontiers come from the same compiled tape as the instruction and padded
HINT_READ records. Bounds belong at the incoming boundary and after each complete
retirement, including calls that touch many RAM words.
-/

public section

namespace SP1Clean.TraceGen.MixedMemoryHistory
open Semantics Machine FormalModel.Shard MemoryHistoryAccess

/-- The complete host and RAM change charged at one retirement.
Both maps range over that retirement's original Memory transfer list. -/
@[expose] def boundaryChange (host : PayloadChange) (records : List MemoryHistoryAccess) : PayloadChange :=
  ⟨host.consumed + (records.map fun r => payloadCost r.loc r.pulled).sum,
   host.produced + (records.map fun r => payloadCost r.loc r.pushed).sum⟩

/-- The exact change to the complete semantic boundary, read from the original
host interpreter and original Memory words of the one physical retirement. -/
theorem batch_boundaryPayload {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (i : Fin rows.length) {event : ExecutionEvent} (present : events[i.val]? = some event)
    {before next : ExecutionState} {incoming outgoing : AccessFrontier}
    (atCut : mixedAccessPrefix (policy SP1Prime image) image.program source.realize events i.val = some (before, incoming))
    (nextCut : mixedAccessPrefix (policy SP1Prime image) image.program source.realize events (i.val + 1) = some (next, outgoing)) :
    ∃ host, before.hostPayloadChange? (policy SP1Prime image) event = some host ∧
      let change := boundaryChange host (batch image source events rows i)
      next.boundaryPayload + change.consumed = before.boundaryPayload + change.produced := by
  obtain ⟨_, _, first, arrived, _⟩ := admissibleExecution_mixedAccessPrefix run i.val
  cases Option.some.inj (atCut.symm.trans arrived)
  obtain ⟨_, _, last, departed, _⟩ := admissibleExecution_mixedAccessPrefix run (i.val + 1)
  cases Option.some.inj (nextCut.symm.trans departed)
  obtain ⟨_, _, first', step⟩ := run.1.2.step_at present
  cases Option.some.inj (first.symm.trans first')
  have finalBytes := run.1.memory_present_prefix last
  rw [executionTrajectory_succ _ _ _ _ present, first, Option.bind_some, step.replay] at last
  cases Option.some.inj last
  have ram := (batch_records run routed i atCut nextCut).1.memorySupport_balance
    (run.1.memory_present_prefix first) finalBytes
  obtain ⟨host, got, accounted⟩ := step.hostPayload_balance
  refine ⟨host,got,?_⟩
  have frame := run.1.frame_prefix first
  simp only [boundaryChange, ExecutionState.boundaryPayload, (step.sailFrame frame.1 frame.2.1).output]
  omega

end SP1Clean.TraceGen.MixedMemoryHistory
