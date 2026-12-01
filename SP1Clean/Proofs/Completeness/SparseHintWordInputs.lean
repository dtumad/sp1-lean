import SP1Clean.Proofs.Completeness.HintReadTables

/-! # Finite HINT_READ word inputs at a retirement

The pointer and node come from the persistent queue at the cut. The displaced RAM
word comes directly from the incoming sparse memory and its timestamp from the
current access frontier. Every padded word, including the final one, is retained.
-/

namespace SP1Clean.TraceGen.HintReadTransfers
open Semantics Machine FormalModel.Shard HintQueue

private abbrev Entry := Bool × HintReadWordChip.RowInput (ZMod SP1Prime)

/-- Emit the exact word burst of one call using the native finite data carried to its cut. -/
def sparseInputs? (sail : SailSnapshot) (frontier : AccessFrontier) (cursor : Store × Nat) :
    ExecutionEvent → Option (List Entry)
  | .ordinary => some []
  | .syscall call =>
    if call.rawCode = SyscallKind.hintRead.code then do
      let node ← node? cursor.1 cursor.2
      let request : Request := ⟨call.clock, cursor.2, call.arg1.toNat, node.bytes⟩
      return request.rowsFrom frontier sail.memory.readWord
    else some []

/-- The finite compiler agrees with the physical history at the same position in an
admissible run. The HINT_READ span and node validity follow from the original call. -/
theorem sparseInputs?_at {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {cut : ℕ} {event : ExecutionEvent} (atEvent : events[cut]? = some event)
    (before : ExecutionSnapshot) (frontier : AccessFrontier) (cursor : Store × Nat)
    (atCut : mixedAccessPrefix (policy SP1Prime image) image.program source.realize events cut = some (before.realize,frontier))
    (atStore : storeAfter? (policy SP1Prime image) image.program source.realize (events.take cut)
      (ofList source.host.io.hints) = some cursor) :
    ∃ words, sparseInputs? before.sail frontier cursor event = some words ∧
      rowsAt? image source events cut = some words := by
  cases event with
  | ordinary => exact ⟨[],rfl,by simp [rowsAt?,atEvent]⟩
  | syscall call =>
    by_cases read : call.rawCode = SyscallKind.hintRead.code
    · obtain ⟨_,_,_,ptr,_,bytes,_,_,arrived,_,stored,_,node,_,_,_,_,_,span,_⟩ :=
        of_admissibleExecution run atEvent read
      cases Option.some.inj (atCut.symm.trans arrived)
      cases Option.some.inj (atStore.symm.trans stored)
      let req : Request := ⟨call.clock, cursor.2, call.arg1.toNat, bytes⟩
      refine ⟨req.rowsFrom frontier before.sail.memory.readWord, by simp [sparseInputs?,read,node,req], ?_⟩
      rw [req.rowsFrom_snapshot frontier before.sail span]
      simp [rowsAt?,atEvent,read,atCut,atStore,node,req]
      rfl
    · exact ⟨[],by simp [sparseInputs?,read],by simp [rowsAt?,atEvent,read]⟩

end SP1Clean.TraceGen.HintReadTransfers
