module

public import SP1Clean.Proofs.Completeness.SparseRows
public import SP1Clean.Proofs.Completeness.SparseQueueRows
public import SP1Clean.Proofs.Completeness.HintQueueReaders
public import SP1Clean.Proofs.Completeness.SparseHintWordInputs
public import SP1Clean.Proofs.Completeness.MixedMemoryHistory
import SP1ToMathlib.ListStateTraversal

/-! # Collecting native table inputs in one sparse retirement pass

One transition advances the guest, host and persistent queue. The instruction, ECALL,
WRITE, hint handlers and padded RAM words all draw their rows from that same cut.
The frontier retains earlier micro-accesses even when two instruction roles alias.
-/

public section

namespace SP1Clean.TraceGen.SparseTape
open Semantics Machine FormalModel.Shard

/-- Raw ingredients of the execution-dependent native tables at one semantic retirement. -/
structure Retirement where
  /-- The routed ordinary or syscall CPU row emitted for this retirement. -/
  instruction : MixedCompiledRow
  /-- Original host rows emitted while advancing the persistent queue. -/
  host : SparseQueue.Rows
  /-- Immutable metadata and word requests at the incoming persistent head. -/
  hintDemand : HintQueueReaders.Demand
  /-- Continuing and final HINT_READ word transfers in guest address order. -/
  words : List (Bool × HintReadWordChip.RowInput (ZMod SP1Prime))

/-- Full chronological Memory transfers from this retirement's original instruction,
ECALL and HINT_READ rows, including scheduled refreshes. -/
@[expose] def Retirement.memory (row : Retirement) : List MemoryHistoryAccess :=
  MixedMemoryHistory.cpu row.instruction ++ row.words.map (fun w => MixedMemoryHistory.hint w.2)

/-- Compile the host and instruction rows at the same incoming queue and access frontier. -/
@[expose] def retirement? (image : ProgramImage) (event : ExecutionEvent) :
    StateT (SparseQueue.Cursor × AccessFrontier) Option Retirement := fun (cursor, frontier) => do
  let (host, next) ← SparseQueue.step? image event cursor
  let (instruction, outgoing) ← compileRow? image.program cursor.state next.state frontier event
  let words ← HintReadTransfers.sparseInputs? cursor.state.sail frontier cursor.store event
  return (⟨instruction, host, HintQueueReaders.atCursor cursor.store event, words⟩, next, outgoing)

/-- Compile every physical input group and retain the complete outgoing state and frontier. -/
@[expose] def retirements? (image : ProgramImage) (source : ExecutionSnapshot) (events : List ExecutionEvent) :
    Option (List Retirement × (SparseQueue.Cursor × AccessFrontier)) :=
  (events.mapM (retirement? image)).run (.initial source, AccessFrontier.initial)

/-- The incoming finite state, store and access frontier at the original execution cut. -/
@[expose] def AtCut (image : ProgramImage) (source : ExecutionSnapshot) (events : List ExecutionEvent)
    (i : Nat) (c : SparseQueue.Cursor × AccessFrontier) : Prop :=
  SparseQueue.AtCut image source events i c.1 ∧
    mixedAccessPrefix (policy SP1Prime image) image.program source.realize events i = some (c.1.state.realize,c.2)

/-- All compiled data selects its own original row in the chronological semantic history. -/
structure Retirement.At (image : ProgramImage) (source : ExecutionSnapshot) (events : List ExecutionEvent)
    (rows : List MixedCompiledRow) (i : Nat) (event : ExecutionEvent) (r : Retirement) : Prop where
  instruction : rows[i]? = some r.instruction
  host : SparseQueue.AtRow image source events i event r.host
  hintDemand : HintQueueReaders.at? image source events i = some r.hintDemand
  words : HintReadTransfers.rowsAt? image source events i = some r.words

/-- A release-independent admissible execution suffices for the full chronological pass.
Every original position contributes exactly one input group, including events with no host rows. -/
theorem retirements?_of_admissible {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows) :
    ∃ groups out, retirements? image source events = some (groups,out) ∧ AtCut image source events events.length out ∧
      groups.length = events.length ∧ ∀ i event, events[i]? = some event → ∃ r, groups[i]? = some r ∧
        Retirement.At image source events rows i event r := by
  apply List.mapM_stateT_option_of_invariant events (retirement? image) (AtCut image source events)
    (Retirement.At image source events rows)
  · intro i event c present prior
    obtain ⟨host,next,emitted,atHost,after⟩ := SparseQueue.step?_of_cut run present prior.1
    have replay := after.reached
    rw [executionTrajectory_succ _ _ _ _ present,prior.1.reached,Option.bind_some] at replay
    obtain ⟨inst,outgoing,compiled,atInst,posted⟩ := compileRow?_at run routed present c.2 prior.2 replay
    obtain ⟨words,made,atWords⟩ := HintReadTransfers.sparseInputs?_at run present c.1.state c.2 c.1.store prior.2 prior.1.stored
    have reads : HintQueueReaders.at? image source events i = some (HintQueueReaders.atCursor c.1.store event) := by
      simp only [HintQueueReaders.at?,present,prior.1.stored,bind,Option.bind_some,Option.pure_def]
    refine ⟨⟨inst,host,_,words⟩,⟨next,outgoing⟩,?_,⟨atInst,atHost,reads,atWords⟩,after,posted⟩
    simp only [retirement?, StateT.run, emitted, bind, Option.bind_some, compiled, made]
    rfl
  · exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

end SP1Clean.TraceGen.SparseTape
