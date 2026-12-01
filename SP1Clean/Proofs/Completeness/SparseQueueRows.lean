import SP1Clean.Proofs.Completeness.SparseTape
import SP1Clean.Proofs.Completeness.HintHandlerHistory
import SP1Clean.Proofs.Completeness.WriteWitnessPosition
import SP1Clean.Semantics.Transition.SnapshotView

/-! # Compiling hint handler and WRITE inputs on the sparse execution tape

Each event advances the finite machine, persistent hint store, dispatch clock and queue clock.
Every WRITE packet reads the actual length register and the aligned words of the sparse memory.
The chronological output distinguishes absent handlers from empty replies that open an allocation.
-/

namespace SP1Clean.TraceGen.SparseQueue
open Semantics Machine FormalModel.Shard Soundness.Target WriteEffects WriteAllocation HintQueue

/-- The finite data carried from one mixed event to the next. -/
structure Cursor where
  /-- Complete state before the next retirement. -/
  state : ExecutionSnapshot
  /-- All immutable nodes and current live head, including previously popped nodes. -/
  store : Store × Nat
  /-- The last dispatch and queue operations have separate clocks. -/
  dispatchClock : Nat
  /-- Most recent HINT_LEN, HINT_READ or allocating WRITE. -/
  queueClock : Nat
  /-- Incremental output, public-byte and hook positions. -/
  positions : StreamCounts

/-- The queue starts from the actual incoming live list; WRITE positions start at the same host boundary. -/
def Cursor.initial (source : ExecutionSnapshot) : Cursor :=
  ⟨source, ofList source.host.io.hints, source.clock, 0, StreamCounts.ofStreams (WriteStreams.fromEndpoints source.host source.host)⟩

/-- Active handler and WRITE rows at one original mixed position. -/
structure Rows where
  /-- At most one of the three hint handler tables receives this input. -/
  hint : Option HintHandlers.Row
  /-- Guest observation, dispatcher and optional allocator at the same cut. -/
  write : Option Witness.Prepared

/-- Produce one chronological row group using the genuine native transition and sparse guest observations. -/
def step? (image : ProgramImage) (event : ExecutionEvent) (c : Cursor) : Option (Rows × Cursor) := do
  let host := policy SP1Prime image
  let next ← c.state.nativeStep? host image.program event
  let store ← HintQueue.advance? c.state.host next.host c.store event
  let packet ← WriteObservations.packetWith? (WriteObservations.readFrom? c.state.sail.locationValues) event
  let hint := match event with
    | .ordinary => none
    | .syscall call => HintHandlers.fromCall? host c.state.host c.state.sail.readContext c.store c.queueClock call
  let write := Witness.prepare c.positions c.dispatchClock c.queueClock c.state.clock c.state.host c.store event packet
  return (⟨hint, write⟩, ⟨next, store, advanceWriteClock c.dispatchClock event,
    advanceQueueClock c.queueClock event, c.positions.advance event packet⟩)

/-- Collect all rows in one forward traversal with the outgoing cursor returned at the same time. -/
def collect? (image : ProgramImage) (c : Cursor) (events : List ExecutionEvent) : Option (List Rows × Cursor) :=
  (events.mapM (m := StateT Cursor Option) (step? image)).run c

private theorem collect?_cons (image : ProgramImage) (c : Cursor) (event : ExecutionEvent) (rest : List ExecutionEvent) :
    collect? image c (event :: rest) = (do
      let (row, next) ← step? image event c
      let (rs, out) ← collect? image next rest
      pure (row :: rs, out)) := by
  simp only [collect?, List.mapM_cons]
  rfl

/-- The sparse cursor realizes the exact semantic prefix and both physical clocks at the given cut. -/
structure AtCut (image : ProgramImage) (source : ExecutionSnapshot) (events : List ExecutionEvent) (cut : Nat) (c : Cursor) : Prop where
  /-- Entire Sail, host and clock state after this prefix. -/
  reached : executionTrajectory (policy SP1Prime image) image.program source.realize events cut = some c.state.realize
  /-- Persistent store history, even for nodes outside the live queue. -/
  stored : storeAfter? (policy SP1Prime image) image.program source.realize (events.take cut)
    (ofList source.host.io.hints) = some c.store
  /-- Exact predecessor clock of the WRITE dispatcher. -/
  dispatch : c.dispatchClock = (events.take cut).foldl advanceWriteClock source.clock
  /-- Exact predecessor clock on the mutable queue channel. -/
  queue : c.queueClock = (events.take cut).foldl advanceQueueClock 0
  /-- Incremental counts equal the authenticated endpoints of all four streams. -/
  streams : c.positions = StreamCounts.ofStreams (WriteStreams.fromEndpoints source.host c.state.host)

/-- Agreement of actual emitted data with the positional semantics used to construct the physical tables. -/
structure AtRow (image : ProgramImage) (source : ExecutionSnapshot) (events : List ExecutionEvent)
    (cut : Nat) (event : ExecutionEvent) (row : Rows) : Prop where
  /-- The exact physical HINT_LEN or HINT_READ input. -/
  hint : row.hint = HintHandlers.at? image source events cut
  /-- The dispatch and every immutable or mutable allocation row are preserved for their actual reader counts. -/
  write : ∀ readers, row.write.map (·.entry readers) = Witness.position image source events readers event cut

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}

private theorem packet_at (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {cut event c} (present : events[cut]? = some event) (before : AtCut image source events cut c) :
    ∃ obs, WriteObservations.packetAt? c.state.realize.sail event = some obs := by
  cases event with
  | ordinary => exact ⟨none, rfl⟩
  | syscall call =>
    by_cases write : call.rawCode = SyscallKind.write.code
    · obtain ⟨packets, compiled⟩ := WriteObservations.admissible_packets run
      obtain ⟨current, packet, reached, read, _⟩ := WriteObservations.packets_at compiled present write
      cases Option.some.inj (reached.symm.trans before.reached)
      exact ⟨some packet, by simp [WriteObservations.packetAt?, WriteObservations.packetWith?, write, read]⟩
    · exact ⟨none, by simp [WriteObservations.packetAt?, WriteObservations.packetWith?, write]⟩

/-- At any actual mixed cut the sparse compiler emits the original rows and advances to the exact next cursor. -/
theorem step?_of_cut (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {cut event c} (present : events[cut]? = some event) (before : AtCut image source events cut c) :
    ∃ row next, step? image event c = some (row, next) ∧ AtRow image source events cut event row ∧
      AtCut image source events (cut + 1) next := by
  obtain ⟨inside, label⟩ := List.getElem?_eq_some_iff.mp present
  obtain ⟨current, earlier, tail⟩ := run.1.2.split cut
  cases Option.some.inj (earlier.replay.symm.trans before.reached)
  rw [List.drop_eq_getElem_cons inside, label] at tail
  cases tail with
  | cons step _ =>
    have encoded := run.2.1 cut _ event present before.reached
    obtain ⟨next, ran, same⟩ : ∃ next, c.state.nativeStep? (policy SP1Prime image) image.program event = some next ∧
        next.realize = _ := by
      have valid := run.1.1
      rw [image.program_eq valid.1.1] at earlier step encoded ⊢
      have frame := earlier.frame valid.1.1 (fun _ h => h) valid.configured valid.romLoaded
      exact SparseTape.nativeStep?_complete valid.1.2.1 rfl frame.1 frame.2.1 step encoded
    cases same
    obtain ⟨_, after, _, _, stored, _⟩ := admissibleExecution_hintInventory run (cut+1)
    have takeEq := (List.take_succ_eq_append_getElem inside).trans (congrArg (fun e => events.take cut ++ [e]) label)
    have advanced : advance? c.state.host next.host c.store event = some after := by
      have joined := stored
      rw [takeEq, storeAfter_append earlier, before.stored, Option.bind_some] at joined
      simp only [storeAfter?, step.replay, Option.bind_eq_bind, Option.bind_some] at joined
      change (advance? c.state.host next.host c.store event).bind some = some after at joined
      cases got : advance? c.state.host next.host c.store event <;> simpa only [got, Option.bind_none, Option.bind_some] using joined
    obtain ⟨packet, observed⟩ := packet_at run present before
    have observed' : WriteObservations.packetWith? (WriteObservations.readFrom? c.state.sail.locationValues) event = some packet := by
      rw [SailSnapshot.locationValues_eq]
      exact observed
    have counts := StreamCounts.advance_correct step observed (execution_streams earlier)
    let header := match event with
      | .ordinary => none
      | .syscall call => HintHandlers.fromCall? (policy SP1Prime image) c.state.host c.state.sail.readContext c.store c.queueClock call
    let w := Witness.prepare c.positions c.dispatchClock c.queueClock c.state.clock c.state.host c.store event packet
    let out : Cursor := ⟨next, after, advanceWriteClock c.dispatchClock event, advanceQueueClock c.queueClock event,
      c.positions.advance event packet⟩
    refine ⟨⟨header,w⟩,out,by simp [step?, ran, advanced, observed', header, w, out], ⟨?_,?_⟩, ⟨?_,stored,?_,?_,?_⟩⟩
    · cases event <;> simp only [header, HintHandlers.at?, present, before.reached, before.stored, before.queue,
        Option.bind_eq_bind, Option.bind_some, SailSnapshot.readContext_eq]; rfl
    · intro readers
      simp only [Witness.position, Witness.at?, before.reached, before.stored, observed, Option.bind_eq_bind,
        Option.bind_some, Witness.emit, Witness.emitCounts, w, before.streams, before.dispatch, before.queue]
      rfl
    · rw [executionTrajectory_succ _ _ _ _ present, before.reached, Option.bind_some]
      exact step.replay
    · simp [out, takeEq, before.dispatch]
    · simp [out, takeEq, before.queue]
    · change c.positions.advance event packet = _
      rw [before.streams]
      exact counts.2

private theorem collect_from (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    (rest : List ExecutionEvent) (cut : Nat) (c : Cursor) (suffix : events.drop cut = rest)
    (bound : cut ≤ events.length) (before : AtCut image source events cut c) :
    ∃ rows out, collect? image c rest = some (rows, out) ∧
      AtCut image source events events.length out ∧ rows.length = rest.length ∧
      ∀ i event, rest[i]? = some event → ∃ row, rows[i]? = some row ∧ AtRow image source events (cut + i) event row := by
  induction rest generalizing cut c with
  | nil =>
    have stop : cut = events.length := by
      have len := congrArg List.length suffix
      simp only [List.length_drop, List.length_nil] at len
      omega
    exact ⟨[],c,rfl,stop ▸ before,rfl,by simp⟩
  | cons event rest ih =>
    have present : events[cut]? = some event := by
      have h := congrArg (fun es : List ExecutionEvent => es[0]?) suffix
      simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using h
    obtain ⟨row, next, first, checked, after⟩ := step?_of_cut run present before
    have later : events.drop (cut+1) = rest := by
      rw [← List.drop_drop, suffix]
      rfl
    obtain ⟨rows, out, built, final, length, each⟩ :=
      ih (cut+1) next later (List.getElem?_eq_some_iff.mp present).1 after
    refine ⟨row :: rows,out,by simp [collect?_cons,first,built],final,by simp [length],?_⟩
    intro i e found
    cases i with
    | zero => cases found; exact ⟨row,rfl,checked⟩
    | succ i =>
      obtain ⟨r,atRow,hit⟩ := each i e found
      exact ⟨r,atRow,by simpa only [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1] using hit⟩

/-- Every admissible mixed tape constructs all three guarded hint handler families, every WRITE
dispatch and all allocator inputs. Each original tape cut is authenticated together with the
outgoing persistent history, queue clock, stream positions and complete machine state. -/
theorem collect?_of_admissible (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) :
    ∃ rows out, collect? image (Cursor.initial source) events = some (rows, out) ∧
      AtCut image source events events.length out ∧ out.state.realize = target.realize ∧ rows.length = events.length ∧
      ∀ i event, events[i]? = some event → ∃ row, rows[i]? = some row ∧ AtRow image source events i event row := by
  have start : AtCut image source events 0 (Cursor.initial source) := ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨rows,out,built,last,len,atRows⟩ := collect_from run events 0 _ rfl (Nat.zero_le _) start
  have endState := last.reached
  rw [executionTrajectory, List.take_length] at endState
  exact ⟨rows,out,built,last,Option.some.inj (endState.symm.trans run.1.2.replay),len,by simpa using atRows⟩

end SP1Clean.TraceGen.SparseQueue
