module

public import ToClean.PolyFun.Trace
public import SP1Clean.Semantics.Execution.Execution

/-! # Finite native execution segments and their composition

The primary semantic object is a local path between arbitrary complete states. Boot and HALT
are endpoint conditions, not separate instruction semantics. Paths compose through the exact
shared machine/host boundary and can be cut at any semantic step. No per-shard capacity is
imposed here: joining two legal shards need not produce a run that fits in one shard.

The path is the PolyFun trace itself. Its elimination rules expose a valid instruction
or syscall at the head of a nonempty trace. There is no direction for padding.
-/

@[expose] public section

namespace SP1Clean.Semantics

open SP1Clean.Machine SP1Clean.Soundness.Target LeanRV64D PFunctor

/-- Dependent directions are precisely valid next steps of the concrete stateful core. -/
structure ExecutionDirection (policy : HostPolicy) (program : GuestProgram)
    (source : ExecutionState) where
  /-- The retired instruction or host call. -/
  event : ExecutionEvent
  /-- The complete successor state, including the host and clock. -/
  target : ExecutionState
  /-- Evidence that the event takes the source to this successor. -/
  valid : ExecutionStep policy program source event target

/-- Available directions are indexed by their complete source state. -/
def executionInterface (policy : HostPolicy) (program : GuestProgram) : PFunctor where
  A := ExecutionState
  B := ExecutionDirection policy program

/-- Each step exposes the state and follows the successor in its direction. -/
def executionSystem (policy : HostPolicy) (program : GuestProgram) :
    DynSystem ExecutionState (executionInterface policy program) :=
  DynSystem.mk' id fun _ direction => direction.target

/-- Label each step with its retirement event. -/
def executionEventMap (policy : HostPolicy) (program : GuestProgram) :
    (executionSystem policy program).EventMap ExecutionEvent :=
  fun _ direction => direction.event

/-- The same complete-state machine is used for local segments and boot executions. -/
def executionMachine (policy : HostPolicy) (program : GuestProgram) :
    DynSystem.Labeled (executionInterface policy program) where
  State := ExecutionState
  toDynSystem := executionSystem policy program
  Event := ExecutionEvent
  event := executionEventMap policy program

/-- The labeled trace of the native machine, indexed by its exact event tape. -/
def ExecutionPath (policy : HostPolicy) (program : GuestProgram)
    (source : ExecutionState) (events : List ExecutionEvent) (target : ExecutionState) : Prop :=
  (executionMachine policy program).Trace source events target

namespace ExecutionPath

variable {policy : HostPolicy} {program : GuestProgram}
  {source middle target : ExecutionState} {first second : List ExecutionEvent}

theorem nil (s : ExecutionState) : ExecutionPath policy program s [] s :=
  DynSystem.Labeled.Trace.nil _

theorem cons {event : ExecutionEvent} (step : ExecutionStep policy program source event middle)
    (tail : ExecutionPath policy program middle first target) :
    ExecutionPath policy program source (event :: first) target :=
  (DynSystem.Labeled.Trace.cons_iff (m := executionMachine policy program)).mpr
    ⟨⟨event, middle, step⟩, rfl, tail⟩

/-- Induct on the underlying orbit, exposing the transition carried by each direction. -/
@[elab_as_elim, induction_eliminator]
theorem inductionOn
    {motive : ∀ s es t, ExecutionPath policy program s es t → Prop}
    {source : ExecutionState} {first : List ExecutionEvent} {target : ExecutionState}
    (path : ExecutionPath policy program source first target)
    (nil : ∀ s, motive s [] s (.nil _))
    (cons : ∀ {s m t e es} (step : ExecutionStep policy program s e m)
      (tail : ExecutionPath policy program m es t), motive m es t tail →
        motive s (e :: es) t (.cons step tail)) :
    motive source first target path := by
  obtain ⟨n, orbit, rfl, rfl⟩ := path
  induction orbit with
  | nil => exact nil _
  | step d tail ih => exact cons d.valid ⟨_, tail, rfl, rfl⟩ ih

/-- A single case split recovers the actual successor and the remaining trace. -/
@[elab_as_elim, cases_eliminator]
theorem casesOn
    {motive : ∀ s es t, ExecutionPath policy program s es t → Prop}
    {source : ExecutionState} {first : List ExecutionEvent} {target : ExecutionState}
    (path : ExecutionPath policy program source first target)
    (nil : ∀ s, motive s [] s (.nil _))
    (cons : ∀ {s m t e es} (step : ExecutionStep policy program s e m)
      (tail : ExecutionPath policy program m es t), motive s (e :: es) t (.cons step tail)) :
    motive source first target path :=
  path.inductionOn nil fun step tail _ => cons step tail

@[simp] theorem nil_iff : ExecutionPath policy program source [] target ↔ target = source :=
  DynSystem.Labeled.Trace.nil_iff.trans eq_comm

/-- A shared boundary is the whole state, not just the PC/clock pair. -/
theorem append (left : ExecutionPath policy program source first middle)
    (right : ExecutionPath policy program middle second target) :
    ExecutionPath policy program source (first ++ second) target :=
  DynSystem.Labeled.Trace.append left right

/-- Splitting a path supplies the same full state to both pieces. -/
theorem append_iff : ExecutionPath policy program source (first ++ second) target ↔
    ∃ middle, ExecutionPath policy program source first middle ∧
      ExecutionPath policy program middle second target :=
  DynSystem.Labeled.Trace.append_iff

/-- Every semantic cut is valid; a syscall and its effects occupy one indivisible step. -/
theorem split (path : ExecutionPath policy program source first target) (cut : ℕ) :
    ∃ middle, ExecutionPath policy program source (first.take cut) middle ∧
      ExecutionPath policy program middle (first.drop cut) target :=
  DynSystem.Labeled.Trace.split path cut

/-- The final interaction clock sums event costs, not table heights. -/
theorem clock (path : ExecutionPath policy program source first target) :
    target.clock = source.clock + (first.map ExecutionEvent.duration).sum := by
  induction path with
  | nil => simp
  | cons step _ ih =>
      rw [ih, step.clock]
      simp [Nat.add_assoc]

/-- No nonempty path starts at a halted state. Empty paths preserve every field. -/
theorem of_halted (path : ExecutionPath policy program source first target)
    (halted : source.host.exitCode ≠ none) : first = [] ∧ target = source := by
  cases path with
  | nil => exact ⟨rfl, rfl⟩
  | cons step _ => exact (halted step.running).elim

theorem running (path : ExecutionPath policy program source first target)
    (nonempty : first ≠ []) : source.host.exitCode = none := by
  cases path with
  | nil => exact (nonempty rfl).elim
  | cons step _ => exact step.running

/-- Equal numbers of steps from the same whole state give the same events and endpoint. -/
theorem deterministic {other : ExecutionState}
    (left : ExecutionPath policy program source first target)
    (right : ExecutionPath policy program source second other)
    (lengths : first.length = second.length) : first = second ∧ target = other := by
  induction left generalizing second other with
  | nil =>
      have empty : second = [] := by simpa using lengths.symm
      subst second
      exact ⟨rfl, (nil_iff.mp right).symm⟩
  | cons step _ ih =>
      cases right with
      | nil => simp at lengths
      | cons otherStep tail =>
          obtain ⟨rfl, rfl⟩ := step.deterministic otherStep
          obtain ⟨rfl, rfl⟩ := ih tail (by simpa using lengths)
          exact ⟨rfl, rfl⟩

/-- A nonempty path has a last real transition and a prefix ending at its exact source. -/
theorem last (path : ExecutionPath policy program source first target) (nonempty : first ≠ []) :
    ∃ events before event, first = events ++ [event] ∧
      ExecutionPath policy program source events before ∧
      ExecutionStep policy program before event target := by
  induction path with
  | nil => exact (nonempty rfl).elim
  | @cons source middle target event events step tail ih =>
      cases events with
      | nil =>
          obtain rfl := nil_iff.mp tail
          exact ⟨[], source, event, rfl, .nil source, step⟩
      | cons head rest =>
          obtain ⟨beforeEvents, before, lastEvent, same, leading, lastStep⟩ :=
            ih (List.cons_ne_nil _ _)
          exact ⟨event :: beforeEvents, before, lastEvent,
            congrArg (event :: ·) same, .cons step leading, lastStep⟩

/-- A running-to-halted path ends with an actual HALT; even exit zero cannot be forged by padding. -/
theorem ends_in_halt (path : ExecutionPath policy program source first target)
    (running : source.host.exitCode = none) {code : BitVec 32}
    (halted : target.host.exitCode = some code) :
    ∃ events before call, first = events ++ [.syscall call] ∧
      ExecutionPath policy program source events before ∧
      ExecutionStep policy program before (.syscall call) target ∧
      call.rawCode = 0 ∧ call.arg1.setWidth 32 = code := by
  have nonempty : first ≠ [] := by
    rintro rfl
    obtain rfl := nil_iff.mp path
    rw [running] at halted
    contradiction
  obtain ⟨events, before, event, same, leading, step⟩ := path.last nonempty
  obtain ⟨call, rfl, zero, exit⟩ := (step.halted_iff code).mp halted
  exact ⟨events, before, call, same, leading, step, zero, exit⟩

/-- Reassociation joins the same event tape and needs no intermediate boot condition. -/
theorem append_assoc {third : List ExecutionEvent} {next : ExecutionState}
    (left : ExecutionPath policy program source first middle)
    (center : ExecutionPath policy program middle second next)
    (right : ExecutionPath policy program next third target) :
    ExecutionPath policy program source (first ++ (second ++ third)) target :=
  left.append (center.append right)

/-- Forget the events while retaining their exact number. -/
theorem reachableIn (path : ExecutionPath policy program source first target) :
    (executionSystem policy program).ReachableIn first.length source target :=
  DynSystem.Labeled.Trace.reachableIn path

end ExecutionPath

namespace executionSystem

variable {policy : HostPolicy} {program : GuestProgram} {source target : ExecutionState} {n : ℕ}

/-- Read the labels of any counted segment directly from its orbit. -/
theorem exists_path (segment : (executionSystem policy program).ReachableIn n source target) :
    ∃ events, events.length = n ∧ ExecutionPath policy program source events target := by
  obtain ⟨orbit, rfl⟩ := segment
  exact ⟨_, orbit.length_events (executionEventMap policy program), n, orbit, rfl, rfl⟩

theorem of_halted (segment : (executionSystem policy program).ReachableIn n source target)
    (halted : source.host.exitCode ≠ none) : n = 0 ∧ target = source := by
  obtain ⟨events, length, path⟩ := exists_path segment
  obtain ⟨rfl, rfl⟩ := path.of_halted halted
  exact ⟨length.symm, rfl⟩

theorem deterministic {other : ExecutionState}
    (left : (executionSystem policy program).ReachableIn n source target)
    (right : (executionSystem policy program).ReachableIn n source other) : target = other := by
  obtain ⟨first, firstLength, left⟩ := exists_path left
  obtain ⟨second, secondLength, right⟩ := exists_path right
  exact (left.deterministic right (firstLength.trans secondLength.symm)).2

end executionSystem

end SP1Clean.Semantics
