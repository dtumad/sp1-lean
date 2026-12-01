module

public import SP1Clean.Semantics.Resources.HintAllocations

/-! # Peak live occupancy in the persistent hint store

Each node denotes a whole suffix of some queue that was live during the execution.
When one hook prepends multiple hints, each intermediate allocation denotes a suffix
of the completed queue. Pops retain those historical queues in the final inventory.
-/

@[expose] public section

namespace SP1Clean.Semantics.HintQueue
open Machine Soundness.Target

/-- The count and unpadded byte lengths of one live queue obey their public limits. -/
def QueueFits (limits : ResourceLimits) (hints : List Bytes) : Prop :=
  hints.length ≤ limits.liveHints ∧ (hints.map List.length).sum ≤ limits.liveHintBytes

/-- Both live occupancy limits hold at every root in the immutable store. -/
def StoreFits (limits : ResourceLimits) (store : Store) : Prop :=
  ∀ head hints, Represents store head hints → QueueFits limits hints

private theorem fits_tail {limits : ResourceLimits} {bytes : Bytes} {hints : List Bytes}
    (fits : QueueFits limits (bytes :: hints)) : QueueFits limits hints := by
  simp only [QueueFits,List.length_cons,List.map_cons,List.sum_cons] at *
  omega

private theorem fits_prepend {limits : ResourceLimits} {store : Store} {head : ℕ} {hints : List Bytes}
    (valid : WellFormed store) (current : Represents store head hints) (added : List Bytes) :
    StoreFits limits (prepend store head added).1 ↔ StoreFits limits store ∧ QueueFits limits (added ++ hints) := by
  constructor
  · intro fits
    exact ⟨fun i xs old => fits i xs (old.extend (prepend_extends store head added)),
      fits _ _ (prepend_represents current added)⟩
  · rintro ⟨old,live⟩
    induction added with
    | nil => exact old
    | cons bytes rest ih =>
      let prior := (prepend store head rest).1
      let root := (prepend store head rest).2
      have priorFits : StoreFits limits prior := ih (fits_tail live)
      have well : WellFormed prior := prepend_wellFormed valid current.bound rest
      intro i xs rep
      by_cases earlier : i ≤ prior.size
      · obtain ⟨ys,original⟩ := well.represents i earlier
        have same := rep.unique (original.extend (extends_push prior ⟨bytes,root⟩))
        exact same ▸ priorFits i ys original
      · have bound : i ≤ prior.size + 1 := by
          simpa only [prepend,Array.size_push,prior] using rep.bound
        have fresh : i = prior.size + 1 := by omega
        have newest := prepend_represents current (bytes :: rest)
        change Represents _ (prior.size + 1) _ at newest
        exact (rep.unique (fresh ▸ newest)) ▸ live

private theorem fits_update {limits : ResourceLimits} {store : Store} {head : ℕ}
    {next : Store × ℕ} {before after : List Bytes} (update : Update)
    (valid : WellFormed store) (current : Represents store head before)
    (built : update.apply? store head = some next) (reached : Represents next.1 next.2 after) :
    StoreFits limits next.1 ↔ StoreFits limits store ∧ QueueFits limits after := by
  cases update with
  | prepend hints =>
    obtain rfl := Option.some.inj built
    rw [reached.unique (prepend_represents current hints)]
    exact fits_prepend valid current hints
  | pop =>
    obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp built
    exact ⟨fun fits => ⟨fits,fits _ _ reached⟩, And.left⟩

private theorem fits_advance {limits : ResourceLimits} {cursor next : Store × ℕ} {event : ExecutionEvent}
    {source target : HostState} (valid : WellFormed cursor.1) (current : Represents cursor.1 cursor.2 source.io.hints)
    (built : advance? source target cursor event = some next) (reached : Represents next.1 next.2 target.io.hints) :
    StoreFits limits next.1 ↔ StoreFits limits cursor.1 ∧ QueueFits limits target.io.hints := by
  cases event with
  | ordinary =>
    obtain rfl := Option.some.inj built
    exact ⟨fun fits => ⟨fits,fits _ _ reached⟩, And.left⟩
  | syscall call =>
    obtain ⟨kind,_,applied⟩ := Option.bind_eq_some_iff.mp built
    exact fits_update (source.hintUpdate kind target) valid current applied reached

private theorem event_live (source : ExecutionState) (policy : HostPolicy) (event : ExecutionEvent) :
    source.eventResources policy event .liveHints = 0 ∧ source.eventResources policy event .liveHintBytes = 0 := by
  cases event with
  | ordinary => exact ⟨rfl,rfl⟩
  | syscall call =>
    dsimp only [ExecutionState.eventResources,HostState.eventResources]
    split <;> exact ⟨rfl,rfl⟩

/-- Bounds on the paired host queue at every reached cut give the exact two live resource
bounds of the execution tape. This also covers an empty local segment. -/
theorem execution_le_of_cuts {limits : ResourceLimits} {policy : HostPolicy} {program : GuestProgram}
    {source target : ExecutionState} {events : List ExecutionEvent} (path : ExecutionPath policy program source events target)
    (atCut : ∀ i ≤ events.length, ∀ current, executionTrajectory policy program source events i = some current →
      QueueFits limits current.host.io.hints) :
    executionResources policy program source events .liveHints ≤ limits.liveHints ∧
      executionResources policy program source events .liveHintBytes ≤ limits.liveHintBytes := by
  induction path with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | @cons source middle target event rest step _ ih =>
    have tail (i) (within : i ≤ rest.length) (current : ExecutionState)
        (here : executionTrajectory policy program middle rest i = some current) : QueueFits limits current.host.io.hints := by
      apply atCut (i+1) (Nat.succ_le_succ within) current
      simpa only [executionTrajectory,List.take_succ_cons,replayEvents?,step.replay,Option.bind_some] using here
    have before := atCut 0 (Nat.zero_le _) source rfl
    have after := tail 0 (Nat.zero_le _) middle rfl
    obtain ⟨count,bytes⟩ := event_live source policy event
    obtain ⟨tailCount,tailBytes⟩ := ih tail
    rw [executionResources_cons step]
    simp only [ResourceUsage.combine,ResourceKind.cumulative,Bool.false_eq_true,↓reduceIte,count,bytes,Nat.max_zero,max_le_iff,
      ExecutionState.resources]
    exact ⟨⟨before.1,after.1,tailCount⟩,before.2,after.2,tailBytes⟩

/-- Checking all roots in the final store accounts for exactly the incoming inventory
and both live peaks of the complete mixed execution, including across pops. -/
theorem storeAfter_fits_iff {limits : ResourceLimits} {policy : HostPolicy} {program : GuestProgram}
    {source target : ExecutionState} {events : List ExecutionEvent} (path : ExecutionPath policy program source events target)
    {cursor next : Store × ℕ} (valid : WellFormed cursor.1) (current : Represents cursor.1 cursor.2 source.host.io.hints)
    (built : storeAfter? policy program source events cursor = some next) :
    StoreFits limits next.1 ↔ StoreFits limits cursor.1 ∧
      executionResources policy program source events .liveHints ≤ limits.liveHints ∧
      executionResources policy program source events .liveHintBytes ≤ limits.liveHintBytes := by
  induction path generalizing cursor with
  | nil =>
    obtain rfl := Option.some.inj built
    simp [executionResources_nil,ResourceUsage.zero]
  | @cons source middle target event rest step _ ih =>
    obtain ⟨afterStep,advanced,_,well,rep,_⟩ := advance_of_step step valid current
    simp only [storeAfter?,step.replay,Option.bind_eq_bind,Option.bind_some,advanced] at built
    rw [ih well rep built,fits_advance valid current advanced rep,executionResources_cons step]
    have incoming (fits : StoreFits limits cursor.1) := fits _ _ current
    obtain ⟨count,bytes⟩ := event_live source policy event
    simp only [ResourceUsage.combine,ResourceKind.cumulative,Bool.false_eq_true,↓reduceIte,count,bytes,Nat.max_zero,max_le_iff,
      ExecutionState.resources,QueueFits] at incoming ⊢
    tauto

/-- The incoming queue has the greatest count and byte sum among every suffix
represented in its canonical store, including the empty root. -/
theorem ofList_fits_iff (limits : ResourceLimits) (hints : List Bytes) :
    StoreFits limits (ofList hints).1 ↔ QueueFits limits hints := by
  have empty : StoreFits limits #[] := by
    intro i xs rep
    have zero : i = 0 := Nat.eq_zero_of_le_zero rep.bound
    subst i
    rw [rep.unique Represents.nil]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  have init := fits_prepend (limits := limits) wellFormed_empty Represents.nil hints
  simp only [ofList,init,List.append_nil,empty,true_and]

/-- Starting at a canonical queue, the final immutable nodes suffice to test the
source count and bytes and every peak attained on the real execution, including an empty segment. -/
theorem canonical_store_fits_iff {limits : ResourceLimits} {policy : HostPolicy} {program : GuestProgram}
    {source target : ExecutionState} {events : List ExecutionEvent} (path : ExecutionPath policy program source events target)
    {next : Store × ℕ} (built : storeAfter? policy program source events (ofList source.host.io.hints) = some next) :
    StoreFits limits next.1 ↔ QueueFits limits source.host.io.hints ∧
      executionResources policy program source events .liveHints ≤ limits.liveHints ∧
      executionResources policy program source events .liveHintBytes ≤ limits.liveHintBytes := by
  rw [storeAfter_fits_iff path (ofList_wellFormed _) (ofList_represents _) built,ofList_fits_iff]

end SP1Clean.Semantics.HintQueue
