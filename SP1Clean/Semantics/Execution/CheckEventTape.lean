module

public import SP1Clean.Semantics.Execution.ExecutionPath
import Mathlib.Data.List.Nodup

/-! # Identifying a mixed event tape from authenticated calls and clocks

The ordinary label carries no data. Every syscall label includes its incoming clock and all
register observations. Given the complete inventory of calls and the two boundary clocks, a
linear scan after sorting the calls recognizes exactly the path's labels. The scan also works
on empty and stopped segments and never allocates rows proportional to a claimed clock gap.
-/

@[expose] public section

namespace SP1Clean.Machine

/-- Retain the full register observations of each syscall in a mixed tape. -/
def ExecutionEvent.syscall? : ExecutionEvent → Option CoreSyscallEvent
  | .ordinary => none
  | .syscall call => some call

end SP1Clean.Machine

namespace SP1Clean.Semantics

open Machine Soundness.Target

namespace EventTape

/-- Scan a tape against calls that the physical reader has placed in clock order. -/
def checkOrdered (finish : ℕ) : ℕ → List ExecutionEvent → List CoreSyscallEvent → Bool
  | clock, [], calls => clock == finish && calls.isEmpty
  | clock, .ordinary :: rest, calls =>
      clock < finish && calls.head?.all (clock < ·.clock) &&
        checkOrdered finish (clock + ordinarySchedule.duration) rest calls
  | clock, .syscall event :: rest, call :: calls =>
      clock < finish && event == call && clock == call.clock &&
        checkOrdered finish (clock + syscallSchedule.duration) rest calls
  | _, .syscall _ :: _, [] => false

/-- Match a supplied tape with all HALT and ECALL occurrences, in any physical order. -/
def check (start finish : ℕ) (calls : List CoreSyscallEvent) (events : List ExecutionEvent) : Bool :=
  checkOrdered finish start events (calls.mergeSort (fun a b => a.clock ≤ b.clock))

private theorem calls_of_ordered {finish clock : Nat} {calls : List CoreSyscallEvent} {events : List ExecutionEvent}
    (ok : checkOrdered finish clock events calls = true) : calls = events.filterMap ExecutionEvent.syscall? := by
  induction events generalizing clock calls with
  | nil =>
    cases calls <;> simp_all [checkOrdered]
  | cons e es ih =>
    cases e with
    | ordinary =>
      simp only [checkOrdered,Bool.and_eq_true] at ok
      exact ih ok.2
    | syscall c =>
      cases calls with
      | nil => contradiction
      | cons d ds =>
        simp only [checkOrdered,Bool.and_eq_true,beq_iff_eq] at ok
        obtain ⟨⟨⟨_,rfl⟩,_⟩,tail⟩ := ok
        simp only [List.filterMap_cons,ExecutionEvent.syscall?]
        exact congrArg (List.cons _) (ih tail)

/-- Every successful label check accounts for each physical call, including repeated codes. -/
theorem calls_perm {start finish : Nat} {calls : List CoreSyscallEvent} {events : List ExecutionEvent}
    (ok : check start finish calls events = true) : calls.Perm (events.filterMap ExecutionEvent.syscall?) :=
  (List.mergeSort_perm calls _).symm.trans (List.Perm.of_eq (calls_of_ordered ok))

variable {policy : HostPolicy} {program : GuestProgram} {source target : ExecutionState}
  {events : List ExecutionEvent}

private theorem clocks (path : ExecutionPath policy program source events target) :
    let calls := events.filterMap ExecutionEvent.syscall?
    (∀ c ∈ calls, source.clock ≤ c.clock) ∧ calls.Pairwise (fun a b => a.clock < b.clock) := by
  induction path with
  | nil => simp
  | @cons source middle target event events step _ ih =>
    obtain ⟨lower, ordered⟩ := ih
    have advance := step.clock_lt
    cases event with
    | ordinary =>
      exact ⟨fun c mem => advance.le.trans (lower c mem), ordered⟩
    | syscall c =>
      have start : c.clock = source.clock := step.startsAt
      dsimp only [List.filterMap_cons, ExecutionEvent.syscall?]
      rw [List.pairwise_cons]
      exact ⟨fun _ mem => (List.mem_cons.mp mem).elim
        (fun h => h ▸ start.ge) (fun h => advance.le.trans (lower _ h)),
        fun _ mem => start ▸ advance.trans_le (lower _ mem), ordered⟩

private theorem sortedCalls (path : ExecutionPath policy program source events target)
    {calls : List CoreSyscallEvent} (inventory : calls.Perm (events.filterMap ExecutionEvent.syscall?)) :
    calls.mergeSort (fun a b => a.clock ≤ b.clock) = events.filterMap ExecutionEvent.syscall? := by
  let cmp (a b : CoreSyscallEvent) := decide (a.clock ≤ b.clock)
  have ordered := (clocks path).2
  have unique : ((events.filterMap ExecutionEvent.syscall?).map CoreSyscallEvent.clock).Nodup :=
    (List.pairwise_map.mpr ordered).imp Nat.ne_of_lt
  have perm := (List.mergeSort_perm calls cmp).trans inventory
  apply perm.eq_of_pairwise (le := fun a b => a.clock ≤ b.clock)
  · intro a b left right ab ba
    exact List.inj_on_of_nodup_map unique (perm.mem_iff.mp left) right (Nat.le_antisymm ab ba)
  · have sorted := List.pairwise_mergeSort (le := cmp)
      (fun a b c ab bc => by simpa [cmp] using Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
      (fun a b => by simp [cmp, Nat.le_total]) calls
    exact sorted.imp of_decide_eq_true
  · exact ordered.imp Nat.le_of_lt

private theorem checkOrdered_iff (path : ExecutionPath policy program source events target)
    (candidate : List ExecutionEvent) :
    checkOrdered target.clock source.clock candidate (events.filterMap ExecutionEvent.syscall?) = true ↔
      candidate = events := by
  induction path generalizing candidate with
  | nil =>
    cases candidate with
    | nil => simp [checkOrdered]
    | cons event rest => cases event <;> simp [checkOrdered]
  | @cons source middle target event events step tail ih =>
    have progress := step.clock_lt
    have finished := tail.clock
    have before : source.clock < target.clock := by omega
    have next := step.clock
    cases event with
    | ordinary =>
      change middle.clock = source.clock + ordinarySchedule.duration at next
      let calls := events.filterMap ExecutionEvent.syscall?
      have later (call : CoreSyscallEvent) (mem : call ∈ calls) : source.clock < call.clock :=
        progress.trans_le ((clocks tail).1 call mem)
      have head : calls.head?.all (source.clock < ·.clock) = true := by
        cases eq : calls with
        | nil => rfl
        | cons c cs => exact decide_eq_true (later c (by simp [eq]))
      change checkOrdered target.clock source.clock candidate calls = true ↔ _
      cases candidate with
      | nil => simp [checkOrdered, Nat.ne_of_lt before]
      | cons label rest =>
        cases label with
        | ordinary => simpa only [checkOrdered, decide_eq_true before, head, Bool.true_and,
            ← next, List.cons.injEq, true_and, calls] using ih rest
        | syscall c =>
          cases eq : calls with
          | nil => simp [checkOrdered]
          | cons d ds =>
            have unequal := Nat.ne_of_lt (later d (by simp [eq]))
            simp [checkOrdered, unequal]
    | syscall c =>
      have start : c.clock = source.clock := step.startsAt
      change middle.clock = source.clock + syscallSchedule.duration at next
      cases candidate with
      | nil => simp [checkOrdered, ExecutionEvent.syscall?]
      | cons label rest =>
        cases label with
        | ordinary => simp [checkOrdered, ExecutionEvent.syscall?, start]
        | syscall d => simp [checkOrdered, ExecutionEvent.syscall?, before, start, ← next, ih]

/-- With the complete unordered call inventory of a genuine execution, the check recognizes
its exact tape, including every ordinary step and every field of each host observation. -/
theorem check_iff (path : ExecutionPath policy program source events target)
    {calls : List CoreSyscallEvent} (inventory : calls.Perm (events.filterMap ExecutionEvent.syscall?))
    (candidate : List ExecutionEvent) :
    check source.clock target.clock calls candidate = true ↔ candidate = events := by
  rw [check, sortedCalls path inventory]
  exact checkOrdered_iff path candidate

end EventTape
end SP1Clean.Semantics
