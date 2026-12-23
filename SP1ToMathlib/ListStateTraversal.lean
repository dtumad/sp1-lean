module

public import Mathlib.Data.List.Forall2
public import Batteries.Data.List.Lemmas

/-! # Indexed invariants for partial stateful traversals

Lean provides stateful list traversal and the cons equation for `mapM`. This
lemma lifts a local success and invariant-preservation proof to the complete
traversal, preserving the index and input associated with every emitted output.
For a nonempty scan, matching mapped lists are equivalent to a chain of adjacent
steps with two explicit endpoints.
-/

public section
namespace List
universe u

/-- A partial stateful traversal that succeeds at each reachable index produces
one certified output per input and reaches the invariant at the final cut. -/
theorem mapM_stateT_option_of_invariant {α β σ : Type u}
    (xs : List α) (emit : α → StateT σ Option β) (P : Nat → σ → Prop) (Q : Nat → α → β → Prop)
    (step : ∀ i a s, xs[i]? = some a → P i s →
      ∃ b next, (emit a).run s = some (b,next) ∧ Q i a b ∧ P (i+1) next)
    (s : σ) (start : P 0 s) :
    ∃ ys out, (xs.mapM emit).run s = some (ys,out) ∧ P xs.length out ∧ ys.length = xs.length ∧
      ∀ i a, xs[i]? = some a → ∃ b, ys[i]? = some b ∧ Q i a b := by
  have visit (rest : List α) (cut : Nat) (current : σ) (suffix : xs.drop cut = rest)
      (bound : cut ≤ xs.length) (before : P cut current) :
      ∃ ys out, (rest.mapM emit).run current = some (ys,out) ∧ P xs.length out ∧ ys.length = rest.length ∧
        ∀ i a, rest[i]? = some a → ∃ b, ys[i]? = some b ∧ Q (cut+i) a b := by
    induction rest generalizing cut current with
    | nil =>
      have len := congrArg List.length suffix
      simp only [List.length_drop, List.length_nil] at len
      have last : cut = xs.length := by omega
      exact ⟨[],current,rfl,last ▸ before,rfl,by simp⟩
    | cons a rest ih =>
      have hit : xs[cut]? = some a := by
        have head := congrArg (fun es : List α => es[0]?) suffix
        simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] using head
      obtain ⟨b, next, made, checked, after⟩ := step cut a current hit before
      have later : xs.drop (cut+1) = rest := by rw [← List.drop_drop, suffix]; rfl
      obtain ⟨ys,out,built,final,length,each⟩ := ih (cut+1) next later (List.getElem?_eq_some_iff.mp hit).1 after
      refine ⟨b::ys,out,?_,final,by simp [length],?_⟩
      · rw [List.mapM_cons]
        change ((emit a).run current).bind (fun p =>
          ((rest.mapM emit).run p.2).bind fun q => some (p.1 :: q.1,q.2)) = _
        rw [made, Option.bind_some, built, Option.bind_some]
      · intro i a' found
        cases i with
        | zero => cases found; exact ⟨b,rfl,checked⟩
        | succ i =>
          obtain ⟨v,atRow,valid⟩ := each i a' found
          exact ⟨v,atRow,by simpa only [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1] using valid⟩
  simpa only [Nat.zero_add] using visit xs 0 s rfl (Nat.zero_le _) start

/-- A nonempty list of labelled steps connects two states exactly when it has those
endpoints and the outgoing state of each step is the incoming state of its successor.
This formulation follows the list order even when the same step occurs more than once. -/
theorem cons_map_eq_map_append_singleton_iff {α : Type*} {σ : Type*}
    {incoming outgoing : α → σ} {start finish : σ}
    {first last : α} {rest : List α} (ends : (first :: rest).getLast? = some last) :
    start :: (first :: rest).map outgoing = (first :: rest).map incoming ++ [finish] ↔
      start = incoming first ∧
      (first :: rest).IsChain (fun a b => outgoing a = incoming b) ∧
      outgoing last = finish := by
  induction rest generalizing first start with
  | nil =>
    have : first = last := by simpa using ends
    subst last
    simp
  | cons next rest ih =>
    have tail : (next :: rest).getLast? = some last := by simpa using ends
    change start :: (outgoing first :: (next :: rest).map outgoing) =
      incoming first :: ((next :: rest).map incoming ++ [finish]) ↔ _
    rw [cons.injEq, ih tail, isChain_cons_cons, and_assoc]

end List
