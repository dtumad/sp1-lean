module

public import ToClean.Air.TypedInteractions
public import SP1ToMathlib.RankedGrounding
import SP1ToMathlib.ListFilterMap

/-! # Active edges in a typed channel

Clean counts individual channel messages. To read a transition as one edge,
a gated row pulls a source message and pushes a target. Binary counts make
the two projections exact, including order and repeated occurrences. A physical
row can contribute any number of transitions. Concatenating rows needs no
uniqueness assumption on the messages or the gate.
-/

public section

namespace Clean.Air.Flat

open Circuit

variable {F : Type} [FiniteField F] {Message : TypeMap} [ProvableType Message]
variable {channel : Channel F Message}

/-- Exact active edges for a ledger of typed pulls and pushes. -/
structure PairProjection (ledger : List (TypedInteraction channel))
    (edges : List (Message F × Message F)) : Prop where
  /-- Each physical occurrence has count zero or one. -/
  binary : ∀ interaction ∈ ledger, IsBool interaction.mult
  /-- The active pushes give the targets in order. -/
  produced : producedMessages ledger = edges.map Prod.snd
  /-- The active pulls give the sources in order. -/
  consumed : consumedMessages ledger = edges.map Prod.fst

namespace PairProjection

variable {left right : List (TypedInteraction channel)}
variable {xs ys : List (Message F × Message F)}

/-- Project both parts of the physical ledger in their original order. -/
theorem append (first : PairProjection left xs) (second : PairProjection right ys) :
    PairProjection (left ++ right) (xs ++ ys) where
  binary interaction member := (List.mem_append.mp member).elim
    (first.binary interaction) (second.binary interaction)
  produced := by rw [producedMessages_append, first.produced, second.produced, List.map_append]
  consumed := by rw [consumedMessages_append, first.consumed, second.consumed, List.map_append]

/-- The gate selects one complete edge or neither of its endpoints. -/
theorem gated [DecidableEq F] (ch : Channel F Message) (gate : F)
    (binary : gate = 0 ∨ gate = 1) (source target : Message F) :
    PairProjection [TypedInteraction.pulledIfValue ch gate source,
      TypedInteraction.pushedIfValue ch gate target] (if gate = 1 then [(source, target)] else []) where
  binary interaction member := by
    rcases List.mem_cons.mp member with rfl | member
    · exact binary
    · obtain rfl := List.mem_singleton.mp member
      exact binary
  produced := by
    rw [producedMessages_pull, producedMessages_push, producedMessages_nil, List.append_nil]
    by_cases active : gate = 1 <;> simp [active]
  consumed := by
    rw [consumedMessages_pull, consumedMessages_push, consumedMessages_nil, List.append_nil]
    by_cases active : gate = 1 <;> simp [active]

/-- A unit pull and push form one active edge. -/
theorem one (ch : Channel F Message) (source target : Message F) :
    PairProjection [TypedInteraction.pulledIfValue ch 1 source,
      TypedInteraction.pushedIfValue ch 1 target] [(source, target)] := by
  simpa using gated ch 1 (Or.inr rfl) source target

/-- Flatten a family of ledgers, preserving the projection of every occurrence. -/
theorem flatMap {α : Type*} (rows : List α) (emit : α → List (TypedInteraction channel))
    (edges : α → List (Message F × Message F))
    (each : ∀ row ∈ rows, PairProjection (emit row) (edges row)) :
    PairProjection (rows.flatMap emit) (rows.flatMap edges) where
  binary interaction member := by
    obtain ⟨row, mem, found⟩ := List.mem_flatMap.mp member
    exact (each row mem).binary interaction found
  produced := by
    rw [producedMessages_flatMap, List.map_flatMap]
    exact List.flatMap_congr fun row mem => (each row mem).produced
  consumed := by
    rw [consumedMessages_flatMap, List.map_flatMap]
    exact List.flatMap_congr fun row mem => (each row mem).consumed

/-- Filter rows once, even when an active row emits several edges. -/
theorem rows [DecidableEq F] {α : Type*} (inputs : List α) (gate : α → F)
    (emit : α → List (TypedInteraction channel))
    (edges : α → List (Message F × Message F))
    (each : ∀ row ∈ inputs,
      PairProjection (emit row) (if gate row = 1 then edges row else [])) :
    PairProjection (inputs.flatMap emit)
      ((inputs.filter fun row => gate row = 1).flatMap edges) := by
  rw [List.flatMap_filter]
  simp only [decide_eq_true_eq]
  exact flatMap _ _ _ each

/-- The targets and sources agree up to permutation exactly when the channel balances. -/
theorem balanced_iff (projection : PairProjection left xs) :
    BalancedInteractions (left.map TypedInteraction.raw) ↔
      (xs.map Prod.snd).Perm (xs.map Prod.fst) := by
  rw [← projection.produced, ← projection.consumed]
  exact TypedInteraction.balanced_iff left projection.binary

/-- The public boundary pulls the final message and pushes the initial message.
Cancelling that edge gives the endpoint condition for the execution edges. -/
theorem endpointBalanced {initial final : Message F}
    (projection : PairProjection left ((final, initial) :: xs))
    (balanced : BalancedInteractions (left.map TypedInteraction.raw)) :
    Multiset.RankedGrounding.EndpointBalanced (↑xs) id initial final := by
  apply (Multiset.RankedGrounding.endpointBalanced_coe_iff _ _ _ _).mpr
  exact projection.balanced_iff.mp balanced

end PairProjection
end Clean.Air.Flat
