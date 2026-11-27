module

public import SP1Clean.Semantics.Resources.HintQueuePeaks
import Mathlib.Data.List.Induction

/-! # Computing live queue occupancy at every immutable node

Allocation order is topological. A single forward pass reads the totals at each
node's tail and appends its own count and byte sum. The empty pointer has both
totals zero. An invalid forward or dangling reference fails the pass.
-/

@[expose] public section

namespace SP1Clean.Semantics.HintQueue

/-- Count of live hints and sum of their unpadded lengths at one persistent root. -/
structure Occupancy where
  /-- Number of hints reachable from this root. -/
  count : ℕ
  /-- Sum of the lengths of the reachable hint buffers. -/
  bytes : ℕ
deriving DecidableEq, Repr

/-- The totals denoted by a complete queue. -/
def Occupancy.ofHints (hints : List Bytes) : Occupancy :=
  ⟨hints.length,(hints.map List.length).sum⟩

/-- Append one entry using its previously allocated tail. -/
def Occupancy.appendNode (values : Array Occupancy) (node : Node) : Option (Array Occupancy) := do
  let tail ← values[node.tail]?
  return values.push ⟨tail.count + 1,node.bytes.length + tail.bytes⟩

/-- Indexed by the original pointers, including zero. Each node needs only its length and tail. -/
def occupancies (store : Store) : Option (Array Occupancy) :=
  store.foldlM Occupancy.appendNode #[⟨0,0⟩]

private def Inventory (store : Store) (values : Array Occupancy) : Prop :=
  values.size = store.size + 1 ∧ ∀ i hints, Represents store i hints → values[i]? = some (Occupancy.ofHints hints)

private theorem inventory_push {store : Store} {values : Array Occupancy} {node : Node}
    (old : WellFormed store) (inventory : Inventory store values) (tail : node.tail ≤ store.size) :
    ∃ added, Occupancy.appendNode values node = some added ∧ Inventory (store.push node) added := by
  obtain ⟨suffix,rep⟩ := old.represents node.tail tail
  let fresh := Occupancy.ofHints (node.bytes :: suffix)
  have total := inventory.2 _ _ rep
  refine ⟨values.push fresh,?_,?_,?_⟩
  · simp only [Occupancy.appendNode,total,Option.bind_eq_bind,Option.bind_some]
    rfl
  · simp only [Array.size_push,inventory.1]
  · intro i hints atRoot
    by_cases earlier : i ≤ store.size
    · obtain ⟨xs,before⟩ := old.represents i earlier
      have size := inventory.1
      rw [atRoot.unique (before.extend (extends_push store node)),Array.getElem?_push,ite_eq_right (by omega)]
      exact inventory.2 i xs before
    · have bound := atRoot.bound
      rw [Array.size_push] at bound
      have newest : i = store.size + 1 := by omega
      have rep' : Represents (store.push node) (store.size + 1) (node.bytes :: suffix) :=
        .cons (node?_fresh store node) (by omega) (rep.extend (extends_push store node))
      subst i
      rw [atRoot.unique rep',← inventory.1,Array.getElem?_push_size]

/-- The forward pass on a well-formed inventory succeeds and computes the semantic
count and byte sum at every original pointer. -/
theorem occupancies_of_wellFormed {store : Store} (valid : WellFormed store) :
    ∃ values, occupancies store = some values ∧ values.size = store.size + 1 ∧
      ∀ i hints, Represents store i hints → values[i]? = some (Occupancy.ofHints hints) := by
  rcases store with ⟨nodes⟩
  induction nodes using List.reverseRecOn with
  | nil =>
    refine ⟨#[⟨0,0⟩],rfl,rfl,?_⟩
    intro i hints rep
    have zero : i = 0 := Nat.eq_zero_of_le_zero rep.bound
    subst i
    rw [rep.unique Represents.nil]
    rfl
  | append_singleton nodes node ih =>
    let prior : Store := ⟨nodes⟩
    have asPush : (⟨nodes ++ [node]⟩ : Store) = prior.push node := by
      apply Array.toList_inj.mp
      rw [Array.toList_push]
    rw [asPush] at valid ⊢
    have before : WellFormed prior := fun i n read => valid i n (extends_push prior node i n read)
    obtain ⟨values,built,inv⟩ := ih before
    have tail := valid _ _ (node?_fresh prior node)
    obtain ⟨added,step,checked⟩ := inventory_push before inv (Nat.le_of_lt_succ tail)
    refine ⟨added,?_,checked⟩
    change (prior.push node).foldlM Occupancy.appendNode _ = _
    rw [Array.foldlM_push]
    change (occupancies prior >>= fun vals => Occupancy.appendNode vals node) = _
    rw [built]
    exact step

/-- Executable test of both inclusive live ceilings over the final node inventory. -/
def checkOccupancies (limits : ResourceLimits) (store : Store) : Bool :=
  (occupancies store).any fun values => values.all fun v =>
    decide (v.count ≤ limits.liveHints ∧ v.bytes ≤ limits.liveHintBytes)

/-- The linear traversal succeeds exactly when both public limits hold at all represented queues. -/
theorem checkOccupancies_iff {limits : ResourceLimits} {store : Store} (valid : WellFormed store) :
    checkOccupancies limits store = true ↔ StoreFits limits store := by
  obtain ⟨values,built,size,acc⟩ := occupancies_of_wellFormed valid
  simp only [checkOccupancies,built,Option.any_some,Array.all_eq_true,decide_eq_true_eq]
  constructor
  · intro all i hints rep
    have atRoot := acc i hints rep
    obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp atRoot
    have fits := all i bound
    rw [same] at fits
    exact fits
  · intro fits i bound
    obtain ⟨hints,rep⟩ := valid.represents i (by omega)
    rw [(Array.getElem?_eq_some_iff.mp (acc i hints rep)).2]
    exact fits i hints rep

end SP1Clean.Semantics.HintQueue
