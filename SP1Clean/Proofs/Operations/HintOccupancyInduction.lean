module

public import SP1Clean.Native.Operations.HintOccupancyStep

/-! # Authentication along physical suffix lookups

Every allocator ticket supplies a real immutable node. A parent receipt comes either
from the preprocessed source or from another checked allocation. Strict descent of
the authenticated tail pointer rules out cycles, including when inputs are reordered
and the child will never be read.
-/

public section

open Clean

namespace SP1Clean.HintNodeOccupancy
open Semantics Semantics.HintQueue

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- The allocator's true node contents and length, shared by its complete unit ticket. -/
@[expose] def Step.Stored (store : Store) (r : Step (ZMod p)) : Prop :=
  ∃ (original : WriteAllocation.Step (ZMod p)) (bytes : Bytes), original.node.node = r.node ∧
    node? store (Address.toNat r.node.pointer) = some ⟨bytes,Address.toNat r.node.tail⟩ ∧
    Address.toNat original.length = bytes.length

/-- Soundness of every fresh suffix, including the intermediate allocations of a hook. -/
theorem authenticated_fresh {limits : ResourceLimits} {hints : List Bytes} {store : Store}
    {rows : List (Step (ZMod p))} (well : WellFormed store) (extendsSource : Extends (ofList hints).1 store)
    (localRows : ∀ r ∈ rows, r.Valid limits ∧ r.Stored store)
    (parents : ∀ r ∈ rows, (sourceTable hints).Spec r.parent ∨ ∃ q ∈ rows, q.child = r.parent) :
    ∀ r ∈ rows, ∃ queue, Represents store (Address.toNat r.node.pointer) queue ∧
      r.next.value = Occupancy.ofHints queue ∧ QueueFits limits queue := by
  have allAt (i : ℕ) : ∀ r ∈ rows, Address.toNat r.node.pointer = i →
      ∃ queue, Represents store i queue ∧ r.next.value = Occupancy.ofHints queue ∧ QueueFits limits queue := by
    induction i using Nat.strong_induction_on with
    | h i earlier =>
      intro r member ptr
      obtain ⟨valid,original,bytes,same,found,length⟩ := localRows r member
      have descending : Address.toNat r.node.tail < Address.toNat r.node.pointer := well _ _ found
      have parent : r.parent.Binds store := by
        rcases parents r member with source | ⟨q,paid,matchParent⟩
        · obtain ⟨_,suffix,rep,counts⟩ := source_sound hints r.parent source
          exact ⟨suffix,rep.extend extendsSource,counts⟩
        · have tail := congrArg (fun rec : Receipt (ZMod p) => Address.toNat rec.pointer) matchParent
          change Address.toNat q.node.pointer = Address.toNat r.node.tail at tail
          obtain ⟨suffix,atTail,counts,_⟩ := earlier _ (ptr ▸ descending) q paid tail
          exact ⟨suffix,atTail,(congrArg (fun rec : Receipt (ZMod p) => rec.totals.value) matchParent).symm.trans counts⟩
      obtain ⟨suffix,atTail,counts⟩ := parent
      have step : Spec limits (atStep original r.prior r.next) := by
        simpa only [atStep,WriteAllocation.Step.length,same,Step.update] using valid.2.2
      obtain ⟨total,fits⟩ := step.prepend counts length
      exact ⟨bytes :: suffix,ptr ▸ Represents.cons found descending atTail,total,fits⟩
  exact fun r member => allAt _ r member rfl

omit [Fact p.Prime] [Fact (2^17 < p)] in
/-- Coverage of the historical frontier converts checked fresh rows and the admitted input
to the executable test of both live peaks over the whole path. -/
theorem all_roots_fit {limits : ResourceLimits} {hints : List Bytes} {store : Store}
    {rows : List (Step (ZMod p))} (well : WellFormed store) (extendsSource : Extends (ofList hints).1 store)
    (input : QueueFits limits hints)
    (fresh : ∀ r ∈ rows, ∃ queue, Represents store (Address.toNat r.node.pointer) queue ∧ QueueFits limits queue)
    (covers : ∀ i, (ofList hints).1.size < i → i ≤ store.size → ∃ r ∈ rows, Address.toNat r.node.pointer = i) :
    checkOccupancies limits store = true := by
  apply (checkOccupancies_iff well).mpr
  intro i queue represented
  by_cases old : i ≤ (ofList hints).1.size
  · obtain ⟨suffix,origin⟩ := (ofList_wellFormed hints).represents i old
    exact represented.unique (origin.extend extendsSource) ▸ (ofList_fits_iff _ _).mpr input i suffix origin
  · obtain ⟨r,mem,atRoot⟩ := covers i (by omega) represented.bound
    obtain ⟨suffix,rep,ok⟩ := fresh r mem
    exact represented.unique (atRoot ▸ rep) ▸ ok

end SP1Clean.HintNodeOccupancy
