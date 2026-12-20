module

public import SP1Clean.Export.BootAdvice
public import SP1Clean.Export.BootTotals
import SP1Clean.Export.BootSnapshotOrder
public import SP1Clean.Native.Operations.HintAllocationSeal
import SP1Clean.Semantics.Host.HintQueueSuffix

/-! # Hint endpoints and allocation limits from advice

The word walk ends at the total number of padded words. The outgoing
state also supplies the rebased queue for the next shard. The cumulative
allocation limit includes the original public hints and the private suffix,
including nodes that have since been consumed.
-/

public section

open Clean

namespace SP1Clean.Export.BootQueueSeal
open Circuit Gadgets Semantics Semantics.HintQueue Machine FormalModel BootExecution
open HostHintQueue HostHintSnapshot BootQueueCounts

/-- Three small counters and their potentially larger allocation ceiling. -/
structure Counters (F : Type) where
  /-- Number of incoming buffers, including the public prefix. -/
  incoming : fields 3 F
  /-- Number of buffers at the outgoing boundary. -/
  outgoing : fields 3 F
  /-- Number of word rows before the terminal cursor. -/
  words : fields 3 F
  /-- Number of initial nodes plus the allocation allowance. -/
  ceiling : fields 3 F
deriving ProvableStruct
provable_struct_eval_lemmas Counters

variable {cap : AdviceCapacity} (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)

/-- Lift the field counts into canonical three-limb addresses before adding the
public allocation allowance. The resulting address can exceed the field modulus. -/
@[expose] def Checked (coordinate : fields 3 SP1Field → Prop) (add : AddressSum.Inputs SP1Field → Prop)
    (z : Counters SP1Field) : Prop :=
  (coordinate z.incoming ∧ BootWordKey.scalar z.incoming =
    (c.publicInputs.hints.length : SP1Field) + (counts x.source).2) ∧
  (coordinate z.outgoing ∧ BootWordKey.scalar z.outgoing = (counts x.target).2) ∧
  (coordinate z.words ∧ BootWordKey.scalar z.words = (counts x.target).1) ∧
  add ⟨z.incoming, Address.ofNat c.limits.allocatedHints, z.ceiling⟩

/-- Values in the native installation at the two decoded queues. -/
@[expose] def encode (source target : List Bytes) : Counters SP1Field :=
  ⟨Address.ofNat source.length, Address.ofNat target.length,
    Address.ofNat (wordRows target), CumulativeBudget.ceiling (source.length + c.limits.allocatedHints)⟩

private theorem ceiling_iff (k : Nat) (h : k < SP1Prime)
    (bound : c.limits.allocatedHints < SP1Prime) (a : fields 3 SP1Field) :
    AddressSum.Spec ⟨Address.ofNat k, Address.ofNat c.limits.allocatedHints, a⟩ ↔
      a = CumulativeBudget.ceiling (k + c.limits.allocatedHints) := by
  have limit : 2 * SP1Prime < 2^48 := by decide
  have small : k + c.limits.allocatedHints < 2^48 := by omega
  rw [CumulativeBudget.ceiling, Nat.min_eq_left (by omega)]
  exact BootTotals.add_iff _ _ small a

/-- No honest-generation assumption is needed to recover all four counters. -/
theorem checked_iff (valid : Advice.Valid x)
    (room : ByteChunks.cost c.publicInputs.hints + cap.queue < SP1Prime)
    (bound : c.limits.allocatedHints < SP1Prime) (z : Counters SP1Field) :
    Checked c x BootWordCheck.coordinate AddressSum.Spec z ↔
      z = encode c (c.publicInputs.hints ++ ByteChunks.opened x.source) (ByteChunks.opened x.target) := by
  obtain ⟨fit, eq⟩ := (Advice.valid_iff c x).mp valid
  let hs := ByteChunks.opened x.source
  let ts := ByteChunks.opened x.target
  have sh : ByteChunks.cost hs ≤ cap.queue := fit.1
  have th : ByteChunks.cost ts ≤ cap.queue := fit.2.1
  have s : x.source = ByteChunks.pack cap.queue hs := congrArg Advice.source eq
  have t : x.target = ByteChunks.pack cap.queue ts := congrArg Advice.target eq
  have source : (c.publicInputs.hints ++ hs).length < SP1Prime := by
    rw [List.length_append]
    unfold ByteChunks.cost at sh room
    omega
  have target : ts.length < SP1Prime := by unfold ByteChunks.cost at th; omega
  have words : wordRows ts < SP1Prime := (BootSnapshotOrder.wordRows_le_cost ts).trans_lt (by omega)
  have len : (c.publicInputs.hints.length : SP1Field) + hs.length =
      ((c.publicInputs.hints ++ hs).length : SP1Field) := by rw [List.length_append, Nat.cast_add]
  conv => lhs; rw [Checked, s, t, counts_pack _ sh, counts_pack _ th]
  dsimp only
  rw [len, address_iff _ _ source, address_iff _ _ target, address_iff _ _ words]
  constructor
  · rcases z with ⟨a, b, d, e⟩
    rintro ⟨rfl, rfl, rfl, add⟩
    rw [(ceiling_iff c _ source bound e).mp add]
    rfl
  · rintro rfl
    exact ⟨rfl, rfl, rfl, (ceiling_iff c _ source bound _).mpr rfl⟩

/-- The same address determines the head and allocation frontier after rebasing. -/
@[expose] def rebase {R : Type} [Zero R] (a : fields 3 R) : State R := ⟨0, 0, a, a⟩

theorem rebase_eq (xs : List Bytes) :
    rebase (Address.ofNat (p := SP1Prime) xs.length) = HostHintQueueBoundary.initial xs := by
  rw [HostHintQueueBoundary.initial, ofList_head, State.encode, rebase]
  simp

end SP1Clean.Export.BootQueueSeal
