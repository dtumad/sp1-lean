module

public import SP1Clean.Circuits.Channels.FinalMemoryChange
public import SP1Clean.Semantics.Memory.MemoryPatch
public import ToClean.Air.LogUpCircuit
public import ToClean.Air.MessageFilter

/-! # Fixed-capacity openings of the final-memory change ledger

Private slots carry tagged register or RAM words over the source snapshot. The native
encoder checks minimality and emits one field message per slot. Empty slots have zero
weight. Physical producer rows follow at a fixed offset, including their inactive rows.
Clean's balance assertion therefore has the same dimensions for every fitting opening.
Authentication of the final word values at the machine's other channels is separate.
-/

@[expose] public section

open Clean

namespace SP1Clean.FinalMemoryChange

open Air.Flat Semantics

variable {p : Nat} [Fact p.Prime]

/-- Each occupied slot pulls its tagged key exactly once. -/
def pullKey (k : MemLoc) : Interaction (ZMod p) := channel.pulledValue (encode k)

/-- The verifier owns both capacities. The private input can occupy any subset of the first block. -/
def slotPull : Option (MemLoc × BitVec 64) → Interaction (ZMod p)
  | none => LogUpCircuit.padding channel.toRaw
  | some e => pullKey e.1

private theorem slot_balance (slots : List (Option (MemLoc × BitVec 64))) (msg : Array (ZMod p)) :
    balanceOf (slots.map slotPull) msg =
      balanceOf (((slots.filterMap id).map Prod.fst).map pullKey) msg := by
  induction slots with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | none =>
      have zero : (slotPull (p := p) none).signedMult = 0 := rfl
      simp [balanceOf_cons, zero, ih]
    | some e => simp [balanceOf_cons, slotPull, ih]

/-- Encode one fixed-dimension Clean input over the opening and physical table occurrences. -/
def input? {capacity : Nat} (source : MemorySnapshot) (slots : Vector (Option (MemLoc × BitVec 64)) capacity)
    (producerCapacity : Nat) (producers : List (Interaction (ZMod p))) :=
  if source.minimalPatch (slots.toList.filterMap id) then
    LogUpCircuit.pack? channel.toRaw (capacity + producerCapacity) (slots.toList.map slotPull ++ producers)
  else none

/-- The fixed assertion checks exactly the original change pulls against the supplied
physical producers for the target reconstructed from an arbitrary accepted opening. -/
theorem input?_balance {capacity producerCapacity : Nat} {s : MemorySnapshot}
    {slots : Vector (Option (MemLoc × BitVec 64)) capacity} {producers : List (Interaction (ZMod p))} {input}
    (packed : input? s slots producerCapacity producers = some input) :
    (LogUpCircuit.circuit _ (capacity + producerCapacity)).Spec input ↔
      LogUpBalanced (((s.changes (s.applyPatch (slots.toList.filterMap id))).map pullKey) ++ producers) := by
  unfold input? at packed
  split at packed
  next minimal =>
    apply (LogUpCircuit.pack?_balanced packed).trans
    have perm := (MemorySnapshot.keys_perm_changes minimal).map (pullKey (p := p))
    unfold LogUpBalanced
    apply forall_congr'
    intro msg
    rw [balanceOf_append, slot_balance, balanceOf_perm perm, balanceOf_append]
  next => contradiction

/-- On an honest opening the assertion checks the demand of the original complete
snapshots directly, even if their sparse byte histories use different representations. -/
theorem input?_canonical {capacity producerCapacity : Nat} {s t : MemorySnapshot} {slots}
    {producers : List (Interaction (ZMod p))} {input} (opened : s.openPatch? t capacity = some slots)
    (packed : input? s slots producerCapacity producers = some input) :
    (LogUpCircuit.circuit _ (capacity + producerCapacity)).Spec input ↔
      LogUpBalanced ((s.changes t).map pullKey ++ producers) := by
  simp only [input?, MemorySnapshot.openPatch?_entries opened, MemorySnapshot.minimalPatch_patch,
    ↓reduceIte] at packed
  apply (LogUpCircuit.pack?_balanced packed).trans
  unfold LogUpBalanced
  apply forall_congr'
  intro msg
  rw [balanceOf_append, slot_balance, MemorySnapshot.openPatch?_entries opened,
    MemorySnapshot.patch_keys, balanceOf_append]

/-- Honest canonical openings fit whenever both public budgets cover their respective blocks. -/
theorem input?_isSome {capacity : Nat} {s t : MemorySnapshot} {slots}
    (opened : s.openPatch? t capacity = some slots) (producerCapacity : Nat)
    (producers : List (Interaction (ZMod p))) (fits : producers.length ≤ producerCapacity)
    (shape : ∀ row ∈ producers, row.msg.size = (channel (p := p)).toRaw.arity) :
    (input? s slots producerCapacity producers).isSome = true := by
  rw [input?, MemorySnapshot.openPatch?_entries opened, MemorySnapshot.minimalPatch_patch, ite_eq_left rfl]
  apply LogUpCircuit.pack?_isSome
  · simpa using fits
  · intro row member
    rcases List.mem_append.mp member with demand | prod
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp demand
      cases e <;> exact (slotPull _).same_size
    · exact shape _ prod

end SP1Clean.FinalMemoryChange
