/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.BootHostCharges
public import ToClean.Gadgets.PrefixLookup

/-! # Host charges from the submitted masks

The queue scan supplies both marker counts. Four sums of live bits count the
occupied queue slots and the two private output lengths. One prefix selection
on the public replies supplies the cost of pending replies and recorded requests.
-/

public section

namespace SP1Clean.Export.BootHostCheck

open Gadgets Semantics Machine FormalModel BootClaim BootExecution BootHostBudget
private theorem byte_lt : 2^8 < SP1Prime := by decide

private theorem tape_live (xs : List Bytes) (pad : Nat) :
    ((ByteChunks.tape (p := SP1Prime) xs pad).map Prod.fst).sum = (ByteChunks.cost xs : SP1Field) := by
  induction xs with
  | nil =>
    change ((List.replicate pad (ByteChunks.vacant : ByteChunks.Slot SP1Field)).map Prod.fst).sum =
      ((0 : Nat) : SP1Field)
    rw [List.map_replicate, List.sum_replicate]
    simp only [ByteChunks.vacant, smul_zero, Nat.cast_zero]
  | cons bs xs ih =>
    rw [ByteChunks.tape_cons, List.map_cons, List.map_append, List.sum_cons, List.sum_append, ih]
    have block : ((bs.map (ByteChunks.octet (p := SP1Prime))).map Prod.fst).sum = (bs.length : SP1Field) := by
      rw [List.map_map]
      change (bs.map fun _ => (1 : SP1Field)).sum = _
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]
    have len : ByteChunks.cost (bs :: xs) = 1 + (bs.length + ByteChunks.cost xs) := by
      simp only [ByteChunks.cost, List.length_cons, List.map_cons, List.sum_cons]
      omega
    simp only [block, len, Nat.cast_add, Nat.cast_one, ByteChunks.marker]

theorem queue {n : Nat} (x : ByteChunks.Input n SP1Field)
    (ok : (ByteChunks.circuit n byte_lt).Spec x) :
    (BootQueueCounts.counts x).2 = ((ByteChunks.opened x).length : SP1Field) ∧
      x.1.1.toList.sum = (ByteChunks.cost (ByteChunks.opened x) : SP1Field) ∧
      ByteChunks.cost (ByteChunks.opened x) ≤ n := by
  have live : (ByteChunks.slots x).map Prod.fst = x.1.1.toList := by
    apply List.ext_getElem <;> simp [ByteChunks.slots]
  obtain ⟨xs, room, rfl⟩ := ok
  rw [ByteChunks.opened_pack byte_lt room, ← live, ByteChunks.slots_pack room]
  exact ⟨BootQueueCounts.buffers_pack xs room, tape_live .., room⟩

theorem stream {n : Nat} (x : ByteBuffer.Input n SP1Field)
    (ok : (ByteBuffer.circuit n byte_lt).Spec x) :
    x.1.toList.sum = ((ByteBuffer.opened x).length : SP1Field) ∧ (ByteBuffer.opened x).length ≤ n := by
  obtain ⟨bs, room, rfl⟩ := ok
  rw [ByteBuffer.opened_pack byte_lt room]
  refine ⟨?_, room⟩
  rw [TablePadding.prefix_eq (ByteBuffer.pack (p := SP1Prime) n bs).1 room (fun i => by simp [ByteBuffer.pack])]
  simp [List.sum_replicate]

variable {cap : AdviceCapacity}

/-- Two output addresses for the host part of the boundary-byte checks. -/
@[expose] def Valid (add : AddressSum.Inputs SP1Field → Prop) (c : BootClaim)
    (x : Advice cap c.publicInputs.replies.length SP1Field) (src dst : fields 3 SP1Field) : Prop :=
  Charges add c src dst
    (BootQueueCounts.counts x.source).2 x.source.1.1.toList.sum
    (BootQueueCounts.counts x.target).2 x.target.1.1.toList.sum
    x.stdout.1.toList.sum x.stderr.1.toList.sum
    (PrefixMask.select (fun k => (hooks c k : SP1Field)) x.repliesUsed)

/-- The same two addresses work with every PC, clock and edit list. The
capacity hypotheses concern only the public layout. -/
theorem valid_iff (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)
    (src dst : fields 3 SP1Field) (ok : Advice.Valid x)
    (small : c.limits.boundaryBytes ≤ 2^29 + 124)
    (queues : cap.queue ≤ c.limits.boundaryBytes) (outputs : cap.output ≤ c.limits.boundaryBytes)
    (pc : BitVec 64) (clock : Nat) (es : List (MemLoc × BitVec 64)) :
    Valid AddressSum.Spec c x src dst ↔
      let lo := (c.boot (ByteChunks.opened x.source)).host.payloadCost
      let hi := (((Advice.endpoint c x).opening pc clock es).snapshot c).host.payloadCost
      lo ≤ c.limits.boundaryBytes ∧ hi ≤ c.limits.boundaryBytes ∧
        src = Address.ofNat lo ∧ dst = Address.ofNat hi := by
  obtain ⟨ms, ls, left⟩ := queue x.source ok.1
  obtain ⟨mt, lt, right⟩ := queue x.target ok.2.1
  obtain ⟨stdout, out⟩ := stream x.stdout ok.2.2.1
  obtain ⟨stderr, err⟩ := stream x.stderr ok.2.2.2.1
  have retained : PrefixMask.select (fun k => (hooks c k : SP1Field)) x.repliesUsed =
      (hooks c (PrefixMask.length x.repliesUsed) : SP1Field) := by
    obtain ⟨k, fit, bits⟩ := ok.2.2.2.2.1
    rw [PrefixMask.count_eq _ fit bits, PrefixMask.select_eq _ _ fit bits]
  dsimp only
  rw [Valid, ms, ls, mt, lt, stdout, stderr, retained, initial_eq c x, final_eq c x pc clock es]
  exact charges_iff c src dst _ _ _ _ _ _ _ small
    (Nat.le_add_right ..) (left.trans queues) (Nat.le_add_right ..) (right.trans queues)
    (out.trans outputs) (err.trans outputs)

end SP1Clean.Export.BootHostCheck
