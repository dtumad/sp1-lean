module

public import SP1Clean.Export.BootPayload
public import SP1Clean.Export.BootWriteCursor

/-! # Endpoint resource checks from the boot assignment

The retirement table bounds the complete byte charge at each endpoint.
It therefore bounds each individual queue and output count before field
conversion. The remaining checks read the advice masks and the final clock.
They concern the endpoints alone. Intermediate peaks require the trace.
-/

public section

namespace SP1Clean.Export.BootResourceGuard
open Air.Flat Gadgets Semantics Machine FormalModel BootClaim BootExecution

/-- Queue occupancy counts empty hints and data bytes separately. -/
@[expose] def QueueFits (limits : ResourceLimits) (xs : List Bytes) : Prop :=
  xs.length ≤ limits.liveHints ∧ (xs.map List.length).sum ≤ limits.liveHintBytes

private theorem residual (s : ExecutionSnapshot) (limits : ResourceLimits)
    (paid : s.resources .boundaryBytes ≤ limits.boundaryBytes) :
    s.resources.Fits limits ↔ QueueFits limits s.host.io.hints ∧
      s.host.requests.length ≤ limits.requests ∧
      s.host.io.publicOutput.length + s.host.stdout.length + s.host.stderr.length ≤ limits.outputBytes := by
  refine ⟨fun fit => ⟨⟨fit .liveHints, fit .liveHintBytes⟩, fit .requests, fit .outputBytes⟩, ?_⟩
  rintro ⟨⟨nodes, bytes⟩, used, out⟩ k
  cases k with
  | liveHints => exact nodes
  | liveHintBytes => exact bytes
  | requests => exact used
  | outputBytes => exact out
  | boundaryBytes => exact paid
  | _ => exact Nat.zero_le _

variable {c : BootClaim} {layout : Layout}

/-- The boot clock starts at one and HALT parks the PC at one. No memory
or trace hypothesis is needed to isolate the remaining endpoint checks. -/
theorem check_iff (w : EditWitness c layout)
    (first : (c.boot w.hints).resources .boundaryBytes ≤ c.limits.boundaryBytes)
    (last : w.packed.target.resources .boundaryBytes ≤ c.limits.boundaryBytes) :
    ResourceBoundary.checkBounds c.limits (c.boot w.hints) w.packed.target = true ↔
      QueueFits c.limits (c.publicInputs.hints ++ w.hints) ∧
      QueueFits c.limits w.endpoint.remainingHints ∧
      PrefixMask.length w.advice.repliesUsed ≤ c.limits.requests ∧
      c.output.length + w.endpoint.stdout.length + w.endpoint.stderr.length ≤ c.limits.outputBytes ∧
      1 ≤ endpointClock w.cells.toArray ∧ endpointClock w.cells.toArray - 1 ≤ c.limits.ticks ∧
      endpointClock w.cells.toArray < 2^48 := by
  have initial : (c.boot w.hints).resources.Fits c.limits ↔
      QueueFits c.limits (c.publicInputs.hints ++ w.hints) := by
    rw [residual _ _ first]
    exact ⟨And.left, fun q => ⟨q, Nat.zero_le _, Nat.zero_le _⟩⟩
  have requests : w.packed.target.host.requests.length = PrefixMask.length w.advice.repliesUsed := by
    change ((c.publicInputs.replies.take w.endpoint.consumed.val).map HookReply.request).length =
      w.endpoint.consumed.val
    rw [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt_succ w.endpoint.consumed.isLt)]
  have pc : w.packed.target.pc.toNat < 2^48 := by
    change (((w.packed.endpoint.registers.restore c).get? .PC).getD 0).toNat < 2^48
    rw [BootRegisters.pc_restore]
    exact (by decide : haltPc.toNat < 2^48)
  rw [ResourceBoundary.checkBounds_iff, ResourceBoundary.Bounds, initial, residual _ _ last, requests]
  exact ⟨fun ⟨q, ⟨r, u, o⟩, a, b, t, _⟩ => ⟨q, r, u, o, a, b, t⟩,
    fun ⟨q, r, u, o, a, b, t⟩ => ⟨q, ⟨r, u, o⟩, a, b, t, pc⟩⟩

private theorem components (s : ExecutionSnapshot) :
    ByteChunks.cost s.host.io.hints ≤ s.resources .boundaryBytes ∧
      s.host.io.publicOutput.length + s.host.stdout.length + s.host.stderr.length ≤
        s.resources .boundaryBytes := by
  simp only [ExecutionSnapshot.resources, HostState.payloadCost, hintPayloadCost, BootHostBudget.queue_cost]
  simp only [bytePayloadCost]
  omega

-- Even when a separate limit exceeds the field, the paid quantity fits.
private theorem within {n budget : Nat} (small : budget < SP1Prime) (paid : n ≤ budget) (limit : Nat) :
    BootHostCheck.Within AddressSum.Spec (min limit budget) (n : SP1Field) ↔ n ≤ limit := by
  rw [BootHostCheck.within_iff _ _ ((min_le_right ..).trans_lt small) (paid.trans_lt small),
    le_min_iff, and_iff_left paid]

/-- The incoming queue includes public hints. The outgoing queue has an empty
public prefix. In each case the live slots minus the markers count data bytes. -/
@[expose] def Queue (add : AddressSum.Inputs SP1Field → Prop) (limits : ResourceLimits) (fixed : List Bytes)
    {n : Nat} (x : ByteChunks.Input n SP1Field) : Prop :=
  let markers := (BootQueueCounts.counts x).2
  BootHostCheck.Within add (min limits.liveHints limits.boundaryBytes)
      ((fixed.length : SP1Field) + markers) ∧
    BootHostCheck.Within add (min limits.liveHintBytes limits.boundaryBytes)
      (((fixed.map List.length).sum : SP1Field) + (x.1.1.toList.sum - markers))

private theorem queue_iff (limits : ResourceLimits) (fixed : List Bytes)
    {n : Nat} (x : ByteChunks.Input n SP1Field)
    (ok : (ByteChunks.circuit n (by decide : 2^8 < SP1Prime)).Spec x)
    (small : limits.boundaryBytes < SP1Prime)
    (paid : ByteChunks.cost (fixed ++ ByteChunks.opened x) ≤ limits.boundaryBytes) :
    Queue AddressSum.Spec limits fixed x ↔ QueueFits limits (fixed ++ ByteChunks.opened x) := by
  obtain ⟨markers, live, _⟩ := BootHostCheck.queue x ok
  have nodes : (fixed ++ ByteChunks.opened x).length ≤ limits.boundaryBytes :=
    (Nat.le_add_right ..).trans paid
  have bytes : ((fixed ++ ByteChunks.opened x).map List.length).sum ≤ limits.boundaryBytes :=
    (Nat.le_add_left ..).trans paid
  rw [QueueFits, ← within small nodes limits.liveHints, ← within small bytes limits.liveHintBytes]
  simp only [Queue, markers, live, ByteChunks.cost, List.length_append, List.map_append,
    List.sum_append, Nat.cast_add, add_sub_cancel_left]

private theorem requests_iff {n : Nat} (mask : Vector SP1Field n) (ok : (PrefixMask.circuit n).Spec mask)
    (limit : Nat) : ByteBuffer.read mask limit = 0 ↔ PrefixMask.length mask ≤ limit := by
  obtain ⟨k, room, bits⟩ := ok
  rw [PrefixMask.count_eq _ room bits]
  by_cases h : limit < n
  · have bit : mask[limit] = if limit < k then 1 else 0 := bits ⟨limit, h⟩
    simp [ByteBuffer.read, h, bit]
  · have above := Nat.le_of_not_lt h
    simp [ByteBuffer.read, above, room.trans above]

/-- The duration starts at boot clock one. A bounded slack and a checked
addition enforce the inclusive tick limit even if it exceeds 48 bits. -/
@[expose] def Ticks (add : AddressSum.Inputs SP1Field → Prop) (limit : Nat) (clock : fields 3 SP1Field) : Prop :=
  ∃ elapsed, BootTotals.Bounded add (min limit (2^48 - 1)) elapsed ∧
    add ⟨Address.ofNat 1, elapsed, clock⟩

private theorem ticks_iff (limit : Nat) (h : SP1PublicIO SP1Field) (bounded : h.LimbBounds) :
    Ticks AddressSum.Spec limit (BootWriteCursor.parts h).address ↔
      1 ≤ clkNat h.final_clk_high h.final_clk_low ∧
      clkNat h.final_clk_high h.final_clk_low - 1 ≤ limit ∧
      clkNat h.final_clk_high h.final_clk_low < 2^48 := by
  obtain ⟨_, _, _, _, _, _, _, lo, ml, mh, hi, _⟩ := bounded
  let parts := BootWriteCursor.parts h
  have good : parts.Bounded := ⟨lo, ml, mh, hi⟩
  have time : Address.toNat parts.address = clkNat h.final_clk_high h.final_clk_low := parts.time good
  have small : min limit (2^48 - 1) < 2^48 := by omega
  rw [← time]
  constructor
  · rintro ⟨d, valid, _, _, _, eq⟩
    obtain ⟨k, fit, rfl⟩ := (BootTotals.bounded_iff small d).mp valid
    change Address.toNat parts.address = Address.toNat (Address.ofNat (p := SP1Prime) 1) +
      Address.toNat (Address.ofNat (p := SP1Prime) k) at eq
    rw [Address.toNat_ofNat _ (by decide), Address.toNat_ofNat _ (fit.trans_lt small)] at eq
    exact ⟨by omega, by omega, Address.toNat_lt (parts.address_bounded good)⟩
  · rintro ⟨start, ticks, bound⟩
    refine ⟨_, (BootTotals.bounded_iff small _).mpr ⟨Address.toNat parts.address - 1, by omega, rfl⟩, ?_⟩
    rw [BootTotals.add_iff 1 (Address.toNat parts.address - 1) (by omega), Nat.add_sub_of_le start,
      Address.ofNat_toNat (parts.address_bounded good)]

/-- Five bounded counts, one reply prefix bit, and the header clock. -/
@[expose] def Checked (add : AddressSum.Inputs SP1Field → Prop) (c : BootClaim) {cap : AdviceCapacity}
    (x : Advice cap c.publicInputs.replies.length SP1Field) (clock : fields 3 SP1Field) : Prop :=
  Queue add c.limits c.publicInputs.hints x.source ∧ Queue add c.limits [] x.target ∧
    ByteBuffer.read x.repliesUsed c.limits.requests = 0 ∧
    BootHostCheck.Within add (min c.limits.outputBytes c.limits.boundaryBytes)
      ((c.output.length : SP1Field) + x.stdout.1.toList.sum + x.stderr.1.toList.sum) ∧
    Ticks add c.limits.ticks clock

/-- Substitution for the complete native resource guard at any checked
opening with the two measured payloads and a well-formed header. -/
theorem checked_iff (w : EditWitness c layout) (controls : w.Controls)
    (small : c.limits.boundaryBytes < SP1Prime) {z : BootPayload.Measurements SP1Field}
    (measured : BootPayload.Measured c.limits.boundaryBytes
      ((c.boot w.hints).resources .boundaryBytes) (w.packed.target.resources .boundaryBytes) z)
    (bounded : (SlotEnsemble.header SP1PublicIO (Environment.fromArray w.cells.toArray (.empty SP1Field))).LimbBounds) :
    Checked AddressSum.Spec c w.advice (BootWriteCursor.parts (SlotEnsemble.header SP1PublicIO
      (Environment.fromArray w.cells.toArray (.empty SP1Field)))).address ↔
      ResourceBoundary.checkBounds c.limits (c.boot w.hints) w.packed.target = true := by
  obtain ⟨_, _, first, last⟩ := measured.1
  have ok : Advice.Valid w.advice := controls.2
  obtain ⟨queue, outputs⟩ := components w.packed.target
  rw [check_iff w first last, Checked]
  refine and_congr (queue_iff c.limits c.publicInputs.hints w.advice.source ok.1 small
    ((components (c.boot w.hints)).1.trans first)) ?_
  refine and_congr (queue_iff c.limits [] w.advice.target ok.2.1 small (queue.trans last)) ?_
  refine and_congr (requests_iff w.advice.repliesUsed ok.2.2.2.2.1 _) ?_
  refine and_congr ?_ (ticks_iff _ _ bounded)
  rw [(BootHostCheck.stream _ ok.2.2.1).1, (BootHostCheck.stream _ ok.2.2.2.1).1,
    ← Nat.cast_add, ← Nat.cast_add]
  exact within small (outputs.trans last) _

end SP1Clean.Export.BootResourceGuard
