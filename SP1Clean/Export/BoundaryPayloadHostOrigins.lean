module

public import SP1Clean.Export.BoundaryPayloadHostPorts
public import SP1Clean.Export.BoundaryPayloadHostHeaders
import SP1Clean.Export.SpatialHostResourceSoundness
public import SP1Clean.Proofs.Completeness.BoundaryPayloadReceiverInputs
import Mathlib.Tactic.IntervalCases
import SP1Clean.Export.NativeHintWordCharges
import SP1Clean.Export.SpatialResourceSoundness

/-! # Constructing host receivers from the original accepted publishers

Every enabled HINT_READ and WRITE has a retirement on the same CPU carrier. Its unpadded
length is paid by the corresponding original resource meter, and its incoming clock and
descriptor supply the encoding required by the signed host receiver.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Channels Machine Semantics Soundness NativeCore WriteEffects BoundaryPayload
  WriteObservationAssembly HostHintReadCPU HostHintReadLocal
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly
  WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing WriteObservationAssembly.assembly
  SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views HostLocalCore.tables LocalCore.tables

private theorem hint_encoded {r : HostHintReadChip.Inputs SP1Field} (spec : HostHintReadChip.Spec r)
    (fits : Address.toNat (HostSources.hint r).length + 8 < 2^48) : (HostSources.hint r).Encoded := by
  have stamp : ClockOrder.Spec r.clock := spec.2.2.2.2.2.2.1
  have limbs : r.call.arg2.isU64 := by
    rw [spec.2.2.2.1]
    exact spec.2.2.2.2.2.2.2.1.2.1
  refine ⟨?_,fits,Or.inl ⟨rfl,stamp.2.2.2.1,stamp.2.2.1,rfl,rfl⟩⟩
  rintro ⟨i,hi⟩
  interval_cases i
  · exact limbs 0
  · exact limbs 1
  · exact limbs 2

private theorem hint_origin {image : ProgramImage} {source target : ExecutionSnapshot}
    {host : EnsembleWitness (native image source target)} (ok : host.Constraints)
    (room : host.InteractionsFit .logUp) (paid : ExternalSourcesOpen host)
    (c : GroundingCarrier (cpuBoundary host)) (env : Environment SP1Field)
    (member : env ∈ HostHintReadCoverage.activeEnvs (handlerTable (nativeHost host)) (handlerTable (nativeHost host)).data) :
    let r := HostHintReadCoverage.input env
    HostHintReadChip.Spec r ∧ Word.toNat r.call.arg2 ∈ c.events.filterMap HintReadDemand.length? ∧
      ∃ i : Fin c.ordered.length, hostClock (HostSources.hint r) = c.timeline.start i := by
  intro r
  obtain ⟨store,stored⟩ := native_persistent_queue host ok room paid
  have each := native_host_queue_specs (w := host) ok room paid stored (handlerTable (nativeHost host)) (List.mem_cons_self ..)
  have on := of_decide_eq_true (List.mem_filter.mp member).2
  obtain ⟨cells,here,atRow⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  have valid := each cells here
  rw [handlerTable_component] at valid
  have live : HostHintReadChip.Spec r := by
    subst env
    exact HostHintReadCoverage.active_spec _ valid on
  have found := (native_hint_stamps ok room paid c).mem_iff.mpr
    (List.mem_map_of_mem (f := fun e => let call := (HostHintReadCoverage.input e).call
      (clkNat call.clk_high call.clk_low,Word.toNat call.arg2)) member)
  obtain ⟨row,physical,found⟩ := List.mem_filterMap.mp found
  cases length : HintReadDemand.length? row.event with
  | none => simp [length] at found
  | some n =>
    simp only [length,Option.map_some,Option.some.injEq] at found
    have time := congrArg Prod.fst found
    have size : n = Word.toNat r.call.arg2 := congrArg Prod.snd found
    refine ⟨live,List.mem_filterMap.mpr ⟨_,List.mem_map_of_mem (f := ExecutionRow.event) physical,
      length.trans (congrArg some size)⟩,?_⟩
    obtain ⟨i,within,eq⟩ := List.mem_iff_getElem.mp physical
    refine ⟨⟨i,within⟩,?_⟩
    change clkNat r.call.clk_high r.call.clk_low = c.timeline.start i
    change StateMsg.timeNat (row.edge (nativeHost host).data).1 = _ at time
    rw [← eq,(c.ordered[i]).edge_setData (nativeHost host).data (cpuBoundary host).data] at time
    exact time.symm.trans (native_carrier_clock c ⟨i,within⟩)

private theorem unpadded_le {n : ℕ} {lengths : List ℕ} (mem : n ∈ lengths) :
    n ≤ 8 * (HintReadDemand.continuing lengths + lengths.length) := by
  have counted := List.le_sum_of_mem (List.mem_map_of_mem (f := fun k : ℕ => k / 8) mem)
  have live := List.length_pos_of_mem mem
  unfold HintReadDemand.continuing
  omega

/-- The original host publishers have bounded 48-bit encodings, classified WRITE routes,
and a real retiring CPU index. Each HINT_READ is bounded by the padded-write meter and
each WRITE by the unpadded-read meter on these same witness arrays. -/
theorem host_record_inputs (w : EnsembleWitness (prior ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp)
    (limits : ctx.limits.LE (.native SP1Prime))
    (c : GroundingCarrier (cpuBoundary (hostObserver ctx (HintPeaks.readWitness ctx w))))
    {h : HostHeader SP1Field} (member : h ∈ hostRecords ctx w) :
    h.Encoded ∧ (h.hint = 0 → ∃ fd, h.route = ((WriteRoute.ofDescriptor fd).tag : SP1Field)) ∧
    Address.toNat h.length ≤ (if h.hint = 1 then ctx.limits.writeBytes else ctx.limits.readBytes) ∧
    ∃ i : Fin c.ordered.length, hostClock h = c.timeline.start i := by
  let read := HintPeaks.readWitness ctx w
  let host := hostObserver ctx read
  obtain ⟨pOK,pFit,pPaid⟩ := HintPeaks.project_valid ctx w checked fit raw
  obtain ⟨aOK,aFit,aPaid⟩ := HostResources.allocationObserver_valid ctx _ pOK pFit pPaid
  obtain ⟨rOK,rFit,rPaid⟩ := HostResources.readObserver_valid ctx _ aOK aFit aPaid
  obtain ⟨ok,room,paid⟩ := host_observer_funded ctx read rOK rFit rPaid
  rw [host_records] at member
  rcases List.mem_append.mp member with hint | write
  · obtain ⟨env,here,rfl⟩ := List.mem_map.mp hint
    obtain ⟨live,occurs,clock⟩ := hint_origin ok room paid c env here
    have cut := HostResources.execution_write_words ctx _ aOK aFit aPaid c
    have charged := (HostResources.source_bounds ctx _ aOK aFit aPaid).writeBytes
    rw [cut] at charged
    have small := (unpadded_le occurs).trans charged
    rw [← hint_header_length live] at small
    have ceiling : ctx.limits.writeBytes ≤ 2130706432 := limits.2.2.2.1
    refine ⟨hint_encoded live (by omega),?_,?_,clock⟩
    · exact fun impossible => (one_ne_zero impossible).elim
    · simpa only [HostSources.hint,ite_true] using small
  · obtain ⟨d,here,rfl⟩ := List.mem_map.mp write
    have valid := (physical_dispatch_valid host ok room paid d here).1
    have metered : d.request.header.length.toNat ≤ physicalReadBytes host :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : Dispatch SP1Field => r.request.header.length.toNat) here)
    have small := metered.trans (physical_read_bytes_bound ctx read rOK rFit rPaid)
    rw [valid.guest_length,← valid.2.2.1] at small
    have ceiling : ctx.limits.readBytes ≤ 2130706432 := limits.2.2.1
    obtain ⟨_,_,_,_,_,_,_,next,_,span,_,_⟩ := valid
    have encoded : (HostSources.write d).Encoded := ⟨span.2.1,by change Address.toNat d.payloadLength + 8 < 2^48; omega,
      Or.inr ⟨rfl,next.1⟩⟩
    obtain ⟨_,⟨_,⟨_,ds,tape⟩,_⟩⟩ := observed_write_tape ctx read rOK rFit rPaid
    have member := tape.exhaustive.mem_iff.mpr here
    have classified := (tape.origin d member).1.2
    obtain ⟨k,hi,eq⟩ := List.mem_iff_getElem.mp member
    obtain ⟨position,_,atCall⟩ := tape.cpu_positions c
    refine ⟨encoded,fun _ => ⟨_,classified⟩,?_,position ⟨k,hi⟩,?_⟩
    · simpa only [HostSources.write,zero_ne_one,ite_false] using small
    · simp only [hostClock,HostSources.write,zero_ne_one,ite_false]
      simpa only [eq] using (atCall ⟨k,hi⟩).1.1.symm

/-- The physical receiver checks each limb used by the chronological signed-prefix sums. -/
theorem host_receipt_limbs {r : Host SP1Field} (valid : r.Valid) :
    Address.Bounded r.receipt.source.clock ∧ Address.Bounded r.receipt.consumed ∧ Address.Bounded r.receipt.produced :=
  ⟨r.clock.address_bounded valid.2.2.1,valid.2.2.2.2.1.2.2.1,valid.2.2.2.2.2.2.2.1⟩

private theorem receipt_clock (r : Host SP1Field) (valid : r.Valid) :
    Address.toNat r.receipt.source.clock = hostClock r.header := by
  rcases valid.2.1 with write | read
  · simp only [Host.receipt,Host.header_write r write,hostClock,zero_ne_one,ite_false]
  · simpa only [Host.receipt,Host.header_hint r read,hostClock,ite_true,circuit_norm]
      using r.clock.time valid.2.2.1

private theorem receipt_amounts (r : Host SP1Field) (valid : r.Valid)
    (classify : r.hint = 0 → ∃ fd, r.route = ((WriteRoute.ofDescriptor fd).tag : SP1Field)) :
    Address.toNat r.receipt.consumed + Address.toNat r.receipt.produced ≤ Address.toNat r.length + 8 := by
  change r.change.consumed + r.change.produced ≤ _
  rcases valid.2.1 with write | read
  · obtain ⟨fd,tag⟩ := classify write
    rw [r.write_change valid write fd tag]
    cases WriteRoute.ofDescriptor fd <;> simp [WriteRoute.payloadChange]
    omega
  · rw [r.hint_change valid read]
    change 8 + Address.toNat r.length + 0 ≤ Address.toNat r.length + 8
    omega

/-- The actual generated receiver is valid and active, repeats its original header and
retirement clock, and charges at most one paid length plus eight bytes in total. -/
theorem host_receiver_inputs (w : EnsembleWitness (prior ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp)
    (limits : ctx.limits.LE (.native SP1Prime))
    (c : GroundingCarrier (cpuBoundary (hostObserver ctx (HintPeaks.readWitness ctx w))))
    {h : HostHeader SP1Field} (member : h ∈ hostRecords ctx w) :
    let r := Host.fromHeader h
    r.Valid ∧ r.header = h ∧ r.active = 1 ∧
    Address.toNat r.receipt.consumed + Address.toNat r.receipt.produced < SP1Prime + 8 ∧
    ∃ i : Fin c.ordered.length, Address.toNat r.receipt.source.clock = c.timeline.start i := by
  intro r
  obtain ⟨encoded,classified,bytes,pos,clock⟩ := host_record_inputs ctx w checked fit raw limits c member
  have valid := Host.fromHeader_valid h encoded classified
  obtain ⟨source,on⟩ := Host.fromHeader_source h encoded
  have size : r.length = h.length := congrArg HostHeader.length source
  have kind : r.hint = h.hint := congrArg HostHeader.hint source
  have tag : r.route = h.route := congrArg HostHeader.route source
  have sums := receipt_amounts r valid (fun write => by
    obtain ⟨fd,eq⟩ := classified (kind.symm.trans write)
    exact ⟨fd,tag.trans eq⟩)
  have readBound : ctx.limits.readBytes < SP1Prime := Nat.lt_of_le_of_lt limits.2.2.1 (by decide)
  have writeBound : ctx.limits.writeBytes < SP1Prime := Nat.lt_of_le_of_lt limits.2.2.2.1 (by decide)
  refine ⟨valid,source,on,?_,pos,(receipt_clock r valid).trans ((congrArg hostClock source).trans clock)⟩
  rw [size] at sums
  split at bytes <;> omega

end SP1Clean.Export.NativeShard.SpatialReads.Payload
