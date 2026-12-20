module

public import SP1Clean.Proofs.Completeness.WriteBlockRequests
public import SP1Clean.Proofs.Completeness.PacketPlacementWalk
import Mathlib.Tactic.IntervalCases
public import SP1Clean.Native.Operations.WriteSliceSource
import SP1Clean.Proofs.Completeness.WriteStreamExecution

/-! # All grouped guest-word placements of a chronological WRITE collection

The collected dispatcher supplies the stream offset, hook ordinal and fresh private pointer.
The verifier's endpoint supplies public bytes. Every original guest read yields one complete
physical group, even when the descriptor is ignored or the occupied byte window is empty.
-/

public section

open Clean

namespace SP1Clean.WriteEffects.Witness
open Circuit Air.Flat Semantics Machine FormalModel.Shard TraceGen WriteAllocation

private def selectedOwner (route : WriteRoute) (dispatch : Dispatch SP1Field) : fields 3 SP1Field :=
  match route with
  | .hint => dispatch.pointer
  | .hook _ => dispatch.baseCounter
  | _ => 0

private def fromPacket (full : WriteStreams) (d : Dispatch SP1Field) (packet : WriteObservations.Packet) : List (Group SP1Field) :=
  let h := d.request.header
  let route := WriteRoute.ofDescriptor h.descriptor.toBitVec64
  let address := h.address.toBitVec64.toNat
  let bytes := WriteObservations.payload packet.2 address packet.1.toNat
  let key := destinationKey route (Address.toNat d.baseCounter)
  packetGroups (Address.toNat h.clock) address packet.1.toNat (effectSink route : SP1Field) (selectedOwner route d)
    packet.2 (Address.toNat d.basePosition) ((key.bind (StreamKey.contents full)).getD bytes)

/-- All guest groups other than private direct hints. An ignored packet still retains the
positions of all its aligned reads. -/
def Entry.publicGroups (full : WriteStreams) (e : Entry) : List (Group SP1Field) :=
  if e.dispatch.flags.direct = 1 then [] else fromPacket full e.dispatch e.packet

/-- The single chronological table uses either the direct or public route for each entry.
Every guest group retains the original event/word order. -/
@[expose] def Entry.placementGroups (full : WriteStreams) (e : Entry) : List (Group SP1Field) :=
  e.directGroups ++ e.publicGroups full

private theorem packet_owner (route : WriteRoute) (d : Dispatch SP1Field) (earlier : WriteStreams) (store : HintQueue.Store)
    (ptr : d.pointer = Address.ofNat (store.size+1)) (base : d.baseCounter = Address.ofNat (previousCount route earlier)) :
    selectedOwner route d = Address.ofNat (destinationOwner route earlier store) := by
  cases route <;> first | exact ptr | exact base | exact Address.ofNat_zero.symm

private theorem packet_eq {fd address len : BitVec 64} {clk prev : Nat} {earlier full : WriteStreams}
    {host : HostState} {store : HintQueue.Store} {buf : List (BitVec 64)}
    (time : clk < 2^48) (fits : streamCost earlier < 2^48) :
    let route := WriteRoute.ofDescriptor fd
    fromPacket full (dispatchRow fd address len clk prev earlier host store) (len,buf) =
      packetGroups clk address.toNat len.toNat (effectSink route : SP1Field) (Address.ofNat (destinationOwner route earlier store))
        buf (destinationOffset route earlier) (destinationBytes route earlier full (WriteObservations.payload buf address.toNat len.toNat)) := by
  let d := dispatchRow fd address len clk prev earlier host store
  let route := WriteRoute.ofDescriptor fd
  have addressDecoded : d.request.header.address.toBitVec64 = address := Word.toBitVec64_ofBitVec64 _
  have fdDecoded : d.request.header.descriptor.toBitVec64 = fd := Word.toBitVec64_ofBitVec64 _
  have clockDecoded : Address.toNat d.request.header.clock = clk := Address.toNat_ofNat _ time
  have hooks := count_hooks_le earlier.hooks
  unfold streamCost at fits
  have countFits : previousCount route earlier < 2^48 := by cases route <;> simp [previousCount,destinationOffset] <;> omega
  have offsetFits : destinationOffset route earlier < 2^48 := by cases route <;> simp [destinationOffset] <;> omega
  have count : Address.toNat d.baseCounter = previousCount route earlier := Address.toNat_ofNat _ countFits
  have offset : Address.toNat d.basePosition = destinationOffset route earlier := Address.toNat_ofNat _ offsetFits
  have ownerEq := packet_owner route d earlier store rfl rfl
  have keyEq : destinationKey route (previousCount route earlier) = destinationKey route earlier.hooks.length := by cases route <;> rfl
  change fromPacket full d (len,buf) = packetGroups clk address.toNat len.toNat (effectSink route : SP1Field)
    (Address.ofNat (destinationOwner route earlier store)) buf (destinationOffset route earlier)
    (destinationBytes route earlier full (WriteObservations.payload buf address.toNat len.toNat))
  simp only [fromPacket,addressDecoded,fdDecoded,clockDecoded,count,offset]
  change packetGroups _ _ _ _ (selectedOwner route d) _ _ ((destinationKey route (previousCount route earlier)).bind _ |>.getD _) = _
  rw [ownerEq,keyEq]
  rfl

private theorem paid_prefix {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {i : Nat} {current : ExecutionState} (reached : executionTrajectory (policy SP1Prime image) image.program source.realize events i = some current) :
    streamCost (.fromEndpoints source.host current.host) < 2^48 := by
  obtain ⟨same,left,right⟩ := run.1.2.split i
  cases Option.some.inj (reached.symm.trans left.replay)
  have bound := admissible_streamCost run
  have split := ((execution_streams left).append (execution_streams right)).unique
  change WriteStreams.fromEndpoints source.host target.host = (WriteStreams.fromEndpoints source.host current.host).append (WriteStreams.fromEndpoints current.host target.host) at split
  rw [split] at bound
  simp only [streamCost,WriteStreams.append,List.length_append,List.map_append,List.sum_append] at bound ⊢
  omega

private theorem ignored_silent {clk addr len : Nat} {owner : fields 3 SP1Field} {buf : List (BitVec 64)} {start : Nat} {dest : Bytes}
    {g : Group SP1Field} (member : g ∈ packetGroups clk addr len 0 owner buf start dest) : directRequests g = [] := by
  obtain ⟨⟨w,i⟩,_,rfl⟩ := List.mem_map.mp member
  simp [directRequests,Group.leftGate,Group.rightGate,Group.populate]

/-- Every public/ignored placement is a valid physical group for the actual guest byte
window. Each nonzero block demand in it is an eligible original row of the fixed block source. -/
theorem native_public_groups {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (readers : Readers)
    {entries : List Entry} (collected : native? image source events readers = some entries) :
    let full := WriteStreams.fromEndpoints source.host target.host
    ∀ g ∈ entries.flatMap (Entry.publicGroups full), (g.Valid ∧ g.HonestCoordinates) ∧
      ∀ b ∈ directRequests g, (blockTable full).Spec b := by
  intro full g member
  obtain ⟨entry,inTape,group⟩ := List.mem_flatMap.mp member
  obtain ⟨actual,built,ordered,_⟩ := native_inputs run readers
  cases Option.some.inj (collected.symm.trans built)
  rw [ordered] at inTape
  obtain ⟨⟨e,i⟩,indexed,emitted⟩ := List.mem_filterMap.mp inTape
  change position image source events readers e i = some entry at emitted
  have present := List.mk_mem_zipIdx_iff_getElem?.mp indexed
  have real := (native_position_active run readers present).1
  rw [emitted] at real
  cases e with
  | ordinary => contradiction
  | syscall call =>
    have write : call.rawCode = SyscallKind.write.code := of_decide_eq_true real.symm
    obtain ⟨current,_,cursor,_,len,buf,_,reached,_,stored,_,read,occurs,packet,dispatch,_⟩ := native_position run readers present write
    cases Option.some.inj (emitted.symm.trans occurs)
    obtain ⟨_,_,_,_,atCurrent,observed,atStore,_,_,_,localOK,covered⟩ := native_destination_groups run present write
    cases Option.some.inj (reached.symm.trans atCurrent)
    cases Option.some.inj (read.symm.trans observed)
    cases Option.some.inj (stored.symm.trans atStore)
    unfold Entry.publicGroups at group
    split at group
    next => contradiction
    next no =>
      rw [packet,dispatch] at group
      rw [dispatch] at no
      have endTime := run.1.2.clock_at present reached
      have bounded := run.2.2.2.2.2.1
      change current.clock + 264 ≤ target.clock at endTime
      change target.clock < 2^48 at bounded
      rw [packet_eq (by omega) (paid_prefix run reached)] at group
      refine ⟨localOK g group,?_⟩
      intro b requested
      let route := WriteRoute.ofDescriptor call.arg1
      let earlier := WriteStreams.fromEndpoints source.host current.host
      by_cases key : (destinationKey route earlier.hooks.length).isSome
      · obtain ⟨k,has⟩ := Option.isSome_iff_exists.mp key
        have lookup := covered k has g group
        rcases List.mem_append.mp requested with left | right
        · split at left
          next on => exact (List.mem_singleton.mp left) ▸ ((blockTable full).contains_iff _).mp (lookup false on)
          next => contradiction
        · split at right
          next on => exact (List.mem_singleton.mp right) ▸ ((blockTable full).contains_iff _).mp (lookup true on)
          next => contradiction
      · have ignored : route = .ignored := by
          cases tag : WriteRoute.ofDescriptor call.arg1 <;> simp [route,tag,destinationKey,dispatchRow,dispatchColumns,routeFlags] at no key ⊢
        have zero : (effectSink route : SP1Field) = 0 := by rw [ignored]; rfl
        change g ∈ packetGroups _ _ _ (effectSink route : SP1Field) _ _ _ _ at group
        rw [zero] at group
        rw [ignored_silent group] at requested
        contradiction

private theorem placementGroups_of_dispatch {fd address len : BitVec 64} {clk prev : Nat} {earlier full : WriteStreams}
    {host : HostState} {store : HintQueue.Store} {buf : List (BitVec 64)} {entry : Entry}
    (dispatch : entry.dispatch = dispatchRow fd address len clk prev earlier host store) (packet : entry.packet = (len,buf))
    (time : clk < 2^48) (fits : streamCost earlier < 2^48) :
    let route := WriteRoute.ofDescriptor fd
    entry.placementGroups full =
      packetGroups clk address.toNat len.toNat (effectSink route : SP1Field) (Address.ofNat (destinationOwner route earlier store))
        buf (destinationOffset route earlier) (destinationBytes route earlier full (WriteObservations.payload buf address.toNat len.toNat)) := by
  let d := dispatchRow fd address len clk prev earlier host store
  intro route
  rw [Entry.placementGroups,Entry.directGroups,Entry.publicGroups,dispatch,packet]
  by_cases direct : d.flags.direct = 1
  · rw [ite_eq_left direct,ite_eq_left direct,List.append_nil]
    have hint : route = .hint := by
      cases tag : WriteRoute.ofDescriptor fd <;> simp [d,route,dispatchRow,dispatchColumns,tag,routeFlags] at direct ⊢
    change packetGroups (Address.toNat d.request.header.clock) d.request.header.address.toBitVec64.toNat len.toNat 14
      d.pointer buf 0 (WriteObservations.payload buf d.request.header.address.toBitVec64.toNat len.toNat) = _
    have clkEq : Address.toNat d.request.header.clock = clk := Address.toNat_ofNat _ time
    have addrEq : d.request.header.address.toBitVec64 = address := Word.toBitVec64_ofBitVec64 _
    rw [clkEq,addrEq,hint]
    rfl
  · rw [ite_eq_right direct,ite_eq_right direct,List.nil_append]
    exact packet_eq time fits

private theorem owner_inactive {K : Type} [Field K] (d : Dispatch K) (g : DispatchFlags K)
    (direct : g.direct = 0) (hook : g.hook = 0) : d.owner g = #v[0,0,0] := by
  simp only [Dispatch.owner,direct,hook,zero_mul,add_zero,threeLimbs]

private theorem owner_direct {K : Type} [Field K] (d : Dispatch K) (g : DispatchFlags K)
    (direct : g.direct = 1) (hook : g.hook = 0) : d.owner g = d.pointer := by
  simp only [Dispatch.owner,direct,hook,one_mul,zero_mul,add_zero,threeLimbs]
  ext i h
  interval_cases i <;> rfl

private theorem owner_hook {K : Type} [Field K] (d : Dispatch K) (g : DispatchFlags K)
    (direct : g.direct = 0) (hook : g.hook = 1) : d.owner g = d.previous.replies := by
  simp only [Dispatch.owner,direct,hook,zero_mul,one_mul,zero_add,threeLimbs]
  ext i h
  interval_cases i <;> rfl

private theorem dispatch_destination (route : WriteRoute) (d : Dispatch SP1Field) (earlier : WriteStreams) (store : HintQueue.Store)
    (flags : d.flags = routeFlags route) (ptr : d.pointer = Address.ofNat (store.size+1))
    (replies : d.previous.replies = Address.ofNat earlier.hooks.length) :
    d.flags.sink = (effectSink route : SP1Field) ∧ d.owner d.flags = Address.ofNat (destinationOwner route earlier store) := by
  rw [flags]
  constructor
  · cases route <;> first | rfl | change (routeFlags (.hook 0)).sink = (3 : SP1Field); decide +kernel
  · have empty : (#v[0,0,0] : fields 3 SP1Field) = Address.ofNat 0 := by decide +kernel
    cases route
    case hint => exact (owner_direct d _ rfl (by decide +kernel)).trans ptr
    case hook fd =>
      have active : (routeFlags (.hook 0)).hook = 1 := by decide +kernel
      exact (owner_hook d _ rfl active).trans replies
    all_goals exact (owner_inactive d _ rfl (by decide +kernel)).trans empty

private theorem dispatch_positions {fd address len : BitVec 64} {clk prev : Nat} {earlier : WriteStreams}
    {host : HostState} {store : HintQueue.Store} (ok : (dispatchRow fd address len clk prev earlier host store).Valid) :
    let d := dispatchRow fd address len clk prev earlier host store
    let route := WriteRoute.ofDescriptor fd
    let point := placementAt clk (effectSink route : SP1Field) (Address.ofNat (destinationOwner route earlier store))
      address.toNat (destinationOffset route earlier)
    d.start d.flags = point 0 ∧ d.finish d.flags = point len.toNat := by
  intro d route point
  have pos : d.outputPosition d.flags = Address.ofNat (destinationOffset route earlier) := ok.2.2.2.1.symm
  have selected := dispatch_destination route d earlier store rfl rfl rfl
  simp only [Dispatch.start,Dispatch.finish,selected.1,selected.2,pos,point,placementAt,Nat.add_zero]
  exact ⟨rfl,rfl⟩

/-- The actual positive windows of a chronological WRITE form a complete walk between
its dispatcher's two placement tickets, for every descriptor and every byte length. -/
theorem native_entry_placement_walk {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {readers : Readers}
    {entries : List Entry} (collected : native? image source events readers = some entries) {entry : Entry} (member : entry ∈ entries) :
    let d := entry.dispatch
    let groups := entry.placementGroups (.fromEndpoints source.host target.host)
    Multiset.Walk.IsWalk (fun g : Group SP1Field => (g.previous,g.next)) (d.start d.flags) (d.finish d.flags)
      (groups.filter (fun g => decide (g.plan.nonempty = 1))) := by
  intro d groups
  obtain ⟨actual,built,ordered,_⟩ := native_inputs run readers
  cases Option.some.inj (collected.symm.trans built)
  rw [ordered] at member
  obtain ⟨⟨e,i⟩,indexed,emitted⟩ := List.mem_filterMap.mp member
  change position image source events readers e i = some entry at emitted
  have present := List.mk_mem_zipIdx_iff_getElem?.mp indexed
  have real := (native_position_active run readers present).1
  rw [emitted] at real
  cases e with
  | ordinary => contradiction
  | syscall call =>
    have write : call.rawCode = SyscallKind.write.code := of_decide_eq_true real.symm
    obtain ⟨current,_,cursor,_,len,buf,_,reached,_,_,_,read,occurs,packet,dispatch,valid,_⟩ := native_position run readers present write
    cases Option.some.inj (emitted.symm.trans occurs)
    obtain ⟨_,_,lower,upper,count,_⟩ := WriteObservations.read?_eq_some_iff.mp read
    have endTime := run.1.2.clock_at present reached
    have bounded := run.2.2.2.2.2.1
    change current.clock + 264 ≤ target.clock at endTime
    change target.clock < 2^48 at bounded
    have generated := placementGroups_of_dispatch (full := WriteStreams.fromEndpoints source.host target.host)
      dispatch packet (by omega) (paid_prefix run reached)
    have ends := dispatch_positions (dispatch ▸ valid)
    change Multiset.Walk.IsWalk _ (entry.dispatch.start entry.dispatch.flags) (entry.dispatch.finish entry.dispatch.flags) _
    rw [show groups = _ from generated,dispatch,ends.1,ends.2]
    exact packetGroups_walk _ _ _ _ _ buf _ _ (by omega) upper count

/-- Occurrence-by-occurrence, groups receive the same clock, raw guest address and eight
decoded bytes as the physical word decoder for the collected packet. -/
theorem Entry.placementGroups_octets (full : WriteStreams) (e : Entry) :
    let header := e.dispatch.request.header
    (e.placementGroups full).map Group.octets =
      (effectRows (p := SP1Prime) (Address.toNat header.clock) header.descriptor.toBitVec64 header.address.toBitVec64
        e.packet.1 e.packet.2).2.map WordRow.octets := by
  unfold Entry.placementGroups Entry.directGroups Entry.publicGroups
  by_cases direct : e.dispatch.flags.direct = 1
  · simp only [ite_eq_left direct,List.append_nil]
    exact packetGroups_octets ..
  · simp only [ite_eq_right direct,List.nil_append,fromPacket]
    exact packetGroups_octets ..

/-- Each original WRITE guest word yields exactly one row in the single chronological group table. -/
theorem placementGroups_length (full : WriteStreams) (entries : List Entry) :
    (entries.flatMap (Entry.placementGroups full)).length = WriteObservations.wordProbes (inputs entries).packets := by
  change _ = WriteObservations.wordProbes (entries.map Entry.packet)
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,WriteObservations.wordProbes,List.sum_cons] at *
    rw [ih]
    congr 1
    unfold Entry.placementGroups Entry.directGroups Entry.publicGroups
    by_cases yes : entry.dispatch.flags.direct = 1 <;> simp [yes,fromPacket,packetGroups_length]

private theorem packet_plans (clk address length : Nat) (sink : SP1Field) (owner : fields 3 SP1Field) (buf : List (BitVec 64))
    (start : Nat) (destination : Bytes) {g : Group SP1Field} (member : g ∈ packetGroups clk address length sink owner buf start destination) :
    (planTable (p := SP1Prime)).Spec g.plan := by
  obtain ⟨⟨w,i⟩,_,rfl⟩ := List.mem_map.mp member
  let word := address / 8 + i
  have bounds := window_spec address length word
  apply (slicePlans_iff _).mpr
  exact ⟨_,_,_,bounds.1,bounds.2.1,Nat.mod_lt _ (by decide : 0 < 8),rfl⟩

/-- Every actual placement, including an empty selected interval, uses one of the fixed
verifier windows. The ordered packet determines the guest range and destination offset. -/
theorem Entry.placement_plan (e : Entry) (full : WriteStreams) {g : Group SP1Field} (member : g ∈ e.placementGroups full) :
    (planTable (p := SP1Prime)).Spec g.plan := by
  unfold Entry.placementGroups Entry.directGroups Entry.publicGroups at member
  by_cases direct : e.dispatch.flags.direct = 1 <;> simp only [direct,ite_true,ite_false,List.nil_append,List.append_nil] at member
  all_goals exact packet_plans _ _ _ _ _ _ _ _ member

end SP1Clean.WriteEffects.Witness
