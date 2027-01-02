module

public import SP1Clean.Proofs.Completeness.WriteWitnessInputs
public import SP1Clean.Proofs.Completeness.WriteEffectTables
public import SP1Clean.Proofs.Completeness.WriteAllocationCursorTables
public import SP1Clean.Proofs.Operations.WriteAllocationTickets
public import SP1Clean.Proofs.Completeness.WriteProbeDemand
import ToClean.Air.GuardedLedger

/-! # Paying the physical dispatch-to-allocator tickets of every WRITE -/

public section

open Clean hiding Table

namespace SP1Clean.WriteEffects.Witness
open Circuit Air.Flat Semantics Machine FormalModel.Shard TraceGen WriteAllocation WitnessGeneration

private def gate (r : Dispatch SP1Field) := r.flags.direct + r.flags.hook

/-- Every collector entry issues a ticket precisely when its actual allocation opens.
The entire ticket, including the hook ordinal and returned count, agrees at both ends. -/
theorem collected_queue_ticket {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (readers : Readers)
    {entries : List Entry} (built : native? image source events readers = some entries)
    {e : Entry} (member : e ∈ entries) :
    e.dispatch.flags.direct + e.dispatch.flags.hook = (if e.allocation.isSome then 1 else 0) ∧
      ∀ b, e.allocation = some b → b.opening.ticket = e.dispatch.ticket e.dispatch.flags := by
  obtain ⟨_,same,atPositions,_⟩ := native_inputs run readers
  cases Option.some.inj (same.symm.trans built)
  rw [atPositions] at member
  obtain ⟨⟨event,i⟩,indexed,found⟩ := List.mem_filterMap.mp member
  have present := List.mk_mem_zipIdx_iff_getElem?.mp indexed
  have actual := (native_position_active run readers present).1
  change position image source events readers event i = some e at found
  rw [found] at actual
  cases event with
  | ordinary => contradiction
  | syscall call =>
    have write : call.rawCode = SyscallKind.write.code := of_decide_eq_true actual.symm
    obtain ⟨current,_,cursor,_,length,buffer,other,_,_,_,_,_,emitted,_,dispatch,_,allocation,tickets⟩ :=
      native_position run readers present write
    cases Option.some.inj (emitted.symm.trans found)
    let prior := (events.take i).foldl advanceWriteClock source.clock
    let earlier := WriteStreams.fromEndpoints source.host current.host
    let bytes := WriteObservations.payload buffer call.arg2.toNat length.toNat
    have flag := dispatch_allocation_gate call.arg1 call.arg2 length current.clock prior earlier current.host cursor.1 bytes
    refine ⟨?_,?_⟩
    · rw [dispatch,allocation,Option.isSome_map]
      exact flag
    · intro b used
      rw [allocation,Option.map_eq_some_iff] at used
      obtain ⟨head,selected,rfl⟩ := used
      exact (tickets head selected).ticket

/-- Complete physical ticket sends in dispatch order, with zero weights on inactive rows and nonallocating routes. -/
theorem dispatch_queue_tickets (rows : List (Dispatch SP1Field)) (data : ProverData SP1Field) (fit) :
    (dispatchTable rows data fit).interactionsWith queueEffectChannel.toRaw =
      (guardedRows rows).map fun r => queueEffectChannel.pushedIfValue (ticketGate r) (r.1.ticket r.1.flags) := by
  rw [List.map_eq_flatMap]
  apply Table.ofInputs_ledger dispatchComponent (guardedRows rows) data ((guardedRows_length rows).trans_le fit) (fun _ => trivial)
  exact dispatch_ticket_at

/-- Every physical allocator header consumes its complete guarded ticket. -/
theorem opening_queue_tickets (rows : List (Open SP1Field)) (data : ProverData SP1Field) (fit) :
    (openTable rows data fit).interactionsWith queueEffectChannel.toRaw =
      (guardedRows rows).map fun r => queueEffectChannel.pulledIfValue r.2 r.1.ticket := by
  rw [List.map_eq_flatMap]
  apply Table.ofInputs_ledger openComponent (guardedRows rows) data ((guardedRows_length rows).trans_le fit) (fun _ => trivial)
  exact open_ticket_at

/-- One ticket occurrence per independently padded WRITE dispatch and allocation header. -/
@[expose] def queueTicketSites (entries : List Entry) : Nat :=
  demandHeight (inputs entries).dispatches.length + demandHeight (inputs entries).openings.length

private def ticket (e : Entry) := e.dispatch.ticket e.dispatch.flags
private def sendTicket (e : Entry) := queueEffectChannel.pushedIfValue (gate e.dispatch) (ticket e)
private def receiveTicket (b : BatchRows) := queueEffectChannel.pulledValue b.opening.ticket

private theorem entries_close (entries : List Entry) (msg : Array SP1Field) (checked : ∀ e ∈ entries,
    e.dispatch.flags.direct + e.dispatch.flags.hook = (if e.allocation.isSome then 1 else 0) ∧
    ∀ b, e.allocation = some b → b.opening.ticket = e.dispatch.ticket e.dispatch.flags) :
    balanceOf (entries.map sendTicket) msg + balanceOf ((entries.filterMap Entry.allocation).map receiveTicket) msg = 0 := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨flags,payload⟩ := checked e List.mem_cons_self
    have rest := ih (fun y hy => checked y (List.mem_cons_of_mem _ hy))
    cases alloc : e.allocation with
    | none =>
      have off : gate e.dispatch = 0 := by simpa only [gate,alloc,Option.isSome_none,Bool.false_eq_true,ite_false] using flags
      rw [List.map_cons,List.filterMap_cons,alloc,balanceOf_cons]
      rw [show (sendTicket e).signedMult = 0 from off,ite_self,zero_add]
      exact rest
    | some b =>
      have on : gate e.dispatch = 1 := by simpa only [gate,alloc,Option.isSome_some,ite_true] using flags
      have eq := payload b alloc
      simp only [List.map_cons,List.filterMap_cons,alloc,balanceOf_cons,sendTicket,receiveTicket,on,ticket,eq,
        Channel.pushedIfValue,Channel.pulledValue,Interaction.signedMult]
      split
      · rw [show (1 : SP1Field) + _ + (-1 + _) = _ + _ from add_add_add_comm ..,add_neg_cancel,zero_add]
        exact rest
      · simpa only [zero_add] using rest

/-- The physical ticket rows balance and fit the KoalaBear characteristic on every native
execution. Empty hook replies consume their single open ticket as usual. -/
theorem queue_ticket_funding {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (readers : Readers)
    {entries : List Entry} (built : native? image source events readers = some entries)
    (data : ProverData SP1Field) (hd ho) :
    let xs := (dispatchTable (inputs entries).dispatches data hd).interactionsWith queueEffectChannel.toRaw ++
      (openTable (inputs entries).openings data ho).interactionsWith queueEffectChannel.toRaw
    xs.length = queueTicketSites entries ∧ queueTicketSites entries ≤ 131072 ∧ LogUpBalanced xs := by
  intro xs
  obtain ⟨_,same,_,packets,_⟩ := native_inputs run readers
  cases Option.some.inj (same.symm.trans built)
  have cost := (WriteObservations.packets_cost run.1.2 packets).2.1
  change 264 * (entries.map Entry.packet).length ≤ _ at cost
  rw [List.length_map] at cost
  have ticks := run.2.2.1 .ticks
  rw [run.1.2.resources_ticks] at ticks
  change (events.map ExecutionEvent.duration).sum ≤ 2^24 at ticks
  have dc : (inputs entries).dispatches.length = entries.length := List.length_map ..
  have oc : (inputs entries).openings.length ≤ entries.length :=
    (List.length_map ..).le.trans (List.length_filterMap_le ..)
  have size : queueTicketSites entries ≤ 131072 := by
    have dispatches : (inputs entries).dispatches.length ≤ 2^16 := by omega
    have openings : (inputs entries).openings.length ≤ 2^16 := by omega
    exact Nat.add_le_add (demandHeight_le_pow dispatches) (demandHeight_le_pow openings)
  dsimp only [xs]
  rw [dispatch_queue_tickets,opening_queue_tickets]
  refine ⟨by simp only [List.length_append,List.length_map,guardedRows_length]; rfl,size,?_⟩
  intro msg
  have supply := guarded_emit_sum queueEffectChannel (inputs entries).dispatches gate (fun r => r.ticket r.flags) msg
  have demand := guarded_pull_sum queueEffectChannel (inputs entries).openings Open.ticket msg
  rw [balanceOf_append]
  change balanceOf ((guardedRows (inputs entries).dispatches).map fun r => queueEffectChannel.pushedIfValue (r.2 * gate r.1) (r.1.ticket r.1.flags)) msg + _ = 0
  rw [supply,demand]
  change balanceOf (((entries.map Entry.dispatch).map _) : List (Interaction SP1Field)) msg +
    balanceOf ((((entries.filterMap Entry.allocation).map BatchRows.opening).map Open.ticket).map queueEffectChannel.pulledValue) msg = 0
  simp only [List.map_map]
  change balanceOf (entries.map sendTicket) msg + balanceOf ((entries.filterMap Entry.allocation).map receiveTicket) msg = 0
  exact entries_close entries msg fun e member => collected_queue_ticket run readers built (e := e) member

end SP1Clean.WriteEffects.Witness
