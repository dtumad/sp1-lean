module

public import SP1Clean.Proofs.Completeness.HostControlTables
public import SP1Clean.Proofs.Completeness.HintHostCallLedger
public import SP1Clean.Proofs.Completeness.MixedCommitDeclarations
public import SP1Clean.Proofs.Completeness.WritePacketTables
import SP1ToMathlib.ListChronology
import ToClean.Air.GuardedLedger

/-! # Physical HostCall receipts of the WRITE and commitment tables

The packet table and all sixteen commitment lanes consume each complete message
from the original execution, charging every inactive padding site at its actual height.
-/

public section

open Clean hiding Table

namespace SP1Clean
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WitnessGeneration

namespace WritePacket

/-- The clock, code, arguments and result expected on every chronological WRITE label. -/
@[expose] def selectCall : ExecutionEvent → Option (HostCallChip.Message SP1Field)
  | .ordinary => none
  | .syscall c => if c.rawCode = SyscallKind.write.code then some (eventHostMessage c) else none

/-- The physical packet table consumes the exact genuine WRITE subsequence and one
site per padded packet row, including WRITE calls that return an empty buffer. -/
theorem call_receipts {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} {packets : List WriteObservations.Packet}
    (run : AdmissibleExecution limits SP1Prime image source target events)
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets)
    (data : ProverData SP1Field) (fit : demandHeight ((WriteBuffer.packetRows (p := SP1Prime) events packets).map
      (fun r => fromHeader r.span.header)).length ≤ UInt64.size) :
    let rs := (WriteBuffer.packetRows (p := SP1Prime) events packets).map (fun r => fromHeader r.span.header)
    let ledger := (table rs data fit).interactionsWith HostCallChip.channel.toRaw
    ledger.length = demandHeight packets.length ∧
      ∀ msg, balanceOf ledger msg = balanceOf ((events.filterMap selectCall).map HostCallChip.channel.pulledValue) msg := by
  intro rs ledger
  have projected := WriteBuffer.packetRows_messages (p := SP1Prime) collected (fun r => (fromHeader r.span.header).call)
    eventHostMessage (by
      intro r used c present
      obtain ⟨call,_,frontier,found,_,_,message,_⟩ := packet_input_at run collected used
      cases Option.some.inj (present.symm.trans found)
      exact message.trans (syscallInstruction_eventMessage frontier _))
  have origins : rs.map Inputs.call = events.filterMap selectCall := by
    simp only [rs,List.map_map,Function.comp_def]
    exact projected
  have height : rs.length = packets.length := (List.length_map ..).trans
    ((WriteBuffer.packetRows_length collected).trans (WriteObservations.packets_length collected).symm)
  change ((table rs data fit).interactionsWith HostCallChip.channel.toRaw).length = _ ∧ _
  dsimp only [ledger]
  rw [table_calls]
  refine ⟨by rw [List.length_map,guardedRows_length,height],fun msg => ?_⟩
  rw [guarded_pull_sum HostCallChip.channel rs Inputs.call, origins]

end WritePacket

namespace TraceGen.CommitBanks
open HostCommitChip

private theorem lane_calls (d : Bool) (slot : Fin 8) (rows : List Entry) (data : ProverData SP1Field) (fit) :
    (laneTable d slot rows data fit).interactionsWith HostCallChip.channel.toRaw =
      (guardedRows (lane slot rows)).map (fun r => HostCallChip.channel.pulledIfValue r.2 r.1.call) := by
  rw [List.map_eq_flatMap]
  apply Table.ofInputs_ledger
  intro env
  have law := (HostCallReceivers.commit (p := SP1Prime) d slot).interactions env
  rw [HostCallReceivers.commit_message] at law
  have active : env (HostCallReceivers.commit (p := SP1Prime) d slot).activity = (valueFromOffset RowInput 0 env).2 := by
    rw [← eval_varFromOffset_valueFromOffset RowInput 0 env,← Guarded.eval_activity]
    rfl
  exact active ▸ law

/-- The eight physically padded HostCall receiver lanes in one commitment bank. -/
@[expose] noncomputable def callLedger (d : Bool) (rows : List Entry) (data : ProverData SP1Field)
    (fits : ∀ slot, demandHeight (lane slot rows).length ≤ UInt64.size) : List (Interaction SP1Field) :=
  (List.finRange 8).flatMap fun slot => (laneTable d slot rows data (fits slot)).interactionsWith HostCallChip.channel.toRaw

/-- Lane selection spends every original update once, counting each padded row separately. -/
theorem callLedger_receipts (d : Bool) (rows : List Entry) (data : ProverData SP1Field) (fits) :
    (callLedger d rows data fits).length = declarationSites rows ∧
      ∀ msg, balanceOf (callLedger d rows data fits) msg = balanceOf ((rows.map (fun e => e.2.call)).map HostCallChip.channel.pulledValue) msg := by
  constructor
  · simp only [callLedger, declarationSites, List.length_flatMap,lane_calls,List.length_map,guardedRows_length]
  intro msg
  let inLane (i : Fin 8) := rows.filter (fun e => decide (e.1 = i))
  have live (i : Fin 8) : lane i rows = (inLane i).map Prod.snd := by
    exact lane_eq_filter i rows
  have part := List.flatMap_filter_key_perm (List.finRange 8) rows Prod.fst (by decide) (by simp)
  change ((List.finRange 8).flatMap inLane).Perm rows at part
  have grouped (slots : List (Fin 8)) : balanceOf (slots.flatMap (fun i =>
      (laneTable d i rows data (fits i)).interactionsWith HostCallChip.channel.toRaw)) msg =
      balanceOf ((((slots.flatMap inLane).map (fun e => e.2.call)).map HostCallChip.channel.pulledValue)) msg := by
    induction slots with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.flatMap_cons,List.map_append,balanceOf_append,ih]
      rw [lane_calls,guarded_pull_sum HostCallChip.channel _ Inputs.call,live]
      simp only [List.map_map,Function.comp_def]
  exact (grouped _).trans (balanceOf_perm ((part.map (fun e => e.2.call)).map HostCallChip.channel.pulledValue))

end TraceGen.CommitBanks

namespace TraceGen.MixedSyscallTable

/-- The full admitted syscall sequence partitions into the actual control, queue, commitment
and WRITE receiver groups. Every repeated call contributes its original sign and multiplicity. -/
theorem receiver_partition {policy : HostPolicy} {program : Semantics.GuestProgram} {a b : ExecutionState} {es : List ExecutionEvent}
    (path : ExecutionPath policy program a es b) (msg : Array SP1Field) :
    let spend (xs : List (HostCallChip.Message SP1Field)) := balanceOf (xs.map HostCallChip.channel.pulledValue) msg
    spend (es.filterMap eventCall?) =
      spend ((ControlHandlers.calls .halt es).map eventHostMessage) +
      spend ((ControlHandlers.calls .noop es).map eventHostMessage) +
      spend (es.filterMap HintHandlers.selectCall) +
      spend ((CommitBanks.calls false es).map eventHostMessage) +
      spend ((CommitBanks.calls true es).map eventHostMessage) +
      spend (es.filterMap WritePacket.selectCall) := by
  intro spend
  let : DecidableEq SP1Field := FiniteField.instDecidableEq
  have add (m : HostCallChip.Message SP1Field) (xs : List (HostCallChip.Message SP1Field)) :
      spend (m :: xs) = (if (HostCallChip.channel.pulledValue m).msg = msg then (HostCallChip.channel.pulledValue m).signedMult else 0) + spend xs := by
    exact balanceOf_cons (i := HostCallChip.channel.pulledValue m) (is := xs.map HostCallChip.channel.pulledValue) (msg := msg)
  induction path with
  | nil => simp [spend,ControlHandlers.calls,CommitBanks.calls,balanceOf]
  | @cons s mid t e es step tail ih =>
    cases step with
    | ordinary => exact ih
    | syscall success =>
      obtain ⟨pc,execution,_,_,_,_,_,eventEq⟩ := HostState.step_observations success
      have code : (execution.toEvent s.clock pc).rawCode = execution.kind.code := rfl
      rw [eventEq]
      cases k : execution.kind <;>
        simp +decide [ControlHandlers.calls,ControlHandlers.Bucket.accepts,CommitBanks.calls,CommitBanks.select,
          eventCall?,HintHandlers.selectCall,WritePacket.selectCall,code,k,bankKind,SyscallKind.code,add] at ih ⊢ <;>
        rw [ih] <;> abel

end TraceGen.MixedSyscallTable
end SP1Clean
