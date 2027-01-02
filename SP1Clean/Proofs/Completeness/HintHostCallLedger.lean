module

public import SP1Clean.Proofs.Completeness.HintHandlerLedger
public import SP1Clean.Proofs.Completeness.MixedHostCallReceipts
import ToClean.Air.GuardedLedger

/-! # HostCall receipts of the generated HINT handlers

Each HINT_READ and HINT_LEN consumes precisely the six-field message emitted by
the corresponding ECALL. Empty and nonempty queues select different HINT_LEN
tables without changing the message or its chronology.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.HintHandlers
open Circuit Air.Flat Machine Semantics FormalModel.Shard Soundness HintQueue WitnessGeneration

/-- The complete original host message carried by either kind of HINT handler. -/
@[expose] def Row.call : Row → HostCallChip.Message SP1Field
  | .read row => row.call
  | .length _ row => row.call

/-- The CPU messages dispatched to the three real HINT receiver tables. -/
@[expose] def selectCall : ExecutionEvent → Option (HostCallChip.Message SP1Field)
  | .ordinary => none
  | .syscall c => if c.rawCode = SyscallKind.hintRead.code ∨ c.rawCode = SyscallKind.hintLength.code
    then some (eventHostMessage c) else none

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)

section
include run

private theorem at_call {cut : Nat} {e : ExecutionEvent} (present : events[cut]? = some e) :
    (at? image source events cut).map Row.call = selectCall e := by
  cases e with
  | ordinary => simp [at?,present,selectCall]
  | syscall call =>
    obtain ⟨reached,cursor,_,path,stored,_⟩ := admissibleExecution_hintInventory run cut
    obtain ⟨current,_,_,trajectory,_,step,_⟩ := admissibleExecution_syscall_from_prefix run present
    obtain rfl : reached = current := Option.some.inj (path.replay.symm.trans trajectory)
    cases step with
    | syscall success =>
      obtain ⟨pc,execution,_,_,executed,_,_,eventEq⟩ := HostState.step_observations success
      have message : eventHostMessage (p := SP1Prime) call = HostControl.message call.clock execution := by
        rw [eventEq]; rfl
      simp only [at?,fromCall?,present,trajectory,executed,stored,Option.bind_eq_bind,Option.bind_some,selectCall,message]
      by_cases read : call.rawCode = SyscallKind.hintRead.code
      · simp [read,Row.call,HostHintReadChip.populate]
      · have different : SyscallKind.hintLength.code ≠ SyscallKind.hintRead.code := by decide
        by_cases length : call.rawCode = SyscallKind.hintLength.code <;>
          simp [read,length,different,Row.call,HostHintLengthChip.populate]

/-- The full chronological HINT header payloads agree with the original mixed tape at every cut. -/
theorem history_calls : (history image source events).map Row.call = events.filterMap selectCall := by
  rw [history,List.map_filterMap]
  calc
    _ = (List.finRange events.length).filterMap (fun i => selectCall events[i.val]) := by
      apply List.filterMap_congr rfl
      intro i _
      exact at_call run (List.getElem?_eq_getElem i.isLt)
    _ = _ := by
      conv_rhs => rw [← List.map_getElem_finRange events]
      rw [List.filterMap_map]
      rfl

end

variable (data : ProverData SP1Field)

/-- One full HostCall pull is present on every HINT_READ row, with its actual guard. -/
theorem readTable_calls :
    (readTable run data).interactionsWith HostCallChip.channel.toRaw =
      (guardedRows (F := SP1Field) (readRows (history image source events))).map
        (fun r => HostCallChip.channel.pulledIfValue r.2 r.1.call) :=
  readTable_sites run data HostCallChip.channel _ HostHintReadHandoff.handler_values

/-- Both HINT_LEN components register one full guarded HostCall pull on every physical row. -/
theorem lengthTable_calls (empty : Bool) :
    (lengthTable run empty data).interactionsWith HostCallChip.channel.toRaw =
      (guardedRows (F := SP1Field) (lengthRows empty (history image source events))).map
        (fun r => HostCallChip.channel.pulledIfValue r.2 r.1.call) := by
  rw [List.map_eq_flatMap]
  apply Table.ofInputs_ledger
  case bound =>
    have height := (tables_heights run data).2.2.1 empty
    exact (guardedRows_length _).trans_le ((height.1.symm.le.trans height.2).trans (by decide))
  case demand => intro _; trivial
  intro env
  have law := (HostCallReceivers.hintLength (p := SP1Prime) empty).interactions env
  rw [HostCallReceivers.hintLength_message] at law
  have activity : env (HostCallReceivers.hintLength (p := SP1Prime) empty).activity =
      (valueFromOffset HostHintLengthChip.RowInput 0 env).2 := by
    rw [← eval_varFromOffset_valueFromOffset HostHintLengthChip.RowInput 0 env, ← Guarded.eval_activity]
    rfl
  exact activity ▸ law

private theorem call_partition (rows : List Row) :
    ((readRows rows).map (·.call) ++ (lengthRows false rows).map (·.call) ++
      (lengthRows true rows).map (·.call)).Perm (rows.map Row.call) := by
  induction rows with
  | nil => exact .nil
  | cons row rows ih =>
    cases row with
    | read r =>
      simpa [readRows, lengthRows, List.filterMap_cons, Row.read?, Row.call] using ih.cons r.call
    | length empty r =>
      cases empty
      · simpa [readRows, lengthRows, List.filterMap_cons, Row.read?, Row.call, List.append_assoc] using
          (List.perm_middle.append_right ((lengthRows true rows).map (·.call))).trans (ih.cons r.call)
      · simpa [readRows, lengthRows, List.filterMap_cons, Row.read?, Row.call] using
          List.perm_middle.trans (ih.cons r.call)

/-- Raw HostCall ledger on the three real HINT receivers in their installed order. -/
@[expose] noncomputable def callLedger : List (Interaction SP1Field) :=
  (readTable run data).interactionsWith HostCallChip.channel.toRaw ++
  (lengthTable run false data).interactionsWith HostCallChip.channel.toRaw ++
  (lengthTable run true data).interactionsWith HostCallChip.channel.toRaw

/-- HINT_READ and both HINT_LEN receivers spend exactly the genuine HINT events. Their
physical ledger charges one occurrence per actual padded row, including every disabled pull. -/
theorem callLedger_receipts :
    (∀ msg, balanceOf (callLedger run data) msg =
      balanceOf ((events.filterMap selectCall).map HostCallChip.channel.pulledValue) msg) ∧
    (callLedger run data).length = (readTable run data).length + (lengthTable run false data).length +
      (lengthTable run true data).length ∧
    (callLedger run data).length ≤ 3 * 2^16 := by
  obtain ⟨read, fit, lengths, _⟩ := tables_heights run data
  have counts : (callLedger run data).length = (readTable run data).length + (lengthTable run false data).length +
      (lengthTable run true data).length := by
    simp only [callLedger, readTable_calls, lengthTable_calls, List.length_append, List.length_map,
      guardedRows_length, read, (lengths false).1, (lengths true).1]
  refine ⟨fun msg => ?_,counts,?_⟩
  · simp only [callLedger, readTable_calls, lengthTable_calls, balanceOf_append,
      guarded_pull_sum HostCallChip.channel _ HostHintReadChip.Inputs.call,
      guarded_pull_sum HostCallChip.channel _ HostHintLengthChip.Inputs.call]
    rw [← balanceOf_append, ← List.map_append, ← balanceOf_append, ← List.map_append, ← history_calls run]
    exact balanceOf_perm ((call_partition _).map HostCallChip.channel.pulledValue)
  · rw [counts]
    have := (lengths false).2
    have := (lengths true).2
    omega

/-- Decode the ECALL's entire code word to dispatch the full six-field message to HINT. -/
@[expose] def acceptsCall (m : HostCallChip.Message SP1Field) : Bool :=
  decide (m.code.toBitVec64 = SyscallKind.hintRead.code ∨ m.code.toBitVec64 = SyscallKind.hintLength.code)

private theorem selected_calls (events : List ExecutionEvent) :
    (events.filterMap MixedSyscallTable.eventCall?).filter acceptsCall = events.filterMap selectCall := by
  induction events with
  | nil => rfl
  | cons event events ih =>
    cases event with
    | ordinary => exact ih
    | syscall c =>
      simp only [List.filterMap_cons, MixedSyscallTable.eventCall?,selectCall,List.filter_cons,
        acceptsCall,eventHostMessage,Word.toBitVec64_ofBitVec64]
      split <;> simp_all

/-- The three real HINT tables consume exactly their share of the actual ECALL pushes.
The raw receiver ledger includes all disabled physical rows. -/
theorem host_handoff {compiled : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some compiled)
    (evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    let cpu := MixedSyscallTable.table compiled data hint fit
    let pushes := ((HostCallLedger.calls cpu evaluation).filter acceptsCall).map HostCallChip.channel.pushedValue
    LogUpBalanced (pushes ++ callLedger run data) ∧ (pushes ++ callLedger run data).length ≤ 4 * 2^16 := by
  dsimp only
  rw [MixedSyscallTable.table_calls run routed, selected_calls]
  obtain ⟨spent, _, bound⟩ := callLedger_receipts run data
  constructor
  · intro msg
    rw [balanceOf_append,spent,← balanceOf_append]
    exact HostCallChip.channel.logUp_unit_of_perm (.refl (events.filterMap selectCall)) msg
  · rw [List.length_append,List.length_map,← history_calls run,List.length_map]
    have := history_bound run
    omega

end SP1Clean.TraceGen.HintHandlers
