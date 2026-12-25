module

public import SP1Clean.Proofs.Completeness.MixedSyscallHandoff
public import SP1Clean.Proofs.Completeness.MixedSyscallTable
import ToClean.Air.MessageFilter

/-! # The physical HostCall producer on an admitted mixed execution

Every ECALL emits its original six-field payload in tape order. The full physical
ledger also includes one disabled site per scheduler padding row.
-/

public section

open Clean

namespace SP1Clean.TraceGen.MixedSyscallTable
open Circuit Air.Flat Machine Semantics FormalModel.Shard Soundness WitnessGeneration

/-- The instruction-to-handler observation at one mixed event. -/
@[expose] def eventCall? : ExecutionEvent → Option (HostCallChip.Message SP1Field)
  | .ordinary => none
  | .syscall c => some (eventHostMessage c)

variable {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} {compiled : List MixedCompiledRow}
    (run : AdmissibleExecution limits SP1Prime image source target events)
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some compiled)

include run routed

/-- Reading the full messages from the routed instruction inputs gives the chronological tape subsequence. -/
theorem host_messages :
    ((compiled.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).map HostCallChip.message) =
      events.filterMap eventCall? := by
  obtain ⟨_, same, size⟩ := admissibleExecution_routeMixedRows run
  cases Option.some.inj (routed.symm.trans same)
  let message? (r : MixedCompiledRow) := (r.syscallInput? (p := SP1Prime)).map HostCallChip.message
  have atCut {i : Nat} {event : ExecutionEvent} {entry : MixedCompiledRow}
      (ev : events[i]? = some event) (row : compiled[i]? = some entry) : message? entry = eventCall? event := by
    obtain ⟨_, _, _, _, _, found⟩ := routeMixedRows?_at routed ev
    cases event with
    | ordinary =>
      obtain ⟨_, _, _, _, atRow⟩ := found
      cases Option.some.inj (row.symm.trans atRow)
      rfl
    | syscall c =>
      cases Option.some.inj (row.symm.trans found)
      exact congrArg some (syscallInstruction_eventMessage _ _)
  have same : compiled.map message? = events.map eventCall? := by
    apply List.ext_getElem
    · simpa using size
    intro i hl hr
    simp only [List.getElem_map]
    exact atCut (List.getElem?_eq_getElem (i := i) (by simpa using hr)) (List.getElem?_eq_getElem (by simpa using hl))
  have projected := congrArg (List.filterMap id) same
  simpa only [List.map_filterMap, List.filterMap_map, Function.id_comp, message?, Function.comp_def, id_eq] using projected

/-- The true active rows recover all six fields in event order at any evaluation data. -/
theorem table_calls (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    HostCallLedger.calls (table compiled data hint fit) evaluation = events.filterMap eventCall? := by
  rw [HostCallLedger.calls, ← host_messages run routed, ← active compiled data evaluation hint fit, List.map_map]
  rfl

/-- Every physical ECALL row emits its actual full HostCall, retaining the zero-weight padding suffix. -/
theorem host_ledger (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    (table compiled data hint fit).interactionsWith HostCallChip.channel.toRaw =
      (events.filterMap eventCall?).map HostCallChip.channel.pushedValue ++
        List.replicate (demandPadding (events.filterMap eventCall?).length)
          (HostCallChip.channel.pushedIfValue 0 (HostCallChip.message padding)) := by
  have physical := HostCallLedger.table_values (table compiled data hint fit) data rfl
  let push (r : SyscallInstrsChip.Inputs SP1Field) := HostCallChip.channel.pushedIfValue r.is_real (HostCallChip.message r)
  have ledger : (table compiled data hint fit).interactionsWith HostCallChip.channel.toRaw =
      (inputs compiled).map push := by
    rw [← all_inputs compiled data data hint fit, List.map_map, physical, List.map_map]
    rfl
  have live := host_messages run routed
  rw [← live, ledger, inputs, WitnessGeneration.demandRows_map, List.length_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r seen
  obtain ⟨entry, _, h⟩ := List.mem_filterMap.mp seen
  cases entry with
  | ordinary => contradiction
  | syscall f c call => cases h; rfl

/-- The released ECALL table charges the rounded count of all calls, and only its
chronological enabled pushes contribute to the field sum. -/
theorem host_receipts (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    let ledger := (table compiled data hint fit).interactionsWith HostCallChip.channel.toRaw
    ledger.length = demandHeight (events.filterMap eventCall?).length ∧
      ∀ msg, balanceOf ledger msg = balanceOf ((events.filterMap eventCall?).map HostCallChip.channel.pushedValue) msg := by
  intro ledger
  dsimp only [ledger]
  rw [host_ledger run routed]
  refine ⟨by rw [List.length_append,List.length_map,List.length_replicate,add_demandPadding],fun msg => ?_⟩
  rw [balanceOf_append]
  suffices zero : ∀ n, balanceOf (List.replicate n (HostCallChip.channel.pushedIfValue (0 : SP1Field) (HostCallChip.message padding))) msg = 0 by
    rw [zero,add_zero]
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,balanceOf_cons,ih]
    simp [Channel.pushedIfValue,Interaction.signedMult]
    exact ite_self 0

end SP1Clean.TraceGen.MixedSyscallTable
