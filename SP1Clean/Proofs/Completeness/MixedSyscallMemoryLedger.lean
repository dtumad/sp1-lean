module

public import SP1Clean.Proofs.Completeness.MixedSyscallTable
public import SP1Clean.Proofs.Completeness.MixedMemorySyscall
import SP1Clean.Soundness.HostCallProjection
public import SP1Clean.Soundness.SystemMemoryRows

/-! # Complete Memory ledgers of the generated ECALL instruction table

The host-call wrapper retains the released three pulls and three pushes.
Padding remains in the physical ledger. Each real ECALL consumes and replaces the
three register records scheduled on its own execution cut.
-/

public section

namespace SP1Clean.TraceGen.MixedMemoryHistory

open Circuit Air.Flat Channels Semantics Soundness Machine FormalModel.Shard

/-- Every allocated ECALL has the released active phase and its actual incoming execution clock. -/
theorem syscall_clock {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (ResourceLimits.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    {f : AccessFrontier} {base : ℕ} {call : CoreSyscallEvent} (used : MixedCompiledRow.syscall f base call ∈ rows) :
    base = call.clock ∧ activeClockPhase call.clock ∧ call.clock < 2 ^ 48 := by
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp used
  obtain ⟨actual, made, size⟩ := admissibleExecution_routeMixedRows run
  have length : rows.length = events.length := Option.some.inj (routed.symm.trans made) ▸ size
  have inTape : i < events.length := (List.getElem?_eq_some_iff.mp found).1.trans_eq length
  have present := List.getElem?_eq_getElem inTape
  generalize events[i] = event at present
  obtain ⟨current, incoming, next, prefixAt, _, emitted⟩ := routeMixedRows?_at routed present
  cases event with
  | ordinary =>
    obtain ⟨_, _, _, _, atRow⟩ := emitted
    cases Option.some.inj (found.symm.trans atRow)
  | syscall candidate =>
    cases Option.some.inj (found.symm.trans emitted)
    obtain ⟨s, _, _, _, compared, step, _, _, phase, small, _⟩ := admissibleExecution_syscall_from_prefix run present
    cases Option.some.inj (prefixAt.symm.trans compared)
    have clock := step.startsAt
    change call.clock = current.clock at clock
    exact ⟨clock.symm, clock ▸ phase, clock ▸ (by omega)⟩

/-- The full installed ECALL producer emits the six signed original Memory sites on every
physical row. No hypothesis about other tables enters the evaluated list. -/
theorem syscall_table_interactions (rows : List MixedCompiledRow) (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    let t := MixedSyscallTable.table rows data hint fit
    typedTableInteractionsWith t memoryChannel = (MixedSyscallTable.inputs rows).flatMap
      (fun r => memoryPairInteractions r.is_real (SyscallInstrsChip.memoryPairs r)) := by
  intro t
  let narrow := t.projectPrefix SyscallInstrsChip.component
    (by change (SyscallInstrsChip.component (p := SP1Prime)).width ≤ (HostCallLedger.producer (p := SP1Prime)).width; decide) rfl
  rw [← MixedSyscallTable.all_inputs rows data t.data hint fit,List.flatMap_map,typedTableInteractionsWith_eq_flatMap t t.data]
  apply List.flatMap_congr
  intro row _
  have same := HostCallProjection.memory_values (p := SP1Prime) (Environment.fromArray row t.data)
  have projected := syscallInstrsRow_typedMemory_of_component narrow t.data rfl row
  apply List.map_injective_iff.mpr TypedInteraction.raw_injective
  rw [typedInteractionValuesWith_raw]
  exact same.trans ((typedInteractionValuesWith_raw SyscallInstrsChip.component.operations memoryChannel
    (Environment.fromArray row t.data)).symm.trans
    (congrArg (List.map TypedInteraction.raw) projected))

/-- Chronological instruction transfers contributed by ECALL, with ordinary events omitted. -/
@[expose] def syscallAccesses : MixedCompiledRow → List MemoryHistoryAccess
  | .ordinary _ => []
  | .syscall f clock call => instruction (.syscall f clock call)

private def side (post : Bool) (r : SyscallInstrsChip.Inputs SP1Field) : List (MemoryMsg SP1Field) :=
  (SyscallInstrsChip.memoryPairs r).map (if post then Prod.snd else Prod.fst)

private noncomputable def outputs (post : Bool) (xs : List (TypedInteraction (memoryChannel (p := SP1Prime)))) : List (MemoryMsg SP1Field) :=
  if post then producedMessages xs else consumedMessages xs

private theorem keep (post : Bool) (r : SyscallInstrsChip.Inputs SP1Field) (binary : r.is_real = 0 ∨ r.is_real = 1) :
    outputs post (memoryPairInteractions r.is_real (SyscallInstrsChip.memoryPairs r)) =
      if r.is_real = 1 then side post r else [] := by
  cases post <;> rcases binary with off | on <;>
    simp [side,outputs,memoryPairInteractions,SyscallInstrsChip.memoryPairs,producedMessages,consumedMessages,TypedInteraction.pulledIfValue,TypedInteraction.pushedIfValue,TypedInteraction.mult,TypedInteraction.message,Channel.pulledIfValue,Channel.pushedIfValue,ProvableType.fromElements_toElements, *]

private def eventMsg (post : Bool) (a : MemoryHistoryAccess) : MemoryMsg SP1Field :=
  (if post then a.pushedEntry else a.pulledEntry).toMemoryMsg

private theorem active_side {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (post : Bool) :
    ((rows.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).flatMap (side post)).Perm
      ((rows.flatMap syscallAccesses).map (eventMsg post)) := by
  rw [List.filterMap_eq_flatMap_toList,List.flatMap_assoc,List.map_flatMap]
  apply List.Perm.flatMap_left
  intro row used
  cases row with
  | ordinary => exact .nil
  | syscall f base call =>
    obtain ⟨rfl,phase,_⟩ := syscall_clock run routed used
    cases post
    · have eq := syscall_pulls f call phase
      simp only [MixedCompiledRow.syscallInput?,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact (List.Perm.of_eq eq).trans (List.reverse_perm _)
    · have eq := syscall_posts f call phase
      simp only [MixedCompiledRow.syscallInput?,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact (List.Perm.of_eq eq).trans (List.reverse_perm _)

private theorem syscall_table_side {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) (post : Bool) :
    let t := MixedSyscallTable.table rows data hint fit
    (outputs post (typedTableInteractionsWith t memoryChannel)).Perm ((rows.flatMap syscallAccesses).map (eventMsg post)) := by
  intro t
  have flattened (xs : List (SyscallInstrsChip.Inputs SP1Field)) :
      outputs post (xs.flatMap (fun r => memoryPairInteractions r.is_real (SyscallInstrsChip.memoryPairs r))) =
      xs.flatMap (fun r => outputs post (memoryPairInteractions r.is_real (SyscallInstrsChip.memoryPairs r))) := by
    cases post <;> first | exact consumedMessages_flatMap .. | exact producedMessages_flatMap ..
  let calls := rows.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))
  have live (r : SyscallInstrsChip.Inputs SP1Field) (h : r ∈ calls) : r.is_real = 1 := by
    obtain ⟨e,_,eq⟩ := List.mem_filterMap.mp h
    cases e with
    | ordinary => contradiction
    | syscall f b c => cases eq; rfl
  have active := List.flatMap_congr (fun r h => (keep post r (Or.inr (live r h))).trans (ite_eq_left (live r h)))
  have zero := keep post MixedSyscallTable.padding (Or.inl rfl)
  rw [ite_eq_right (by change (0 : SP1Field) ≠ 1; exact zero_ne_one)] at zero
  rw [syscall_table_interactions,flattened,MixedSyscallTable.inputs,List.flatMap_append]
  rw [show calls.flatMap (fun r => outputs post (memoryPairInteractions r.is_real (SyscallInstrsChip.memoryPairs r))) =
    calls.flatMap (side post) from active]
  have empty (n : Nat) : (List.replicate n MixedSyscallTable.padding).flatMap
      (fun r => outputs post (memoryPairInteractions r.is_real (SyscallInstrsChip.memoryPairs r))) = [] :=
    List.flatMap_eq_nil_iff.mpr (fun e used => (List.eq_of_mem_replicate used) ▸ zero)
  rw [empty,List.append_nil]
  exact active_side run routed post

/-- Both sides of the original ECALL table contain the complete clocked records of the
scheduled register accesses, preserving repetitions and excluding zero-weight padding. -/
theorem syscall_table_sides {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    let ledger := typedTableInteractionsWith (MixedSyscallTable.table rows data hint fit) memoryChannel
    let accesses := rows.flatMap syscallAccesses
    (consumedMessages ledger).Perm (accesses.map (fun a => a.pulledEntry.toMemoryMsg)) ∧
      (producedMessages ledger).Perm (accesses.map (fun a => a.pushedEntry.toMemoryMsg)) :=
  ⟨syscall_table_side run routed data hint fit false,syscall_table_side run routed data hint fit true⟩

end SP1Clean.TraceGen.MixedMemoryHistory
