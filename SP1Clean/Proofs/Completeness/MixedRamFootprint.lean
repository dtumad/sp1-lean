module

public import SP1Clean.Proofs.Completeness.OrderedMemoryRamCount
import SP1Clean.Proofs.Completeness.MixedMemoryPosts

/-! # Distinct RAM cells paid by ordinary instructions and HINT_READ

A well-formed access plan can occupy the RAM slot at most once. ECALL register
operands and register refreshes consume no RAM. Each HINT_READ word costs eight
semantic write bytes, including the final padded word.
-/

public section

namespace SP1Clean.TraceGen.MixedMemoryHistory

open Semantics Machine FormalModel.Shard

private def cell : MemLoc → Option ℕ
  | .ram c => some c.toNat
  | .reg _ => none

private def onRam (a : MemoryHistoryAccess) : Bool := (cell a.loc).isSome

private theorem plan_ram {plan : InstructionAccessPlan} (wf : plan.WellFormed) :
    plan.countP (fun t => (cell t.loc).isSome) ≤ 1 := by
  let offsets := plan.map (fun t => t.slot.recordOffset)
  have distinct : offsets.Nodup := (List.pairwise_map.mpr wf.ordered).sortedLT.nodup
  apply (List.nodup_iff_count_le_one.mp distinct 1).trans_eq' ?_
  simp only [List.count_eq_countP,offsets,List.countP_map]
  apply List.countP_congr
  intro t used
  have accepted := wf.locKind t used
  cases t with
  | mk slot loc old new =>
    cases slot <;> cases loc <;> simp_all [AccessSlot.Accepts,cell]

private theorem instruction_ram {image : ProgramImage} {source : ExecutionSnapshot} {events : List ExecutionEvent}
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (length : rows.length = events.length) (row : MixedCompiledRow) (used : row ∈ rows) :
    (instruction row).countP onRam ≤ 1 := by
  obtain ⟨cut,atRow⟩ := List.mem_iff_getElem?.mp used
  have inside : cut < events.length := length ▸ (List.getElem?_eq_some_iff.mp atRow).1
  have active := List.getElem?_eq_getElem inside
  generalize events[cut] = event at active
  obtain ⟨current,frontier,_,_,_,found⟩ := routeMixedRows?_at routed active
  cases event with
  | ordinary =>
    obtain ⟨view,r,projected,made,found⟩ := found
    obtain rfl := Option.some.inj (atRow.symm.trans found)
    have h := plan_ram (instructionAccessPlan_wellFormed (compileInstructionEvent?_accessPlan_generated projected made))
    rw [← compileInstructionEvent?_stamped_touches made,List.countP_map] at h
    simpa only [instruction,List.countP_map,onRam,MemoryHistoryAccess.ofStamped,Function.comp_def] using h
  | syscall e =>
    obtain rfl := Option.some.inj (atRow.symm.trans found)
    have h := congrArg (List.countP (fun t : PlannedTouch => (cell t.loc).isSome))
      (scheduleAccessPlan_erase frontier current.clock (syscallRegisterPlan e))
    rw [List.countP_map] at h
    simp only [instruction,List.countP_map,onRam,MemoryHistoryAccess.ofStamped,Function.comp_def]
    exact h.le.trans (show (syscallRegisterPlan e).countP (fun t => (cell t.loc).isSome) ≤ 1 by simp [syscallRegisterPlan,cell])

/-- Each distinct touched RAM cell is paid by one genuine CPU access or one actual
HINT_READ word. Repeated accesses and read-only WRITE buffers introduce no extra cells. -/
theorem touched_cells_le {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows) :
    (QuietWordIntervals.touchedCells (stream image source events rows)).card ≤ events.length +
      executionResources (policy SP1Prime image) image.program source.realize events .writeBytes / 8 := by
  obtain ⟨_,same,len⟩ := admissibleExecution_routeMixedRows run
  have length : rows.length = events.length := Option.some.inj (routed.symm.trans same) ▸ len
  let history := stream image source events rows
  let locs := history.map MemoryHistoryAccess.loc
  have subset := (locs.dedup_sublist.filterMap cell).length_le
  have distinct : (QuietWordIntervals.touchedCells history).card ≤ history.countP onRam := by
    change (locs.dedup.filterMap cell).toFinset.card ≤ _
    apply (locs.dedup.filterMap cell).toFinset_card_le.trans (subset.trans_eq ?_)
    simp only [List.length_filterMap_eq_countP,locs,List.countP_map]
    rfl
  have original := (stream_partition image source events rows length).countP_eq onRam
  have cpuRows := (cpu_partition rows).countP_eq onRam
  have eventsPaid : (rows.flatMap instruction).countP onRam ≤ events.length := by
    simp only [List.countP_flatMap,Function.comp_def]
    simpa only [List.map_const',List.sum_replicate_nat,length,Nat.mul_one] using
      List.sum_le_sum (g := fun _ => 1) (instruction_ram routed length)
  have registers (bs : List MemoryBumpEvent) : (bs.map MemoryHistoryAccess.ofMemoryBump).countP onRam = 0 := by
    rw [List.countP_eq_zero]
    intro a m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    exact Bool.false_ne_true
  rw [List.countP_append,registers,Nat.zero_add] at cpuRows
  rw [List.countP_append,cpuRows] at original
  have words := List.countP_le_length (p := onRam) (l := (HintReadTransfers.history image source events).map (fun e => hint e.2))
  rw [List.length_map] at words
  rw [← hint_history_bytes run,Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  exact distinct.trans (original.le.trans (Nat.add_le_add eventsPaid words))

end SP1Clean.TraceGen.MixedMemoryHistory
