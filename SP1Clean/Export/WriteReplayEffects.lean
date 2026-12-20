module

public import SP1Clean.Export.WriteCpuMemory
import SP1Clean.Export.WriteReplayWindows
import SP1Clean.Soundness.LocalCoreRowBalance

/-! # All value changes on a physical Memory path belong to genuine CPU effects -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore TimedGrounding HostHintReadCPU
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}

/-- A push in an actual CPU row changes its location only in that location's effect slot. -/
@[expose] def EventEffect (data : ProverData SP1Field) (words : List (HintReadCoverage.Row (p := SP1Prime)))
    (event : ExecutionRow SP1Prime) (msg : MemoryMsg SP1Field) : Prop :=
  msg ∈ (eventFacts data words event).memPushes ∧
    MemoryMsg.timeNat msg = StateMsg.timeNat (event.edge data).1 + writeOffset (MemoryMsg.locOf msg)

private theorem original_effect {data : ProverData SP1Field} {event : ExecutionRow SP1Prime}
    {aligned : RowFacts SP1Prime} (matching : AlignedFacts aligned (event.facts data))
    (words : List (HintReadCoverage.Row (p := SP1Prime))) (entry : Touch SP1Prime) (member : entry ∈ rowTouches aligned)
    (different : entry.2.value ≠ entry.1.1.value) : EventEffect data words event entry.2 := by
  have valid := (List.forall₂_iff_zip.mp matching.touches).2 member
  refine ⟨List.mem_append_left _ (matching.memory.pushes.mem_iff.mp (List.of_mem_zip member).2),?_⟩
  rw [ExecutionRow.edge_eq_facts,← matching.statePull]
  exact valid.push_kind.resolve_left (fun read => different read.1)

private theorem changed_origin (data : ProverData SP1Field) (cpu : List (ExecutionRow SP1Prime))
    (words : List (HintReadCoverage.Row (p := SP1Prime))) (aligned : List (RowFacts SP1Prime))
    (paired : List.Forall₂ AlignedFacts aligned (cpu.map (ExecutionRow.facts data)))
    (extra : ∀ event ∈ cpu, ∀ word ∈ wordsAt data words event,
      MemoryMsg.timeNat (touch word).2 = StateMsg.timeNat (event.edge data).1 + 1 ∧
        ∃ cell, MemoryMsg.locOf (touch word).2 = .ram cell)
    (refresh : List (MemoryRecordChain.Pair SP1Prime)) (unchanged : ∀ r ∈ refresh, r.1.value = r.2.value)
    (e : MemoryRecordChain.Pair SP1Prime) (member : e ∈ MemoryRecordChain.pairs aligned ((cpu.flatMap (wordsAt data words)).map touch) refresh)
    (different : e.2.value ≠ e.1.value) : ∃ event ∈ cpu, EventEffect data words event e.2 := by
  rcases List.mem_append.mp member with mapped | admin
  · obtain ⟨t,physical,rfl⟩ := List.mem_map.mp mapped
    rcases List.mem_append.mp physical with built | host
    · obtain ⟨row,live,inside⟩ := List.mem_flatMap.mp built
      obtain ⟨original,found,matchRow⟩ := forall₂_exists_right paired row live
      obtain ⟨event,active,rfl⟩ := List.mem_map.mp found
      exact ⟨event,active,original_effect matchRow words t inside different⟩
    · obtain ⟨word,selected,rfl⟩ := List.mem_map.mp host
      obtain ⟨event,active,assigned⟩ := List.mem_flatMap.mp selected
      obtain ⟨time,cell,loc⟩ := extra event active word assigned
      exact ⟨event,active,List.mem_append_right _ (List.mem_map_of_mem (f := fun r => (touch r).2) assigned),
        by rw [loc,writeOffset_ram]; exact time⟩
  · exact (different (unchanged e admin).symm).elim

/-- Every changed original RAM or register word on the shared realized replay has a
physical CPU owner. The owner emits that exact Memory record at its architectural effect
offset, including RAM writes made by HINT_READ. Refreshes preserve both the value and key. -/
theorem RealizedMemoryReplay.changed_effect {w : EnsembleWitness (assembly image source target final)} {paths : MemoryPaths}
    (replay : RealizedMemoryReplay w paths) (h : ReplayInputs w) {loc : MemLoc} {edge : MemoryRecordChain.Pair SP1Prime}
    (present : edge ∈ paths loc) (changed : edge.2.value ≠ edge.1.value) :
    MemoryMsg.locOf edge.2 = loc ∧ ∃ event ∈ LocalCore.executionRows (cpuCore w),
      EventEffect (cpuBoundary w).data (cpuWords w) event edge.2 := by
  obtain ⟨aligned,matched,all⟩ := replay
  have inside := List.mem_filter.mp ((all loc).1.mem_iff.mp present)
  refine ⟨of_decide_eq_true inside.2,?_⟩
  apply changed_origin (cpuBoundary w).data _ (cpuWords w) aligned matched _ (LocalCore.memoryRefreshes (cpuCore w))
    (fun e m => congrArg Prod.snd (LocalCore.memoryRefreshes_preserve _ e m)) edge inside.1 changed
  intro event _ word m
  obtain ⟨access,_,time⟩ := h.word_touch event m
  refine ⟨time,?_⟩
  cases locEq : MemoryMsg.locOf (touch word).2 with
  | ram cell => exact ⟨cell,rfl⟩
  | reg index => exact (ram_not_register _ access index locEq).elim

private theorem push_entry (data : ProverData SP1Field) (cpu : List (ExecutionRow SP1Prime))
    (words : List (HintReadCoverage.Row (p := SP1Prime))) (aligned : List (RowFacts SP1Prime))
    (paired : List.Forall₂ AlignedFacts aligned (cpu.map (ExecutionRow.facts data)))
    (refresh : List (MemoryRecordChain.Pair SP1Prime)) {event : ExecutionRow SP1Prime} (live : event ∈ cpu)
    {msg : MemoryMsg SP1Field} (pushed : msg ∈ (eventFacts data words event).memPushes) :
    ∃ prior, (prior,msg) ∈ MemoryRecordChain.pairs aligned ((cpu.flatMap (wordsAt data words)).map touch) refresh := by
  rcases List.mem_append.mp pushed with old | additional
  · obtain ⟨r,member,matching⟩ := forall₂_exists_left paired (event.facts data) (List.mem_map_of_mem live)
    have emitted := matching.memory.pushes.mem_iff.mpr old
    have dest : (rowTouches r).map Prod.snd = r.memPushes := List.map_snd_zip matching.touches.length_eq.symm.le
    rw [← dest] at emitted
    obtain ⟨t,inside,rfl⟩ := List.mem_map.mp emitted
    exact ⟨t.1.1,List.mem_append_left _ (List.mem_map.mpr ⟨t,List.mem_append_left _
      (List.mem_flatMap.mpr ⟨r,member,inside⟩),rfl⟩)⟩
  · obtain ⟨r,inside,rfl⟩ := List.mem_map.mp additional
    exact ⟨(touch r).1.1,List.mem_append_left _ (List.mem_map.mpr ⟨touch r,List.mem_append_right _
      (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨event,live,inside⟩)),rfl⟩)⟩

/-- Conversely every physical CPU push, including a read-back or an original host RAM
write, occurs on the realized path of its actual bus location with its full pushed record. -/
theorem RealizedMemoryReplay.cpu_push {w : EnsembleWitness (assembly image source target final)} {paths : MemoryPaths}
    (replay : RealizedMemoryReplay w paths) {event : ExecutionRow SP1Prime} (live : event ∈ LocalCore.executionRows (cpuCore w))
    {msg : MemoryMsg SP1Field} (pushed : msg ∈ (eventFacts (cpuBoundary w).data (cpuWords w) event).memPushes) :
    ∃ prior, (prior,msg) ∈ paths (MemoryMsg.locOf msg) := by
  obtain ⟨aligned,matched,all⟩ := replay
  obtain ⟨prior,source⟩ := push_entry (cpuBoundary w).data _ (cpuWords w) aligned matched (LocalCore.memoryRefreshes (cpuCore w)) live pushed
  exact ⟨prior,(all _).1.mem_iff.mpr (List.mem_filter.mpr ⟨source,decide_eq_true rfl⟩)⟩

end SP1Clean.Export.WriteObservationAssembly
