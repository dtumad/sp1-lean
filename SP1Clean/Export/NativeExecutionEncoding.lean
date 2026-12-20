module

public import SP1Clean.Export.NativeExecutionEndpoint
import SP1Clean.Soundness.InstructionMemoryEncoding
public import SP1Clean.Soundness.InstructionReleaseLinks

/-! # Released instruction encoding at every cut of the native mixed path -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Machine Soundness NativeCore TimedGrounding HostHintReadCPU HostHintReadLocal
  WriteSourceRegistry

variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- Every original instruction uses the released memory span and link-write width at its
actual source. All ordinary and host events begin in the native clock phase. -/
theorem NativeRealizedExecution.encoding {v : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {paths : MemoryPaths} {last : ExecutionState}
    (run : NativeRealizedExecution w v c paths last) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    ExecutionPath.Encoded (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram v) source.realize c.events ∧
      ExecutionPath.ReleaseLinks (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram v) source.realize c.events := by
  have inputs := native_replay_inputs w checked fit raw
  have cut (n : ℕ) (current : ExecutionState) (event : ExecutionEvent) (atEvent : c.events[n]? = some event)
      (prior : replayEvents? (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram v) source.realize (c.events.take n) = some current) :
      eventEncodedAt (image.toGuestProgram v) current event ∧ (event = .ordinary → ReleaseLinkAt (image.toGuestProgram v) current.sail) := by
    have covered := Nat.le_of_lt (List.getElem?_eq_some_iff.mp atEvent).1
    simp only [ExecutionCarrier.events, List.getElem?_map] at atEvent
    obtain ⟨row, atRow, rfl⟩ := Option.map_eq_some_iff.mp atEvent
    have member := c.exhaustive.mem_iff.mp (List.mem_of_getElem? atRow)
    have phase := (LocalCore.executionRows_clock_of_orderingChannels (cpuCore w) inputs.core_checked inputs.cpu member).2.2.1
    rw [row.edge_setData (cpuCore w).data (cpuBoundary w).data, ExecutionRow.edge_eq_facts] at phase
    have time := c.time_of_ordered_at atRow
    rw [(HostHintReadCPU.eventFacts_state_fetch _ _ _).1,native_timeline_events inputs c,eventTimeline_start_le _ _ _ covered] at time
    have clk : current.clock = StateMsg.timeNat (row.facts (cpuBoundary w).data).statePull := (replayEvents?_clock prior).trans time.symm
    rw [← clk] at phase
    cases row with
    | halt row => exact ⟨⟨phase,by rintro ⟨⟩⟩,by rintro ⟨⟩⟩
    | syscall row => exact ⟨⟨phase,by rintro ⟨⟩⟩,by rintro ⟨⟩⟩
    | instruction row =>
      obtain ⟨bound,atRow⟩ := List.getElem?_eq_some_iff.mp atRow
      let i : Fin c.ordered.length := ⟨n,bound⟩
      have data := run.grounded.cpu_inputs i i.isLt
      have currentClock := native_carrier_clock (w := w) c i
      change c.ordered[i.val] = .instruction row at atRow
      rw [atRow] at data currentClock
      obtain ⟨_,_,_,_,fixed,dynamic,real,decoded,pc,config⟩ := c.instruction_step_effect v
        (native_source_running inputs c i) (native_instruction_inputs v checked fit raw member) data.1
        (fun mp mem => data.2 mp (List.mem_append_left _ mem)) prior currentClock
      exact ⟨⟨phase,fun _ => row.ordinaryEncodedAt fixed dynamic real decoded pc⟩,
        fun _ => row.releaseLinkAt fixed dynamic real decoded pc config⟩
  exact ⟨fun n current event atEvent prior => (cut n current event atEvent prior).1,
    fun n current atEvent prior => (cut n current .ordinary atEvent prior).2 rfl⟩

end SP1Clean.Export.WriteObservationAssembly
