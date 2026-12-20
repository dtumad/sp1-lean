module

public import SP1Clean.Export.BoundaryPayloadRamSoundness
import SP1Clean.Export.SpatialExecutionEndpoint
import SP1Clean.Proofs.Completeness.OrdinaryMemoryMessageShape
import SP1Clean.Soundness.FetchDiscriminant
import SP1Clean.Soundness.LocalCoreWordRanges

/-! # Retirement and word provenance of original RAM publishers

The actual CPU State clock owns every emitted ordinary and HINT_READ RAM word, and
the two complete words are the bounded old and new records of the physical Memory bus.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Channels Semantics Soundness NativeCore HostHintReadCPU WriteObservationAssembly
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}

private theorem currency {v : image.Valid} {d : GroundingCarrier (cpuBoundary w)} {paths final}
    (run : NativeRealizedExecution w v d paths final) {e : ExecutionRow SP1Prime}
    (active : e ∈ LocalCore.executionRows (cpuCore w)) :
    ∀ mp ∈ (eventFacts (cpuBoundary w).data (cpuWords w) e).memPulls, MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1 := by
  obtain ⟨n,hn,atRow⟩ := List.mem_iff_getElem.mp (d.exhaustive.mem_iff.mpr active)
  have incoming := (run.grounded.cpu_inputs ⟨n,hn⟩ hn).2
  rw [atRow] at incoming
  exact fun mp p => ⟨(incoming mp p).1,(incoming mp p).2.1⟩

private theorem fetch (h : ReplayInputs w) : (cpuCore w).BalancedChannel programChannel.toRaw :=
  Eq.mpr (congrArg BalancedInteractions (WriteSourceRegistry.core_program_ledger (supervisor (observed w)))) h.program

private theorem ordinary_words (row : DecodedInstructionRow SP1Prime) (data : ProverData SP1Field)
    (id : InstructionChipId) (registered : row.chip = supportedChipFor id)
    (checked : row.chip.table.operations.ConstraintsHold (row.environment data)) (real : (row.toChipRow data).is_real = 1)
    {program : Semantics.GuestProgram} (decoded : Semantics.decodedInROM program (programAccess (row.toChipRow data).view).toRow)
    {r : Trace.RamAccessView SP1Field} (present : (row.toChipRow data).ramAccess = some r) :
    (∃ t, (ramPriorMessage r,t) ∈ (row.ordinaryRowFacts data).memPulls) ∧
    ramPushMessage (row.toChipRow data).view r ∈ (row.ordinaryRowFacts data).memPushes := by
  have actual := TraceGen.OrdinaryMemory.active id row data registered checked real decoded.immediate_flags_binary.2
  rw [DecodedInstructionRow.ordinaryRowFacts_memPulls,DecodedInstructionRow.ordinaryRowFacts_memPushes,actual.1,actual.2]
  unfold TraceGen.OrdinaryMemory.opened TraceGen.OrdinaryMemory.posted
  constructor
  · exact ⟨_,List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem (Option.mem_toList.mpr present)))⟩
  · exact List.mem_append_left _ (List.mem_map_of_mem (Option.mem_toList.mpr present))

private theorem ordinary_origin (h : ReplayInputs w) {v : image.Valid} {d : GroundingCarrier (cpuBoundary w)} {paths final}
    (run : NativeRealizedExecution w v d paths final) {row : DecodedInstructionRow SP1Prime}
    (active : row ∈ LocalCore.activeInstructionRows (cpuCore w)) {m : HostRamAccessChip.Message SP1Field}
    (decoded : decodedRam (cpuCore w).data row = some m) :
    let e := ExecutionRow.instruction row
    (m.clk_high,m.clk_low) = cpuClock (cpuCore w).data e ∧ Word.isU64 m.previous ∧ Word.isU64 m.current := by
  intro e
  let core := cpuCore w
  let chip := row.toChipRow core.data
  change chip.ramAccess.map (ordinaryMessage chip.view) = some m at decoded
  obtain ⟨r,present,rfl⟩ := Option.map_eq_some_iff.mp decoded
  refine ⟨rfl,?_⟩
  obtain ⟨member,gate⟩ := List.mem_filter.mp active
  have real := of_decide_eq_true gate
  have live : e ∈ LocalCore.executionRows core :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem active))
  have incoming := currency run live
  have actual : ∀ mp ∈ (e.facts core.data).memPulls, MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1 := by
    rw [e.facts_setData core.data (cpuBoundary w).data]
    exact fun _ used => incoming _ (List.mem_append_left _ used)
  have outgoing := LocalCore.executionRows_word_ranges v core h.coreChecked h.cpu.byte (fetch h) live actual
  have committed := LocalCore.instructionRows_program_committed_of_balance v core h.coreChecked (fetch h) member real
  have facts := LocalCore.instruction_staticInputs core h.coreChecked h.cpu.byte (LocalCore.program_guarantees_of_balance image source core h.coreChecked (fetch h)).2 member
  have interp := committed.decoded_of_opcode_ne (supportedChip_fetchDiscriminantShape row.chip facts.registered core.data row.physical facts.constraints facts.byte real)
  obtain ⟨id,registered,_⟩ := WriteSourceRegistry.ordinary_origin (supervisor (observed w)) member
  obtain ⟨⟨t,prior⟩,post⟩ := ordinary_words row core.data id registered facts.constraints real interp present
  exact ⟨(actual (_,t) prior).1,outgoing _ post⟩

private theorem hint_origin (h : ReplayInputs w) {v : image.Valid} {d : GroundingCarrier (cpuBoundary w)} {paths final}
    (run : NativeRealizedExecution w v d paths final) {r : HintReadCoverage.Row (p := SP1Prime)} (present : r ∈ cpuWords w) :
    let m := (HintReadCoverage.rowInput r).ram.message
    ∃ e ∈ LocalCore.executionRows (cpuCore w), (m.clk_high,m.clk_low) = cpuClock (cpuCore w).data e ∧
      Word.isU64 m.previous ∧ Word.isU64 m.current := by
  intro m
  let z := packetSlot image source target (HostHintQueueBoundary.initial (p := SP1Prime) target.host.io.hints)
  have groups := WriteSourceRegistry.words_partition _ h.checked _ (z.table_component _) h.packet h.calls h.cursor h.words h.bytes h.cpu
    (cpuBoundary w).data (LocalCore.executionRows (cpuCore w)) (.refl _)
  change ((LocalCore.executionRows (cpuCore w)).flatMap (wordsAt (cpuBoundary w).data (cpuWords w))).Perm (cpuWords w) at groups
  obtain ⟨e,live,owned⟩ := List.mem_flatMap.mp (groups.mem_iff.mpr present)
  refine ⟨e,live,?_,?_,(h.word_touch e owned).1.value⟩
  · have time := of_decide_eq_true (List.mem_filter.mp owned).2
    change wordClock r = cpuClock (cpuBoundary w).data e at time
    unfold cpuClock at time ⊢
    rw [e.edge_setData (cpuCore w).data (cpuBoundary w).data]
    exact time
  · have used : (touch r).1 ∈ (eventFacts (cpuBoundary w).data (cpuWords w) e).memPulls :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun row => (touch row).1) owned)
    exact (currency run live _ used).1

/-- Every genuine RAM publisher is owned by an actual retiring CPU row, with both
24-bit clock limbs and all eight 16-bit data limbs constrained in the same execution. -/
theorem ram_origin (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (paid : w.Balanced .logUp)
    (c : GroundingCarrier (cpuBoundary (hostObserver ctx (HintPeaks.readWitness ctx w))))
    {m : HostRamAccessChip.Message SP1Field} (present : m ∈ ramRecords ctx w) :
    (∃ i : Fin c.ordered.length, clkNat m.clk_high m.clk_low = c.timeline.start i.val) ∧
      m.clk_high.val < 2^24 ∧ m.clk_low.val < 2^24 ∧ Word.isU64 m.previous ∧ Word.isU64 m.current := by
  let old := HintPeaks.readWitness ctx w
  let host := hostObserver ctx old
  let core := cpuCore host
  obtain ⟨pOK,pFit,pPaid⟩ := HintPeaks.project_valid ctx w checked fit paid
  obtain ⟨aOK,aFit,aPaid⟩ := HostResources.allocationObserver_valid ctx _ pOK pFit pPaid
  obtain ⟨rOK,rFit,rPaid⟩ := HostResources.readObserver_valid ctx _ aOK aFit aPaid
  obtain ⟨_,⟨_,v,d,_,_,_,run,_⟩,_⟩ := execution_endpoint ctx old rOK rFit rPaid
  obtain ⟨ok,room,funded⟩ := host_observer_funded ctx old rOK rFit rPaid
  have h := native_replay_inputs host ok room funded
  have origin : ∃ e ∈ LocalCore.executionRows core, (m.clk_high,m.clk_low) = cpuClock core.data e ∧
      Word.isU64 m.previous ∧ Word.isU64 m.current := by
    rw [ram_records ctx w] at present
    rcases List.mem_append.mp present with ordinary | hint
    · obtain ⟨r,active,decoded⟩ := List.mem_filterMap.mp ordinary
      exact ⟨.instruction r,List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem active)),ordinary_origin h run active decoded⟩
    · obtain ⟨r,active,rfl⟩ := List.mem_map.mp hint
      exact hint_origin h run active
  obtain ⟨e,live,clock,oldWord,newWord⟩ := origin
  obtain ⟨n,hn,atRow⟩ := List.mem_iff_getElem.mp (c.exhaustive.mem_iff.mpr live)
  have high := (LocalCore.executionRows_good_of_orderingChannels core h.coreChecked h.cpu live).1.1
  have low := (LocalCore.executionRows_clock_of_orderingChannels core h.coreChecked h.cpu live).2.2.2
  have upper := congrArg Prod.fst clock
  have lower := congrArg Prod.snd clock
  change m.clk_high = (e.edge core.data).1.clk_high at upper
  change m.clk_low = (e.edge core.data).1.clk_low at lower
  refine ⟨⟨⟨n,hn⟩,?_⟩,upper.symm ▸ high,lower.symm ▸ low,oldWord,newWord⟩
  have actual := native_carrier_clock (w := host) c ⟨n,hn⟩
  rw [atRow, e.edge_setData (cpuBoundary host).data core.data] at actual
  exact (congrArg (fun t : SP1Field × SP1Field => clkNat t.1 t.2) clock).trans actual

end SP1Clean.Export.NativeShard.SpatialReads.Payload
