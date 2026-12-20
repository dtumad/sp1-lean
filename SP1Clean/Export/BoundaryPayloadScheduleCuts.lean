module

public import SP1Clean.Export.BoundaryPayloadSchedule
import SP1Clean.Export.BoundaryPayloadAdmittedCuts
import SP1Clean.Export.BoundaryPayloadRamActivity
import SP1Clean.Export.BoundaryPayloadReceiptMeaning
public import SP1Clean.Export.BoundaryPayloadRamOrigins
import SP1Clean.Export.BoundaryPayloadHostOrigins
public import SP1Clean.Export.BoundaryPayloadOriginalFunding
import SP1Clean.Proofs.Completeness.BoundaryPayloadGroupCuts
import SP1Clean.Proofs.Completeness.BoundaryPayloadReceiptBounds

/-! # Validity of the generated complete-boundary schedule

Each generated receiver reconstructs the same source message and time exposed
by the original 125 tables. The chronological scan therefore measures the
complete admitted execution at its actual intermediate and final cuts.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Soundness BoundaryPayload NativeCore WriteObservationAssembly HostHintReadCPU
open Machine FormalModel.Shard
variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly
  WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing

private abbrev receipts (w : EnsembleWitness (prior ctx)) :=
  receiverReceipts (scheduledInputs ctx w).ram (scheduledInputs ctx w).host

private theorem measured_ram (m : HostRamAccessChip.Message SP1Field) (hi : m.clk_high.val < 2^24) (lo : m.clk_low.val < 2^24)
    (t : ℕ) : (Ram.encode m).measured.beforeCut t = ramBefore t m := by
  obtain ⟨same,clock,_⟩ := Ram.encode_transfer m hi lo
  exact (ram_before t (Ram.encode m) clock).trans (congrArg (ramBefore t) same)

private theorem measured_host (h : HostHeader SP1Field) (encoded : h.Encoded)
    (tag : h.hint = 0 → ∃ fd, h.route = ((WriteRoute.ofDescriptor fd).tag : SP1Field)) (t : ℕ) :
    (Host.fromHeader h).receipt.beforeCut t = hostBefore t h :=
  (host_before t (Host.fromHeader h) (Host.fromHeader_valid h encoded tag)).trans
    (congrArg (hostBefore t) (Host.fromHeader_source h encoded).1)

private theorem sum_project {R : Type*} (rs : List R) (f g : R → ℤ) (point : ∀ x ∈ rs, f x = g x) :
    (rs.map f).sum = (rs.map g).sum := congrArg List.sum (List.map_congr_left point)

private theorem source_sums (w : EnsembleWitness (prior ctx)) (known : SourceFacts ctx w) (t : ℕ) :
    ((receipts ctx w).map (Contribution.beforeCut t)).sum =
      ((ramRecords ctx w).map (ramBefore t)).sum + ((hostRecords ctx w).map (hostBefore t)).sum := by
  let rs := ramRecords ctx w
  let hs := hostRecords ctx w
  have left := sum_project rs (fun m => (Ram.encode m).measured.beforeCut t) (ramBefore t)
    (fun m mem => measured_ram m (known.ram m mem).1 (known.ram m mem).2.1 t)
  have right := sum_project hs (fun h => (Host.fromHeader h).receipt.beforeCut t) (hostBefore t)
    (fun h mem => measured_host h (known.host h mem).1 (known.host h mem).2 t)
  change ((((rs.map Ram.encode).map Ram.measured ++ (hs.map Host.fromHeader).map Host.receipt).map _).sum) = _
  simpa only [List.map_append,List.sum_append,List.map_map,Function.comp_def] using congrArg₂ (·+·) left right

/-- The native AIR preconditions of every original source row follow on the same authenticated CPU carrier. -/
theorem source_facts (w : EnsembleWitness (prior ctx)) (ok : w.Constraints) (fit : w.InteractionsFit .logUp)
    (paid : w.Balanced .logUp) (limits : ctx.limits.LE (.native SP1Prime))
    (c : GroundingCarrier (cpuBoundary (hostObserver ctx (HintPeaks.readWitness ctx w)))) : SourceFacts ctx w := by
  refine ⟨ram_gate_bool ctx w ok,host_gate_bits ctx w ok,fun m live => (ram_origin ctx w ok fit paid c live).2,?_⟩
  intro h live
  obtain ⟨encoded,tag,_⟩ := host_record_inputs ctx w ok fit paid limits c live
  exact ⟨encoded,tag⟩

/-- The receiver construction and scan satisfy every local predicate used by the five installed tables. -/
theorem scheduled_valid {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
    (w : EnsembleWitness (prior ctx)) (ok : w.Constraints) (fit : w.InteractionsFit .logUp) (paid : w.Balanced .logUp)
    (words : (ramRecords ctx w).length ≤ 2^23) (calls : (hostRecords ctx w).length ≤ 2^17) :
    SourceFacts ctx w ∧ (scheduledInputs ctx w).Valid ctx := by
  obtain ⟨c,endClock,cuts,terminal⟩ := admitted_cuts ctx execution w ok fit paid
  let limits := InstalledAssembly.nativeBounds preset
  have known := source_facts ctx w ok fit paid limits c
  let input := scheduledInputs ctx w
  have rows := known.receivers ctx input.groups
  have receiver (h : Host SP1Field) (live : h ∈ input.host) :
      Address.toNat h.receipt.consumed + Address.toNat h.receipt.produced < SP1Prime+8 ∧
        ∃ i : Fin c.ordered.length, h.receipt.time = c.timeline.start i.val := by
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp live
    exact (host_receiver_inputs ctx w ok fit paid limits c mem).2.2.2
  have total := receiver_totals input.ram input.host (by simpa only [scheduledInputs,input,List.length_map] using words)
    (by simpa only [scheduledInputs,input,List.length_map] using calls) (fun h m => (receiver h m).1)
  have bound : ctx.limits.boundaryBytes < 2^48 := (show ctx.limits.boundaryBytes ≤ 2^29+124 from preset.2.2.2.2.2.2.2.2.2.1).trans_lt (by decide)
  have src : ctx.source.resources .boundaryBytes ≤ ctx.limits.boundaryBytes := by
    rw [← ctx.source.resources_realize]
    exact execution.1.1.2.2.2.1 .boundaryBytes
  have dst : ctx.target.resources .boundaryBytes ≤ ctx.limits.boundaryBytes := by
    rw [← ctx.target.resources_realize]
    exact execution.1.1.2.2.2.2.1 .boundaryBytes
  refine ⟨known,⟨fun r m => (rows.1 r m).1,fun r m => (rows.2 r m).1,?_,src.trans_lt bound,dst.trans_lt bound,src,dst⟩⟩
  have original := source_sums ctx w known
  refine compileGroups_valid_of_cuts (receipts ctx w) c.ordered.length _ _ _ c.timeline.start
    (fun _ _ => c.timeline.start_lt_of_lt) ?_ (endClock ▸ execution.1.1.2.2.2.2.2.1) bound src ?_ total.1 total.2.1 total.2.2 ?_ ?_
  · intro r mem
    rcases List.mem_append.mp mem with ram | host
    · obtain ⟨a,live,rfl⟩ := List.mem_map.mp ram
      obtain ⟨m,originalMember,rfl⟩ := List.mem_map.mp live
      obtain ⟨⟨i,index⟩,hi,lo,_⟩ := ram_origin ctx w ok fit paid c originalMember
      exact ⟨i,(Ram.encode_transfer m hi lo).2.2.trans index⟩
    · obtain ⟨h,hostMember,rfl⟩ := List.mem_map.mp host
      exact (receiver h hostMember).2
  · intro r mem
    rcases List.mem_append.mp mem with ram | host
    · obtain ⟨a,live,rfl⟩ := List.mem_map.mp ram
      have clk := (rows.1 a live).1.2.1
      exact ⟨a.clock.address_bounded clk,a.measured_bounds.1,a.measured_bounds.2.1⟩
    · obtain ⟨h,live,rfl⟩ := List.mem_map.mp host
      have valid := (rows.2 h live).1
      exact host_receipt_limbs valid
  · intro n inside
    dsimp only
    rw [original,← add_assoc]
    exact cuts n inside
  · rw [original,← add_assoc]
    exact terminal

end SP1Clean.Export.NativeShard.SpatialReads.Payload
