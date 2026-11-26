import SP1Clean.Export.SpatialWriteTape
import SP1Clean.Export.SpatialHintReadCapacity
import SP1Clean.Export.SpatialByteFunding
import SP1Clean.Export.NativeHintWordCharges
import SP1Clean.Proofs.Completeness.HintWordCharges

/-! # Padded guest writes on the spatial shard witness

The public statement determines the HINT transfer cells at slots 84 and 85. Their enabled
word count equals the guest-write demand of the original CPU events. A public write-byte
limit needs a funded counter in addition to this exact charge identity.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat Semantics Soundness HostHintReadCPU WriteSourceRegistry WriteObservationAssembly TraceGen FormalModel.Shard Machine
private abbrev F := ZMod SP1Prime
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing

/-- The sum counts enabled HINT transfers from the two actual registered tables. -/
def hintWriteBytes (w : EnsembleWitness (withCumulativeResources ctx)) : ℕ :=
  HintWordCharges.writeBytes (originalTable ctx w 84).table (originalTable ctx w 85).table

private theorem original_cells_of_present {w : EnsembleWitness (withCumulativeResources ctx)} {i : Fin 98} {rows : List (Array F)}
    (found : (w.tables.map Table.table)[i.val]? = some rows) : (originalTable ctx w i).table = rows := by
  have inside : i.val < w.tables.length := by rw [← w.same_length, withCumulativeResources_count]; omega
  rw [List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some] at found
  exact Option.some.inj found

/-- On the compiler's genuine 123-table witness the original source tape fixes its write charge. -/
theorem HintReadRows.write_bytes {w : EnsembleWitness (withCumulativeResources ctx)} {events : List ExecutionEvent}
    {run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events} {data}
    (rows : HintReadRows (ctx := ctx) (w.tables.map Table.table) run data) :
    hintWriteBytes ctx w = executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .writeBytes := by
  have continuing := original_cells_of_present ctx (i := publisherIndex (.host (.word false))) (rows.transfer false)
  have final := original_cells_of_present ctx (i := publisherIndex (.host (.word true))) (rows.transfer true)
  exact (congrArg₂ HintWordCharges.writeBytes continuing final).trans (HintWordCharges.generated run data)

/-- Replacing the 23 shared Byte providers preserves both transfer arrays and their exact charge. -/
theorem hint_write_bytes_replace (w : EnsembleWitness (withCumulativeResources ctx))
    (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx w)) :
    hintWriteBytes ctx (ByteFunding.replace ctx w typed) = hintWriteBytes ctx w := by
  have one (i : Fin 98) (later : 55 ≤ i.val) :
      (originalTable ctx (ByteFunding.replace ctx w typed) i).table = (originalTable ctx w i).table := by
    apply original_cells_of_present
    rw [ByteFunding.slot_arrays ctx w typed _ (Or.inr later)]
    have inside : i.val < w.tables.length := by rw [← w.same_length, withCumulativeResources_count]; omega
    rw [List.getElem?_map, List.getElem?_eq_getElem inside]; rfl
  exact congrArg₂ HintWordCharges.writeBytes (one 84 (by decide)) (one 85 (by decide))

private theorem spatial_word_cells (w : EnsembleWitness (withCumulativeResources ctx)) (last : Bool) :
    (WriteSourceRegistry.raw (supervisor (observed (hostObserver ctx w))) (.host (.word last))).table =
      (originalTable ctx w (publisherIndex (.host (.word last)))).table := by
  let id := WriteProbe.AccessInventory.Source.host (.word last)
  let i := publisherIndex id
  let final := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  let obs := hostObserver ctx w
  let src := (WriteObservationAssembly.appended ctx.image ctx.source ctx.target final).project (observed obs)
  let native := projectNative ctx w
  let ordered := projectOrdered ctx w
  have before : i.val < (WriteSourceRegistry.base ctx.image ctx.source ctx.target final).tables.length := by
    rw [base_length]; exact i.isLt
  have a := (WriteSourceRegistry.sameRows ctx.image ctx.source ctx.target final).rows src ⟨i.val,before⟩
  have b := (WriteObservationAssembly.appended ctx.image ctx.source ctx.target final).rows (observed obs)
    ⟨i.val,(WriteSourceRegistry.sameRows ctx.image ctx.source ctx.target final).length ▸ before⟩
  have d := (declarationLayout ctx).rows (declarationsOf native) ⟨i.val,by
    have size : (observer ctx).tables.length = 117 := WriteObservationAssembly.table_count ctx.image ctx.source ctx.target _
    omega⟩
  have e := OrderedGaps.erase_retained_arrays ctx ordered i.val (by cases last <;> decide)
  have hn : i.val < native.tables.length := by rw [← native.same_length, NativeShard.table_count]; omega
  have ho : i.val < ordered.tables.length := by rw [← ordered.same_length, OrderedGaps.table_count]; omega
  change (native.tables.map Table.table)[i.val]? = _ at e
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem hn,List.getElem?_eq_getElem ho] at e
  have f := (appended ctx).rows (projectSpatial ctx w) ⟨i.val,by rw [OrderedGaps.table_count]; omega⟩
  have g := ProgramCounterInstallation.project_rows (assembly ctx) ctx.image (programSlot ctx) (limit := ctx.limits.events) (CumulativeInstallation.project (withEventCounter ctx) (dispatchSlot ctx) w) ⟨i.val,by rw [SpatialReads.table_count]; omega⟩
  have j := CumulativeInstallation.project_rows _ (dispatchSlot ctx) w ⟨i.val,by rw [withEventCounter_count]; omega⟩
  exact a.trans (b.trans (d.trans ((Option.some.inj e).trans (f.trans (g.trans j)))))

private theorem observer_word_count {image : ProgramImage} {source target : ExecutionSnapshot}
    (obs : EnsembleWitness (WriteObservationAssembly.native image source target)) :
    let old := supervisor (observed obs)
    (cpuWords obs).length = HintWordCharges.active (raw old (.host (.word false))).table +
      HintWordCharges.active (raw old (.host (.word true))).table := by
  intro old
  change (TransitionView.readIndexedActiveRows HintReadCoverage.variants HintReadCoverage.view
    (HostHintReadLocal.wordTables (hostWitness old))).length = _
  rw [word_tables old, HintWordCharges.active_tables]

/-- Arbitrary accepted table arrays charge precisely the HINT_READ demand of any exhaustive
carrier on that same witness, independently of CPU order or witness generation. -/
theorem hint_write_bytes (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp) (c : GroundingCarrier (cpuBoundary (hostObserver ctx w))) :
    hintWriteBytes ctx w = 8 * (HintReadDemand.continuing (c.events.filterMap HintReadDemand.length?) +
      (c.events.filterMap HintReadDemand.length?).length) := by
  obtain ⟨ok,room,funded⟩ := host_observer_funded ctx w checked fit balance
  have exactCount := native_hint_words ok room funded (replay_inputs ctx w checked fit balance) c
  have cells := congrArg₂ Nat.add (congrArg HintWordCharges.active (spatial_word_cells ctx w false))
    (congrArg HintWordCharges.active (spatial_word_cells ctx w true))
  exact congrArg (8 * ·) (cells.symm.trans ((observer_word_count (hostObserver ctx w)).symm.trans exactCount))

/-- On every realization of that carrier the two committed transfer tables give the
semantic write bytes of the host interpreter. -/
theorem hint_write_bytes_of_path (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp) (c : GroundingCarrier (cpuBoundary (hostObserver ctx w)))
    {valid : ctx.image.Valid} {final : ExecutionState}
    (path : ExecutionPath (policy SP1Prime ctx.image) (ctx.image.toGuestProgram valid) ctx.source.realize c.events final) :
    hintWriteBytes ctx w = executionResources (policy SP1Prime ctx.image) (ctx.image.toGuestProgram valid) ctx.source.realize c.events .writeBytes := by
  rw [HintReadDemand.writeBytes path]
  exact hint_write_bytes ctx w checked fit balance c

/-- Acceptance itself supplies the witness and an exhaustive CPU carrier with the exact
charge. No guest execution or precomputed resource tally is supplied by the caller. -/
theorem hint_write_bytes_of_statement {header : SP1PublicIO F} {heights : List ℕ}
    (accepted : (withCumulativeResources ctx).Statement .logUp header heights) :
    ∃ w : EnsembleWitness (withCumulativeResources ctx), w.publicInput = header ∧ w.heights = heights ∧
      w.Constraints ∧ w.InteractionsFit .logUp ∧ w.Balanced .logUp ∧ ∃ c : GroundingCarrier (cpuBoundary (hostObserver ctx w)),
      hintWriteBytes ctx w = 8 * (HintReadDemand.continuing (c.events.filterMap HintReadDemand.length?) +
        (c.events.filterMap HintReadDemand.length?).length) := by
  obtain ⟨size,w,input,shape,checked,raw⟩ := accepted
  have fit := w.interactionsFit_of_heights (shape ▸ size)
  obtain ⟨c⟩ := (replay_inputs ctx w checked fit raw).grounding_carrier
  exact ⟨w,input,shape,checked,fit,raw,c,hint_write_bytes ctx w checked fit raw c⟩

end SP1Clean.Export.NativeShard.SpatialReads
