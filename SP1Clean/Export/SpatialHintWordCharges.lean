import SP1Clean.Export.SpatialExecutionFacts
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

/-- Every original supervisor array after the three wide incoming-memory positions is
identical to its counterpart on the fully funded spatial observer. -/
theorem supervisor_cells (w : EnsembleWitness (withCumulativeResources ctx)) (i : Fin 98) (later : 3 ≤ i.val) :
    let old := supervisor (observed (hostObserver ctx w))
    (old.tables[i.val]'(by rw [← old.same_length,base_length]; exact i.isLt)).table = (originalTable ctx w i).table := by
  intro old
  let final := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  let obs := hostObserver ctx w
  let src := (WriteObservationAssembly.appended ctx.image ctx.source ctx.target final).project (observed obs)
  let native := projectNative ctx w
  have before : i.val < (WriteSourceRegistry.base ctx.image ctx.source ctx.target final).tables.length := by
    rw [base_length]; exact i.isLt
  have a := (WriteSourceRegistry.sameRows ctx.image ctx.source ctx.target final).rows src ⟨i.val,before⟩
  have b := (WriteObservationAssembly.appended ctx.image ctx.source ctx.target final).rows (observed obs)
    ⟨i.val,(WriteSourceRegistry.sameRows ctx.image ctx.source ctx.target final).length ▸ before⟩
  have d := (declarationLayout ctx).rows (declarationsOf native) ⟨i.val,by
    have size : (observer ctx).tables.length = 117 := WriteObservationAssembly.table_count ctx.image ctx.source ctx.target _
    omega⟩
  have e := retained_rows ctx w i.val later (by omega)
    (by rw [← EnsembleWitness.same_length, NativeShard.table_count]; omega)
    (by rw [← EnsembleWitness.same_length, SpatialReads.table_count]; omega)
  have g := ProgramCounterInstallation.project_rows (assembly ctx) ctx.image (programSlot ctx) (limit := ctx.limits.events) (CumulativeInstallation.project (withEventCounter ctx) (dispatchSlot ctx) w) ⟨i.val,by rw [SpatialReads.table_count]; omega⟩
  have j := CumulativeInstallation.project_rows _ (dispatchSlot ctx) w ⟨i.val,by rw [withEventCounter_count]; omega⟩
  exact a.trans (b.trans (d.trans (e.trans (g.trans j))))

private theorem spatial_word_cells (w : EnsembleWitness (withCumulativeResources ctx)) (last : Bool) :
    (WriteSourceRegistry.raw (supervisor (observed (hostObserver ctx w))) (.host (.word last))).table =
      (originalTable ctx w (publisherIndex (.host (.word last)))).table :=
  supervisor_cells ctx w (publisherIndex (.host (.word last))) (by cases last <;> decide)

/-- The recovered host's HINT_READ headers are exactly the committed arrays at position 63. -/
theorem observer_hint_cells (w : EnsembleWitness (withCumulativeResources ctx)) :
    (HostHintReadLocal.handlerTable (nativeHost (hostObserver ctx w))).table = (originalTable ctx w 63).table := by
  let old := supervisor (observed (hostObserver ctx w))
  have arrays := host_arrays old
  have atFive := List.getElem_of_eq arrays (i := 5) (by
    rw [arrays,List.length_map,List.length_drop,← old.same_length,base_length]; decide)
  simp only [List.getElem_map,List.getElem_drop] at atFive
  refine Eq.trans ?_ (atFive.trans (supervisor_cells ctx w 63 (by decide)))
  simp only [HostHintReadLocal.handlerTable,HostLocalHandoff.receiverTable,HostLocalHandoff.receiverTables,
    HostLocalCore.auxiliaryTables,List.getElem_take,List.getElem_drop]
  rfl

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
  have exactCount := native_hint_words ok room funded c
  have cells := congrArg₂ Nat.add (congrArg HintWordCharges.active (spatial_word_cells ctx w false))
    (congrArg HintWordCharges.active (spatial_word_cells ctx w true))
  exact congrArg (8 * ·) (cells.symm.trans ((observer_word_count (hostObserver ctx w)).symm.trans exactCount))

/-- The public header and complete outgoing release snapshot are reached by one tape
whose semantic read and padded write charges equal the counts in this same witness. -/
theorem execution_resource_charges (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    ∃ c : GroundingCarrier (cpuBoundary (hostObserver ctx w)), ExecutionFacts ctx w.publicInput c.events ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize c.events .readBytes =
        physicalReadBytes (hostObserver ctx w) ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize c.events .writeBytes =
        hintWriteBytes ctx w := by
  obtain ⟨c, facts, reads⟩ := execution_facts ctx w checked fit raw
  exact ⟨c, facts, reads, (HintReadDemand.writeBytes facts.executes.2).trans (hint_write_bytes ctx w checked fit raw c).symm⟩

/-- An accepting spatial statement supplies one physical witness and one release execution
with exact read and padded guest-write charges at the supplied public header and heights. -/
theorem resource_charges_of_statement {header : SP1PublicIO F} {heights : List ℕ}
    (accepted : (withCumulativeResources ctx).Statement .logUp header heights) :
    ∃ w : EnsembleWitness (withCumulativeResources ctx), w.publicInput = header ∧ w.heights = heights ∧
      w.Constraints ∧ w.InteractionsFit .logUp ∧ w.Balanced .logUp ∧ ∃ c : GroundingCarrier (cpuBoundary (hostObserver ctx w)),
      ExecutionFacts ctx header c.events ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize c.events .readBytes =
        physicalReadBytes (hostObserver ctx w) ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize c.events .writeBytes =
        hintWriteBytes ctx w := by
  obtain ⟨size,w,input,shape,checked,raw⟩ := accepted
  have fit := w.interactionsFit_of_heights (shape ▸ size)
  obtain ⟨c, facts, reads, writes⟩ := execution_resource_charges ctx w checked fit raw
  exact ⟨w,input,shape,checked,fit,raw,c,input ▸ facts,reads,writes⟩

end SP1Clean.Export.NativeShard.SpatialReads
