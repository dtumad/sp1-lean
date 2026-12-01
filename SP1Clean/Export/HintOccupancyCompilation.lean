import SP1Clean.Export.HintOccupancyFunding
import SP1Clean.Export.SparseHintPeakRows

/-! # Funding both peak channels on the very same native compiler witness

Install the checked source and genuine fresh steps after retagging the physical
allocation rows. The two new balances use the original allocator cells at slot 114.
Every previously funded channel retains its ordered ledger and the same public input.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
open Circuit Air.Flat Semantics Semantics.HintQueue Machine FormalModel.Shard TraceGen WriteEffects.Witness HintNodeOccupancy
private abbrev F := ZMod SP1Prime
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HostResources.assembly withCumulativeResources

private theorem prior_channels : (prior ctx).channels = (withCumulativeResources ctx).channels := by
  unfold prior HostResources.withAllocationLimit
  change (HostResources.assembly ctx).channels = _
  exact HostResources.channels_eq ctx

attribute [local irreducible] HostResources.withAllocationLimit assembly marked registered

private theorem prefix_ledger (w : EnsembleWitness (prior ctx)) (data : ProverData F) {entries : List Entry} {fit}
    (cells : (w.tables.map Table.table)[114]? = some (WriteAllocation.stepTable (inputs entries).nodes data fit).table) :
    let retagged := (preserved ctx).symm.transport w
    retagged.interactionsWith nodeTicket.toRaw = HintOccupancy.tickets entries := by
  intro retagged
  let slot := markedAllocator ctx
  let t := slot.table retagged
  have actual := congrArg (fun rs => rs[114]?) ((preserved ctx).symm.arrays w)
  have within : slot.index.val < retagged.tables.length := retagged.same_length ▸ slot.index.isLt
  have loc : (retagged.tables.map Table.table)[slot.index.val]? = some t.table := by
    rw [List.getElem?_map,List.getElem?_eq_getElem within,Option.map_some]
    rfl
  have original : t.table = (WriteAllocation.stepTable (inputs entries).nodes data fit).table :=
    Option.some.inj (loc.symm.trans (actual.trans cells))
  have inputsMatch : t.table.map (fun a => WriteAllocation.stepComponent.rowInput (Environment.fromArray a t.data)) =
      WitnessGeneration.guardedRows (inputs entries).nodes := by
    rw [original]
    exact Table.build_inputs WriteAllocation.stepComponent _ _ _ ((WitnessGeneration.guardedRows_length _).le.trans fit)
      trivial (WriteAllocation.stepComponent.inputData_consistent _ data) t.data
  rw [ticket_only ctx retagged]
  change t.interactionsWith _ = _
  rw [HintOccupancy.tickets,← inputsMatch]
  let read (row : Array F) : WriteAllocation.Step F × F := WriteAllocation.stepComponent.rowInput (Environment.fromArray row t.data)
  change t.interactionsWith _ = (t.table.map read).map (fun r => nodeTicket.pushedIfValue r.2 r.1.node.node)
  rw [List.map_map,List.map_eq_flatMap]
  apply List.flatMap_congr
  intro row _
  change t.component.operations.interactionValuesWith nodeTicket.toRaw (t.environment row) = _
  rw [show t.component = _ from slot.table_component retagged]
  exact AllocationSource.issued _

private theorem prepend_silent (w : EnsembleWitness (prior ctx)) (added : List (Table F)) (reg : added.map Table.component = extra ctx)
    (ch : RawChannel F) (old : ch ∈ (prior ctx).channels) :
    ((appended ctx).extend ((preserved ctx).symm.transport w) added reg).interactionsWith ch = w.interactionsWith ch := by
  rw [(appended ctx).extend_ledger,(preserved ctx).symm.ledger _ ch (old_distinct ctx ch old).1]
  have silent : added.flatMap (·.interactionsWith ch) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t m
    exact t.interactionsWith_nil_of_channel_not_mem (extra_silent ctx ch old _ (reg ▸ List.mem_map_of_mem m))
  rw [silent,List.append_nil]

/-- The compiler supplies the original named funding and both complete peak ledgers, each
strictly below the field on this same physical witness. -/
theorem compiled_witness {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ w : EnsembleWitness (assembly ctx), SparseTape.compileHintPeaks? ctx events = some w ∧ CompilerFunding ctx w ∧
      ∀ ch ∈ [nodeTicket.toRaw,channel.toRaw], (Balance.logUp (F := F)).fits (w.interactionsWith ch).length ∧ LogUpBalanced (w.interactionsWith ch) := by
  let native := preset.trans InstalledAssembly.fixedProviderPreset_le_native
  let run := execution.1.1.mono native
  let data := ProverData.empty F
  let readers := (HintQueueReaders.freshDemand run).readers
  obtain ⟨base,computed,old,entries,collected,room,cells⟩ := SparseTape.compileAllocation?_of_statement execution preset
  let final := HintQueueReaders.finalCursor run
  have finish := HintQueueReaders.finalCursor_done run
  let fixed := HintOccupancy.sourceTableFor ctx.source.host.io.hints entries data (HintOccupancy.sourceEncodable_of_admissible run)
  let dynamic := HintOccupancy.freshFor execution.1.1 native readers collected data final.1
  let added := [fixed,dynamic]
  have fixedOK := HintOccupancy.sourceTableFor_checked run entries data
  have reg : added.map Table.component = extra ctx := by
    change [fixed.component,dynamic.component] = _
    rw [show fixed.component = _ from fixedOK.1]; rfl
  let retagged := (preserved ctx).symm.transport base
  let full := (appended ctx).extend retagged added reg
  have paid := HintOccupancy.occupancy_checked execution.1.1 native readers collected finish data
  have ticket := HintOccupancy.ticket_checked execution.1.1 native readers collected data final.1
  have ticketCells := prefix_ledger ctx base data cells
  have fixedSilent : fixed.interactionsWith nodeTicket.toRaw = [] := by
    apply fixed.interactionsWith_nil_of_channel_not_mem
    rw [show fixed.component = _ from fixedOK.1]
    change nodeTicket.toRaw ∉ [(channel (p := SP1Prime)).toRaw]
    intro mem
    exact (by decide : "sp1.native.hint_suffix_node" ≠ "sp1.native.hint_suffix_occupancy") (congrArg RawChannel.name (List.mem_singleton.mp mem))
  have tick : full.interactionsWith nodeTicket.toRaw = HintOccupancy.tickets entries ++ dynamic.interactionsWith nodeTicket.toRaw := by
    rw [(appended ctx).extend_ledger]
    simp only [added,List.flatMap_cons,List.flatMap_nil,List.append_nil,fixedSilent,List.nil_append]
    exact congrArg (· ++ _) ticketCells
  have occ : full.interactionsWith channel.toRaw = fixed.interactionsWith channel.toRaw ++ dynamic.interactionsWith channel.toRaw := by
    rw [(appended ctx).extend_ledger,no_prior_occupancies ctx retagged,List.nil_append]
    simp only [added,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have original (ch) (m : ch ∈ (prior ctx).channels) : full.interactionsWith ch = base.interactionsWith ch :=
    prepend_silent ctx base added reg ch m
  have computedFull : SparseTape.compileHintPeaks? ctx events = some full :=
    SparseTape.compileHintPeaks?_of_allocation execution preset computed collected
  refine ⟨full,computedFull,⟨((appended ctx).extend_publicInput ..).trans (((preserved ctx).symm.publicInput base).trans old.header),?_,?_,?_,?_⟩,?_⟩
  · apply (appended ctx).extend_constraints _ _ reg (lookupFree ctx) ((preserved ctx).symm.constraints _ old.constraints)
    intro t mem
    rcases List.mem_cons.mp mem with rfl | last
    · exact fixedOK.2.1
    · obtain rfl := List.mem_singleton.mp last
      exact (HintOccupancy.freshFor_checked execution.1.1 native readers collected finish data).1
  · rw [original _ (show Channels.byteChannel.toRaw ∈ (prior ctx).channels by
      rw [prior_channels]; unfold withCumulativeResources; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (spatial_byte_registered ctx))))]
    exact old.byteSites
  · rw [original _ (show Channels.programChannel.toRaw ∈ (prior ctx).channels by
      rw [prior_channels]; unfold withCumulativeResources; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (spatial_program_registered ctx))))]
    exact old.programSites
  · intro ch m
    rw [original _ (show ch ∈ (prior ctx).channels by rw [prior_channels]; exact fundedChannels_registered ctx m)]
    exact old.channels ch m
  · intro ch m
    rcases List.mem_cons.mp m with rfl | last
    · rw [tick]; exact ⟨ticket.fits,ticket.signed⟩
    · obtain rfl := List.mem_singleton.mp last
      rw [occ]; exact ⟨paid.fits,paid.signed⟩

end SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
