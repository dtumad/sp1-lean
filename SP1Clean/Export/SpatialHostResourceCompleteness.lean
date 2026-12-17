module

public import SP1Clean.Export.SparseSpatialByte
public import SP1Clean.Export.SpatialChannelCount
public import SP1Clean.Export.SpatialHostCompiledInputs
import SP1Clean.Export.SpatialProgramRegistry

/-! # Reusing the funded spatial witness for both host resource counters

The accumulator reads its input cells from the original HINT_READ and WRITE
tables after the compiler has populated the physical Byte providers.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard
private abbrev charge (ctx : InstalledAssembly.Context) := CumulativeBudget.chargeChannel (p := SP1Prime) (names ctx)
private abbrev state (ctx : InstalledAssembly.Context) := CumulativeBudget.stateChannel (p := SP1Prime) (names ctx)

variable (ctx : InstalledAssembly.Context)

/-- Both resource verifiers use the same ordered registry of physical channels. -/
theorem channels_eq : (assembly ctx).channels = (withCumulativeResources ctx).channels := rfl

attribute [local irreducible] SpatialReads.assembly NativeShard.assembly ByteFunding.replace

/-- The 121 event-counted arrays after the Byte providers have been funded. -/
@[expose] noncomputable def fundedBase (w : EnsembleWitness (base ctx))
    (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx (accountReads w))) : EnsembleWitness (base ctx) :=
  CumulativeInstallation.project _ (dispatchSlot ctx) (ByteFunding.replace ctx (accountReads w) typed)

/-- The original dispatch and HINT handler (and every other original nonprovider slot)
keep all their authentic cells across Byte funding and removal of the read accumulator. -/
theorem fundedBase_cells (w : EnsembleWitness (base ctx))
    (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx (accountReads w)))
    (i : Fin (base ctx).tables.length) (outside : i.val < 32 ∨ 55 ≤ i.val) :
    ((fundedBase ctx w typed).tables.map Table.table)[i.val]? = (w.tables.map Table.table)[i.val]? := by
  let counted := accountReads w
  let old := ByteFunding.replace ctx counted typed
  let prior := fundedBase ctx w typed
  have hp : i.val < prior.tables.length := prior.same_length ▸ i.isLt
  have ho : i.val < old.tables.length := by
    rw [← old.same_length,withCumulativeResources_count]
    exact i.isLt.trans_le ((withEventCounter_count ctx).le.trans (by decide))
  have cells := CumulativeInstallation.project_rows (base ctx) (dispatchSlot ctx) old i
  have projected : (prior.tables.map Table.table)[i.val]? = (old.tables.map Table.table)[i.val]? := by
    rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem hp,List.getElem?_eq_getElem ho,Option.map_some,Option.map_some]
    exact congrArg some cells
  have original : (counted.tables.map Table.table)[i.val]? = (w.tables.map Table.table)[i.val]? := by
    change ((CumulativeInstallation.compile (base ctx) (dispatchSlot ctx) w ctx.limits.readBytes).tables.map Table.table)[i.val]? = _
    rw [CumulativeInstallation.compile_arrays,List.getElem?_append_left (by rw [List.length_map,← w.same_length]; exact i.isLt)]
  exact projected.trans ((ByteFunding.slot_arrays ctx counted typed i.val outside).trans original)

/-- The data viewed by a retained original table slot agrees before and after Byte funding. -/
theorem funded_slot_cells {c : Component SP1Field} (w : EnsembleWitness (base ctx))
    (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx (accountReads w)))
    (slot : TableSlot (base ctx).tables c) (outside : slot.index.val < 32 ∨ 55 ≤ slot.index.val) :
    (slot.table w).table = (slot.table (fundedBase ctx w typed)).table := by
  let prior := fundedBase ctx w typed
  have cells := fundedBase_cells ctx w typed slot.index outside
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem (prior.same_length ▸ slot.index.isLt),
    List.getElem?_eq_getElem (w.same_length ▸ slot.index.isLt),Option.map_some,Option.map_some] at cells
  exact (Option.some.inj cells).symm

private theorem assemble_funding (old : EnsembleWitness (withCumulativeResources ctx)) (w : EnsembleWitness (assembly ctx))
    (paid : CompilerFunding ctx old) (header : w.publicInput = old.publicInput) (constraints : w.Constraints)
    (prior : ∀ ch ∈ (base ctx).channels, w.interactionsWith ch = old.interactionsWith ch)
    (meters : ∀ ch ∈ [(charge ctx).toRaw,(state ctx).toRaw], (Balance.logUp (F := SP1Field)).fits (w.interactionsWith ch).length ∧
      LogUpBalanced (w.interactionsWith ch)) : CompilerFunding ctx w := by
  have byteReg : Channels.byteChannel.toRaw ∈ (base ctx).channels := List.mem_cons_of_mem _ (spatial_byte_registered ctx)
  have programReg : Channels.programChannel.toRaw ∈ (base ctx).channels := List.mem_cons_of_mem _ (spatial_program_registered ctx)
  refine ⟨header.trans paid.header,constraints,?_,?_,?_⟩
  · rw [prior Channels.byteChannel.toRaw byteReg]
    exact paid.byteSites
  · rw [prior Channels.programChannel.toRaw programReg]
    exact paid.programSites
  · intro ch listed
    have registered := fundedChannels_registered ctx listed
    rcases List.mem_cons.mp registered with rfl | rest
    · exact meters _ (by simp)
    rcases List.mem_cons.mp rest with rfl | original
    · exact meters _ (by simp)
    rw [prior ch original]
    exact paid.channels ch listed

/-- Rebuild Byte counts from the posted spatial witness before constructing its shared
WRITE and HINT_READ resource tables. -/
@[expose] def fundHost? (w : EnsembleWitness (base ctx)) : Option (EnsembleWitness (assembly ctx)) := do
  let paid ← ByteFunding.replace? ctx (accountReads w)
  compile? ctx (CumulativeInstallation.project (base ctx) (dispatchSlot ctx) paid)

/-- Byte funding leaves both host readers unchanged. The same input bounds therefore
certify the two resource tables produced by the data-only compiler. -/
theorem fundHost?_of_inputs (w : EnsembleWitness (base ctx))
    (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx (accountReads w))) (original : CompilerInputs ctx w) :
    ∃ inputs : CompilerInputs ctx (fundedBase ctx w typed),
      fundHost? ctx w = some (compile ctx (fundedBase ctx w typed) inputs) := by
  have inputs : CompilerInputs ctx (fundedBase ctx w typed) := original.of_rows
    (funded_slot_cells ctx w typed (dispatchSlot ctx) (Or.inr (by change 55 ≤ 106; decide)))
    (funded_slot_cells ctx w typed (hintSlot ctx) (Or.inr (by change 55 ≤ 63; decide)))
  refine ⟨inputs,?_⟩
  simp only [fundHost?,ByteFunding.replace?_of_readers ctx (accountReads w) typed,Bind.bind,Option.bind_some]
  exact compile?_of_inputs ctx (fundedBase ctx w typed) inputs

/-- Compile the two-resource ensemble from the same event-counted spatial data. -/
@[expose] def resourceWitness? {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) : Option (EnsembleWitness (assembly ctx)) :=
  (countedWitness? execution preset).bind (fundHost? ctx)

/-- Every release execution in the physical preset constructs a witness at its canonical
header on the two-resource verifier. All 123 tables satisfy their constraints and
every named channel, including both keyed resource ledgers, balances and fits. The
outgoing allocation seal retains its genuine state through both funding operations. -/
theorem compiled_sealed_witness {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    let run := execution.1.1.mono (InstalledAssembly.nativeBounds preset)
    ∃ w : EnsembleWitness (assembly ctx), resourceWitness? ctx execution preset = some w ∧ CompilerFunding ctx w ∧
      ((w.tables.map Table.table)[109]?) = some (HostHintSnapshot.Seal.tableFor ctx.target.host.io.hints
        (WriteObservationAssembly.outgoingState (ctx := ctx) run) (.empty SP1Field)).table ∧
      AllocatorOrigin run (.empty SP1Field) ((w.tables.map Table.table)[114]?) := by
  intro run
  let data := ProverData.empty SP1Field
  let hint := ProverHint.empty SP1Field
  obtain ⟨mixed,route,packets,_,original,b,computed,rows⟩ := SpatialReads.compiled (ctx := ctx) execution preset data hint
  let typed := rows.byteReaders
  let old := ByteFunding.replace ctx (accountReads original) typed
  let prior := fundedBase ctx original typed
  obtain ⟨inputs,computedHost⟩ := fundHost?_of_inputs ctx original typed (compiled_inputs (ctx := ctx) execution preset rows)
  let whole := compile ctx prior inputs
  have paid : CompilerFunding ctx old := rows.funding execution preset route
  have free : LookupFree (base ctx).tables :=
    ProgramCounterInstallation.assembly_lookupFree _ _ _ _ (spatial_lookupFree ctx)
  have valid : prior.Constraints := CumulativeInstallation.project_constraints (base ctx) (dispatchSlot ctx) old free paid.constraints
  obtain ⟨checked,charges,states⟩ := compile_checked ctx prior inputs valid
  have sealCells : (whole.tables.map Table.table)[109]? = some (HostHintSnapshot.Seal.tableFor ctx.target.host.io.hints
      (WriteObservationAssembly.outgoingState (ctx := ctx) run) data).table := by
    rw [show whole.tables.map Table.table = _ from compile_arrays ctx prior inputs,List.getElem?_append_left (by
      rw [List.length_map,← prior.same_length,withEventCounter_count]; decide)]
    exact (fundedBase_cells ctx original typed ⟨109,by rw [withEventCounter_count]; decide⟩ (Or.inr (by change 55 ≤ 109; decide))).trans rows.outgoingSeal
  have nodeCells : AllocatorOrigin run data ((whole.tables.map Table.table)[114]?) := by
    rw [show whole.tables.map Table.table = _ from compile_arrays ctx prior inputs,List.getElem?_append_left (by
      rw [List.length_map,← prior.same_length,withEventCounter_count]; decide),
      fundedBase_cells ctx original typed ⟨114,by rw [withEventCounter_count]; decide⟩ (Or.inr (by change 55 ≤ 114; decide))]
    exact rows.allocatorOrigin
  have compiled : resourceWitness? ctx execution preset = some whole := by
    rw [resourceWitness?,computed rfl rfl,Option.bind_some]
    exact computedHost
  refine ⟨whole,compiled,assemble_funding ctx old whole paid
    ((compile_header ctx prior inputs).trans (CumulativeInstallation.project_header (base ctx) (dispatchSlot ctx) old))
    checked (fun ch m => (compile_prior ctx prior inputs ch m).trans
      (CumulativeInstallation.project_ledger (base ctx) (dispatchSlot ctx) old ch m)) ?_,sealCells,nodeCells⟩
  intro ch used
  rcases List.mem_cons.mp used with rfl | m
  · exact ⟨charges.fits,charges.signed⟩
  obtain rfl := List.mem_singleton.mp m
  exact ⟨states.fits,states.signed⟩

/-- Every release execution in the physical preset constructs a witness at its canonical
header on the two-resource verifier. All 123 tables satisfy their constraints and
every named channel, including both keyed resource ledgers, balances and fits. -/
theorem compiled_witness {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ w : EnsembleWitness (assembly ctx), CompilerFunding ctx w := by
  obtain ⟨w,_,paid,_⟩ := compiled_sealed_witness ctx execution preset
  exact ⟨w,paid⟩

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
