import SP1Clean.Export.SpatialProgramRegistry
import SP1Clean.Export.MixedInstructionCapacity

/-! # Physical Program fetches on the spatial shard

The generated fixed ROM, instruction fetchers, and optional checkpoint padding account for
the entire Program ledger after event and cumulative accounting. Its occurrence bound uses
the committed image and the actual routed event tape.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard Channels
open WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary WriteSourceRegistry WriteObservationAssembly
private abbrev F := ZMod SP1Prime
private abbrev program := (programChannel (p := SP1Prime)).toRaw
variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}

private def prefixPosition (i : Fin 98) : Fin 120 := ⟨i.val,i.isLt.trans (by decide)⟩

private theorem prefix_ledger (w : EnsembleWitness (assembly ctx)) (i : Fin 98) (afterBoundary : 3 ≤ i.val)
    (generated : Table F)
    (registered : (base ctx.image ctx.source ctx.target (HostHintQueueBoundary.initial ctx.target.host.io.hints)).tables[i.val]? = some generated.component)
    (cells : (w.tables.map Table.table)[i.val]? = some generated.table) :
    (spatialTable w (prefixPosition i)).interactionsWith program = generated.interactionsWith program := by
  have size : i.val < w.tables.length := by rw [← w.same_length,table_count]; omega
  have found : w.tables[i.val]? = some (spatialTable w (prefixPosition i)) := List.getElem?_eq_getElem size
  have atSlot : (assembly ctx).tables[i.val]? = some (spatialTable w (prefixPosition i)).component := by
    rw [← w.tables_map_component,List.getElem?_map,found,Option.map_some]
  rw [List.getElem?_map,found,Option.map_some] at cells
  exact spatial_original_ledger ctx i afterBoundary _ generated atSlot registered (Option.some.inj cells) program
    (ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl))

variable (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)
private abbrev bounds := preset.trans InstalledAssembly.fixedProviderPreset_le_native
private abbrev release : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
  ⟨execution.1.1.mono (bounds preset),execution.1.2⟩

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  ProgramCounterInstallation.compile CumulativeInstallation.compile install OrderedGaps.withSnapshots fundedWitness

/-- Physical Program occurrences on the same final witness, including the optional
zero-multiplicity legacy pull and all independently padded ROM and instruction rows. -/
theorem compiled_program_geometry (block added : List (Table F)) (roles extra) :
    let run := release (ctx := ctx) execution preset
    let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
    let src := WriteMixedSourceTables.sourcesForKeys run routed data hint keys
    let initial := fundedWitness (ctx := ctx) execution (bounds preset) routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extra
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full := CumulativeInstallation.compile (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes
    let rom := MixedProgramFetches.table run.1 routed data
    let fetches := (WriteMixedSourceTables.instructionFetchers src).flatMap (·.interactionsWith program)
    let checkpoint := (MixedHaltPadding.table ctx.source ctx.target data).interactionsWith program
    (full.interactionsWith program).Perm ((rom.interactionsWith program ++ fetches) ++ checkpoint) ∧
      (full.interactionsWith program).length ≤ 2^29 + 2^22 + 1 ∧
      ∀ msg, balanceOf (full.interactionsWith program) msg = balanceOf fetches msg -
        balanceOf ((MixedProgramFetches.messages run.1 routed).map programChannel.pulledValue) msg := by
  intro run keys src initial ordered spatial event full rom fetches checkpoint
  have reg := spatial_program_registered ctx
  have kept : full.interactionsWith program = spatial.interactionsWith program :=
    (CumulativeInstallation.compile_prior (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes program
      (List.mem_cons_of_mem _ reg)).trans
      (ProgramCounterInstallation.prior_ledger (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events program reg)
  have installed (i : Fin 98) : (spatial.tables.map Table.table)[i.val]? = (ordered.tables.map Table.table)[i.val]? :=
    install_original ctx ordered block added roles extra i.val i.isLt
  have retained (i : Fin 98) (later : 6 ≤ i.val) (other : SnapshotClients.roleAt i.val = none) :
      (spatial.tables.map Table.table)[i.val]? = (initial.tables.map Table.table)[i.val]? :=
    (installed i).trans (OrderedGaps.retained_arrays ctx run.1 routed data hint packets initial i.val later other)
  obtain ⟨romCells,haltCells⟩ := fundedWitness_program_arrays (ctx := ctx) execution (bounds preset) routed data hint packets prepared
  let finish := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  have romRows : (spatialTable spatial 6).interactionsWith program = rom.interactionsWith program :=
    prefix_ledger spatial 6 (by decide) rom (program_at ctx.image ctx.source ctx.target finish)
      ((retained 6 (by decide) (by decide)).trans romCells)
  have haltRows : (spatialTable spatial 57).interactionsWith program = checkpoint :=
    prefix_ledger spatial 57 (by decide) _ (halt_at ctx.image ctx.source ctx.target finish)
      ((retained 57 (by decide) (by decide)).trans haltCells)
  have fetchRow (id : Source) (later : 3 ≤ position id) :
      (spatialTable spatial (prefixPosition (publisherIndex id))).interactionsWith program = (src id).interactionsWith program := by
    apply prefix_ledger spatial (publisherIndex id) later
    · exact (original_at ctx.image ctx.source ctx.target finish id).trans
        (congrArg some (WriteMixedSourceTables.sourcesForKeys_registered run routed data hint keys id).symm)
    · exact (installed (publisherIndex id)).trans
        (OrderedGaps.source_arrays (ctx := ctx) execution (bounds preset) routed data hint packets prepared id)
  have ordinary := List.flatMap_congr (l := InstructionChipId.all) (fun id _ =>
    fetchRow (.ordinary id) (by change 3 ≤ 7 + _; omega))
  have ecall : (spatialTable spatial 58).interactionsWith program = (src (.host .ecall)).interactionsWith program :=
    fetchRow (.host .ecall) (by decide)
  have perm : (full.interactionsWith program).Perm ((rom.interactionsWith program ++ fetches) ++ checkpoint) := by
    rw [kept,spatial_program_ledger]
    simp only [fetches,WriteMixedSourceTables.instructionFetchers,List.flatMap_cons,List.flatMap_append,
      List.flatMap_map,List.flatMap_nil,List.append_nil,List.append_assoc,romRows,haltRows,ecall]
    change List.Perm (_ ++ ((InstructionChipId.all.flatMap (fun id =>
      (spatialTable spatial (prefixPosition (publisherIndex (.ordinary id)))).interactionsWith program)) ++ (checkpoint ++ _))) _
    rw [ordinary]
    exact (List.perm_append_comm.append_left _).append_left _
  refine ⟨perm,?_,?_⟩
  · have reserved := (WriteMixedSourceTables.instruction_reservation routed data hint keys execution.1 preset).1
    have one : checkpoint.length ≤ 1 := by
      dsimp only [checkpoint]
      rw [MixedHaltPadding.program_ledger]
      split <;> decide
    rw [perm.length_eq,List.length_append]
    exact Nat.add_le_add reserved one
  · intro msg
    have zero : balanceOf checkpoint msg = 0 := by
      dsimp only [checkpoint]
      rw [MixedHaltPadding.program_ledger]
      split
      · rw [balanceOf_cons]
        simp [Channel.pulledIfValue,Interaction.signedMult,balanceOf]
      · rfl
    have funded := (MixedProgramFetches.funded run.1 routed data).2.2.2 msg
    change balanceOf (rom.interactionsWith program ++ _) msg = 0 at funded
    rw [balanceOf_append] at funded
    rw [balanceOf_perm perm,balanceOf_append,balanceOf_append,zero,add_zero]
    linear_combination funded

end SP1Clean.Export.NativeShard.SpatialReads
