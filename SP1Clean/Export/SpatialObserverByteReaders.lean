import SP1Clean.Export.SpatialObserverByteRegistry
import SP1Clean.Proofs.Completeness.WriteQuietByteCost

/-! # Byte reader provenance of the generated spatial observer

The replaced packet roles use the newly compiled point and quiet block. Every
retained observer role reads the original generated array at its old index. The
immutable declaration, quiet source and resource tables carry no Byte traffic.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteObservationAssembly
open WriteProbe WriteProbe.AccessInventory
private abbrev F := ZMod SP1Prime
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw

private theorem after_fixed {n : ℕ} (after : 98 ≤ n) : SnapshotClients.roleAt n = none := by
  unfold SnapshotClients.roleAt
  cases got : WriteMixedFixedResources.indexAt n with
  | none => rfl
  | some id =>
    have size : WriteMixedFixedResources.position id < 98 := by
      cases id <;> first | decide | rename_i b; cases b <;> decide
    have same := WriteMixedFixedResources.position_of_indexAt got
    omega

private theorem block_reads {ctx : InstalledAssembly.Context} (b : Block) {original : Source → Table F} {reg}
    (cert : b.Certified ctx original reg) : WriteByteConsumers.Reads (b.previous.flatMap (·.interactionsWith byte)) := by
  intro i used
  obtain ⟨t,seen,read⟩ := List.mem_flatMap.mp used
  have member : t.component ∈ tables ctx.source ctx.target := by
    have inside : t.component ∈ packetComponents := cert.previous_roles ▸ List.mem_map_of_mem seen
    exact List.mem_of_mem_take (show t.component ∈ (tables ctx.source ctx.target).take 5 from inside)
  have valid := cert.rows t (List.mem_append_left _ seen)
  apply WriteByteConsumers.of_table t _ valid.2 (observer_byte_direction t.component member) i read
  exact fun row present => observer_byte_requirements _ _ _ member _ (valid.1 row present)

private theorem extra_silent {ctx : InstalledAssembly.Context} (b : Block) {original : Source → Table F} {reg}
    (cert : b.Certified ctx original reg) : b.added.flatMap (·.interactionsWith byte) = [] := by
  have roles := cert.added_roles
  change [b.opening.component,b.fixed.component] = [_,_] at roles
  obtain ⟨opening,rest⟩ := List.cons.inj roles
  have fixed := (List.cons.inj rest).1
  have zero := QuietOpening.no_byte ctx.source.sail.memory b.opening opening
  have other : b.fixed.interactionsWith byte = [] := by
    apply b.fixed.interactionsWith_nil_of_channel_not_mem
    rw [fixed]
    change byte ∉ [(QuietOpening.source ctx.source.sail.memory).channel.toRaw]
    intro used
    exact (of_decide_eq_true rfl : byte.arity ≠ (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).channel.toRaw.arity)
      (congrArg RawChannel.arity (List.mem_singleton.mp used))
  simp only [Block.added,List.flatMap_cons,List.flatMap_nil,zero,other,List.nil_append]

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)} (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

attribute [local irreducible] OrderedGaps.assembly NativeShard.assembly SpatialReads.assembly
  OrderedGaps.withSnapshots fundedWitness WriteSourceRegistry.base WriteObservationAssembly.preprocessing

private theorem retained_ledger :
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets initial
    (ordered.tables.drop 103).flatMap (·.interactionsWith byte) = (suffix.drop 5).flatMap (·.interactionsWith byte) := by
  intro initial ordered
  have size : ordered.tables.length = 118 := ordered.same_length.symm.trans (OrderedGaps.table_count ctx)
  have length : suffix.length = 19 := (List.length_map ..).symm.trans (congrArg List.length prepared.registered)
  suffices equal : (ordered.tables.drop 103).map (·.interactionsWith byte) = (suffix.drop 5).map (·.interactionsWith byte) ++ [[]] by
    change ((ordered.tables.drop 103).map _).flatten = ((suffix.drop 5).map _).flatten
    rw [equal,List.flatten_append,List.flatten_cons,List.flatten_nil,List.nil_append,List.append_nil]
  apply List.ext_getElem
  · simp only [List.length_map,List.length_drop,List.length_append,List.length_cons,List.length_nil,size,length]
  intro n left right
  have within : n < (ordered.tables.drop 103).length := by simpa only [List.length_map] using left
  let t := (ordered.tables.drop 103)[n]
  let pos := 103 + n
  let k := 5 + n
  have short : n < 15 := by simpa only [List.length_drop,size] using within
  have inside : pos < ordered.tables.length := by dsimp [pos]; omega
  have actual : ordered.tables[pos]? = some t := by
    rw [List.getElem?_eq_getElem inside]
    exact congrArg some (by unfold t; rw [List.getElem_drop])
  have origin : 98 + k = pos := by dsimp [pos,k]; omega
  have role := congrArg (fun cs : List (Component F) => cs[k]?) (observer_suffix_components ctx ordered)
  simp only [List.getElem?_map,List.getElem?_drop,origin,actual,Option.map_some] at role
  rw [List.getElem_map]
  change t.interactionsWith byte = _
  by_cases old : k < 19
  · have inSuffix : k < suffix.length := length ▸ old
    let before := suffix[k]'inSuffix
    have posBefore : suffix[k]? = some before := List.getElem?_eq_getElem inSuffix
    rw [List.getElem?_append_left (show k < (tables ctx.source ctx.target).length from old),← prepared.registered,
      List.getElem?_map,posBefore,Option.map_some] at role
    have generated : (initial.tables.map Table.table)[98+k]? = some before.table := by
      unfold initial fundedWitness
      apply assembled_suffix_cells (ctx := ctx) (i := k) execution data
      rw [List.getElem?_map,posBefore,Option.map_some]
    have same := OrderedGaps.retained_arrays ctx (execution.1.1.mono bounds) routed data hint packets initial pos
      (by dsimp [pos]; omega) (after_fixed (by dsimp [pos]; omega))
    change (ordered.tables.map Table.table)[pos]? = _ at same
    rw [← origin] at same
    have cells := same.trans generated
    rw [origin,List.getElem?_map,actual,Option.map_some] at cells
    have eq := Table.interactionsWith_eq_of_rows t before byte (Option.some.inj cells) (by rw [Option.some.inj role])
    rw [List.getElem_append_left (by simp only [List.length_map,List.length_drop,length]; dsimp [k] at old; omega),
      List.getElem_map,List.getElem_drop]
    exact eq
  · have last : k = 19 := by dsimp [k] at *; omega
    rw [last,List.getElem?_append_right (show (tables ctx.source ctx.target).length ≤ 19 from le_rfl)] at role
    change some t.component = some (CommitmentDeclaration.source ctx.commitments) at role
    have silent : t.interactionsWith byte = [] := by
      apply t.interactionsWith_nil_of_channel_not_mem
      rw [Option.some.inj role]
      change byte ∉ [CommitmentDeclaration.channel.toRaw]
      intro used
      exact (by decide : byte.name ≠ (CommitmentDeclaration.channel (p := SP1Prime)).toRaw.name)
        (congrArg RawChannel.name (List.mem_singleton.mp used))
    rw [List.getElem_append_right (by simp only [List.length_map,List.length_drop,length]; dsimp [k] at last; omega)]
    have index : n - ((suffix.drop 5).map (·.interactionsWith byte)).length = 0 := by
      simp only [List.length_map,List.length_drop,length]; omega
    simpa only [index,List.getElem_cons_zero] using silent

/-- Every physical Byte site after slot 97 comes from the five replacement roles or
a retained original observer. The 14 retained arrays cover dispatch and allocation. -/
theorem compiled_observer_byte_ledger (b : Block) {original : Source → Table F} {reg} (cert : b.Certified ctx original reg) :
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets initial
    let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    let event : EnsembleWitness (withEventCounter ctx) := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    (full.tables.drop 98).flatMap (·.interactionsWith byte) =
      b.previous.flatMap (·.interactionsWith byte) ++ (suffix.drop 5).flatMap (·.interactionsWith byte) := by
  intro initial ordered spatial event full
  rw [show (full.tables.drop 98).flatMap (·.interactionsWith byte) = _ from resource_byte_tail ctx spatial]
  have size : (ordered.tables.take 98).length = 98 := by
    simp only [List.length_take,← ordered.same_length,OrderedGaps.table_count]; rfl
  change ((spatial.tables.drop 98).map (·.interactionsWith byte)).flatten = _
  rw [List.map_drop]
  dsimp only [spatial,install]
  rw [EnsembleWitness.ofTables_tables,withDerivedData_tableLedgers]
  change ((((ordered.tables.take 98 ++ (b.previous ++ ordered.tables.drop 103)) ++ b.added).map
    (·.interactionsWith byte)).drop 98).flatten = _
  rw [List.append_assoc,List.map_append,List.drop_left' (by rwa [List.length_map])]
  change ((b.previous ++ ordered.tables.drop 103) ++ b.added).flatMap (·.interactionsWith byte) = _
  rw [List.flatMap_append,List.flatMap_append,extra_silent b cert,List.append_nil]
  rw [show (ordered.tables.drop 103).flatMap (·.interactionsWith byte) = _ from
    retained_ledger execution bounds routed data hint packets prepared]

/-- The actual cumulative compiler retains genuine requests on all verifier sites and
every slot after the original 98. The provider counts can be computed from these reads
together with the compiled original clients, including all padding occurrences. -/
theorem compiled_observer_byte_reads (b : Block) {original : Source → Table F} {reg} (cert : b.Certified ctx original reg) :
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets initial
    let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    let event : EnsembleWitness (withEventCounter ctx) := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    WriteByteConsumers.Reads (full.verifierInteractionsWith byte ++ (full.tables.drop 98).flatMap (·.interactionsWith byte)) := by
  intro initial ordered spatial event full i used
  rcases List.mem_append.mp used with publicRow | tableRow
  · have header : full.publicInput = ctx.header :=
      (CumulativeInstallation.compile_header _ _ event _).trans ((ProgramCounterInstallation.compile_publicInput _ _ _ spatial _).trans
        ((install_header ctx ordered _ _ _ _).trans ((OrderedGaps.withSnapshots_publicInput ctx _ _ _ _ _ initial).trans
        (fundedWitness_rows (ctx := ctx) execution bounds routed data hint packets prepared).1)))
    exact verifier_byte_reads full (header ▸ ((releaseStatementExecution_iff ctx.commitments).mp execution).1.headerSpecs.1) i publicRow
  · rw [show (full.tables.drop 98).flatMap (·.interactionsWith byte) = _ from
      compiled_observer_byte_ledger execution bounds routed data hint packets prepared b cert] at tableRow
    rcases List.mem_append.mp tableRow with packet | old
    · exact block_reads b cert i packet
    · obtain ⟨t,member,read⟩ := List.mem_flatMap.mp old
      exact prepared.byteReads i (List.mem_flatMap.mpr ⟨t,List.mem_of_mem_drop member,read⟩)

end SP1Clean.Export.NativeShard.SpatialReads
