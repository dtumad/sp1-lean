import SP1Clean.Export.SpatialReadLedgerRegistry
import SP1Clean.Export.SpatialOriginalSlots
import SP1Clean.Export.NativeMixedEventCounter
import SP1Clean.Export.WriteReplayChannels
import SP1Clean.Export.WriteSupervisorInventory

/-! # Physical scope of the Program channel on the spatial shard

The decoded ROM, 25 ordinary families, checkpoint HALT row and ECALL are the
only possible Program sites. The public verifier reads other channels.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard Channels
open WriteSourceRegistry WriteObservationAssembly WriteProbe.AccessInventory

private abbrev F := ZMod SP1Prime
private abbrev program := (programChannel (p := SP1Prime)).toRaw
private abbrev finish (ctx : InstalledAssembly.Context) := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints

private def readsProgram (n : ℕ) : Bool := (6 ≤ n && n < 32) || n == 57 || n == 58

private def excludes (c : Component F) : Prop := program ∉ c.circuit.channels

private theorem by_name {c : Component F} (excluded : program.name ∉ c.circuit.channels.map RawChannel.name) : excludes c :=
  fun seen => excluded (List.mem_map_of_mem seen)

private theorem by_arity {c : Component F} (excluded : program.arity ∉ c.circuit.channels.map RawChannel.arity) : excludes c :=
  fun seen => excluded (List.mem_map_of_mem seen)

private theorem fixed_scope (ctx : InstalledAssembly.Context) (id : WriteMixedFixedResources.Index)
    (off : readsProgram (WriteMixedFixedResources.position id) = false) :
    excludes (WriteMixedFixedResources.component ctx.image ctx.source ctx.target id) := by
  cases id <;> first | contradiction | rename_i ram; cases ram <;> exact by_arity (of_decide_eq_true rfl)

private theorem host_scope (id : WriteMixedHostTables.Index) : excludes (WriteMixedHostTables.component id) := by
  rcases id with ⟨d, _ | s⟩ | i
  · cases d <;> apply by_name <;> exact of_decide_eq_true rfl
  · cases d <;> apply by_name <;> exact of_decide_eq_true rfl
  · fin_cases i <;> apply by_name <;> exact of_decide_eq_true rfl

private theorem control_scope (id : WriteMixedControlTables.Index)
    (off : readsProgram (WriteMixedControlTables.position id) = false) : excludes (WriteMixedControlTables.component id) := by
  rcases id with _ | _ | _ | _ | _ | (_|_) <;> first | contradiction | apply by_name; exact of_decide_eq_true rfl

private theorem source_scope (id : Source) (off : readsProgram (position id) = false) : excludes (original id) := by
  rcases id with id | family | _ | ram
  · cases id <;> contradiction
  · cases family with
    | ecall => contradiction
    | word last => cases last <;> apply by_name <;> exact of_decide_eq_true rfl
  · apply by_name; exact of_decide_eq_true rfl
  · cases ram <;> apply by_name <;> exact of_decide_eq_true rfl

private theorem bank_scope (id : ByteProviderDemand.Id) : excludes (ByteProviderDemand.component (p := SP1Prime) id) := by
  rcases id with op | width
  · cases op <;> apply by_name <;> exact of_decide_eq_true rfl
  · apply by_name; exact of_decide_eq_true rfl

private theorem original_scope (ctx : InstalledAssembly.Context) {n : ℕ} (inside : 6 ≤ n)
    (off : readsProgram n = false) {c : Component F} (atSlot : (base ctx.image ctx.source ctx.target (finish ctx)).tables[n]? = some c) : excludes c := by
  exact supervisorCases inside atSlot (fun i c => readsProgram i = false → excludes c)
    source_scope (fun id _ => host_scope id) (fixed_scope ctx) control_scope (fun i _ => bank_scope _) off

private theorem outside (ctx : InstalledAssembly.Context) {n : ℕ}
    (off : readsProgram n = false) {c : Component F} (located : (assembly ctx).tables[n]? = some c) : excludes c := by
  by_cases early : n < 6
  · rw [(appended ctx).tables,List.getElem?_append_left (by rw [OrderedGaps.table_count]; omega),
      OrderedGaps.boundary_layout] at located
    let initial := OrderedGaps.sourceIds.map (OrderedMemoryGapProviders.component (p := SP1Prime) ctx.source.sail.memorySnapshot)
    change (initial ++ (_ ++ _))[n]? = some c at located
    have three : initial.length = 3 := rfl
    by_cases first : n < 3
    · rw [List.getElem?_append_left (by omega)] at located
      obtain ⟨id,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? located)
      intro used
      rcases OrderedGaps.provider_channels _ id used with prior | gap
      · have subset := SnapshotMemoryEnsemble.view_channels_subset (p := SP1Prime) ctx.source.sail.memorySnapshot id prior
        simp [program,programChannel,byteChannel,memoryChannel,OrderedBoundary.channel,SnapshotMemoryEnsemble.channelName,
          StaticTable.channel,InitialMemoryLookup.membership,MemorySnapshot.registerTable,StaticTable.ofRows,Channel.toRaw] at subset
      · exact (ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl)) gap
    · rw [List.getElem?_append_right (by omega),three,List.getElem?_append_left (show n-3 < OrderedGaps.finalComponents.length by change n-3 < 3; omega)] at located
      have mem := List.mem_of_getElem? located
      change c ∈ [_,_,_] at mem
      rcases List.mem_cons.mp mem with rfl | rest
      · apply by_name; exact of_decide_eq_true rfl
      rcases List.mem_cons.mp rest with rfl | last
      · apply by_name; exact of_decide_eq_true rfl
      obtain rfl := List.mem_singleton.mp last
      apply by_name; exact of_decide_eq_true rfl
  by_cases ordered : n < 118
  · rw [(appended ctx).tables, List.getElem?_append_left (by rwa [OrderedGaps.table_count])] at located
    rcases ordered_component_cases ctx (by omega) located with found | ⟨id, pos, rfl⟩ | observer | rfl
    · exact original_scope ctx (by omega) off found
    · intro used
      rcases publisher_channels id used with original | added
      · exact (source_scope id (pos ▸ off)) original
      · exact (ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl)) added
    · apply by_name
      have absent : program.name ∉ (tables ctx.source ctx.target).flatMap (fun c => c.circuit.channels.map RawChannel.name) := of_decide_eq_true rfl
      exact fun used => absent (List.mem_flatMap.mpr ⟨c,observer,used⟩)
    · apply by_name
      exact of_decide_eq_true rfl
  · rw [(appended ctx).tables,List.getElem?_append_right (by rw [OrderedGaps.table_count]; omega)] at located
    have mem := List.mem_of_getElem? located
    change c ∈ [_,_] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · intro used
      change program ∈ [_,_,_] at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with fixed | gap | version
      · exact (ne_of_apply_ne RawChannel.arity (of_decide_eq_true rfl)) fixed
      · exact (ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl)) gap
      · exact (ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl)) version
    · obtain rfl := List.mem_singleton.mp tail
      apply by_arity
      exact of_decide_eq_true rfl

/-- The fixed ROM itself registers Program on every spatial layout. -/
theorem spatial_program_registered (ctx : InstalledAssembly.Context) : program ∈ (assembly ctx).channels := by
  let rom := programSlot ctx
  apply (assembly ctx).tables_channels _ (List.getElem_mem rom.index.isLt)
  rw [rom.component_eq]
  change program ∈ (FixedProgramProvider.Preprocessed.circuit (p := SP1Prime) ctx.image).channels
  rw [FixedProgramProvider.Preprocessed.circuit_channels]
  exact List.mem_cons_self

private theorem verifier_no_program (ctx : InstalledAssembly.Context) (env : Environment F) :
    (assembly ctx).verifierOperations.interactionValuesWith program env = [] := by
  let pre := preprocessing ctx.image ctx.source ctx.target (finish ctx)
  let observed := HostFinalMemory.Installed (p := SP1Prime) ctx.image ctx.source ctx.target (finish ctx)
  have core : program ∈ HostLocalCore.registry (p := SP1Prime) ctx.image ctx.source (HintReadWordChip.stateChannel.toRaw ::
      HostFinalMemory.sourceChannels ctx.target.sail.memorySnapshot) := by
    simp [program,HostLocalCore.registry,LocalCore.baseEnsemble,sp1Ensemble_channels]
  have inObserved : program ∈ observed.channels := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ core))
  have inPre : program ∈ pre.channels := by
    let rom := TableSlot.ofGetElem? (program_at ctx.image ctx.source ctx.target (finish ctx))
    have used : program ∈ (base ctx.image ctx.source ctx.target (finish ctx)).channels := by
      apply (base ctx.image ctx.source ctx.target (finish ctx)).tables_channels _ (List.getElem_mem rom.index.isLt)
      rw [rom.component_eq]
      change program ∈ (FixedProgramProvider.Preprocessed.circuit (p := SP1Prime) ctx.image).channels
      rw [FixedProgramProvider.Preprocessed.circuit_channels]
      exact List.mem_cons_self
    exact List.mem_append_right _ (List.mem_cons_of_mem _ used)
  rw [show (assembly ctx).verifierOperations.interactionValuesWith program env = _ from
    public_verifier_values ctx program env inPre (ne_of_apply_ne RawChannel.name (by decide)) (ne_of_apply_ne RawChannel.name (by decide))]
  change (HostObserved.ensemble ctx.image ctx.source ctx.target (finish ctx)).verifierOperations.interactionValuesWith program env = []
  rw [HostObserved.verifier_interactions,ite_eq_right (ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl)),List.append_nil]
  change ((SailBoundary.checker ctx.source ctx.target).install observed).verifierOperations.interactionValuesWith program env = []
  rw [PublicVerifier.install_verifier_interactions_of_mem _ _ _ _ inObserved]
  have absent : program ∉ (HostHintQueueBoundary.boundary ctx.source (finish ctx) ctx.target.host).circuit.channels := by
    intro mem
    apply (show "SP1Program" ∉ (HostHintQueueBoundary.boundaryChannels (p := SP1Prime)).map RawChannel.name by decide)
    exact List.mem_map_of_mem (HostHintQueueBoundary.boundary_channels_subset _ _ _ mem)
  rw [show observed.verifierOperations.interactionValuesWith program env = _ from
    HostFinalMemory.verifier_core_values core absent (ne_of_apply_ne RawChannel.name (by decide)) env]
  have quiet := LocalCore.verifier_program_silent (p := SP1Prime) ctx.image ctx.source env
  rw [LocalCore.ensemble, PublicVerifier.install_verifier_interactions_of_mem _ _ _ _ (by simp [LocalCore.baseEnsemble,sp1Ensemble_channels])] at quiet
  exact quiet

private theorem filter_silent {α β : Type*} (ids : List α) (keep : α → Bool) (ledger : α → List β)
    (silent : ∀ i ∈ ids, keep i = false → ledger i = []) : ids.flatMap ledger = (ids.filter keep).flatMap ledger := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have after := ih (fun j m => silent j (List.mem_cons_of_mem _ m))
    cases test : keep i <;> simp only [List.filter_cons,test,↓reduceIte,Bool.false_eq_true,List.flatMap_cons,after]
    rw [silent i List.mem_cons_self test,List.nil_append]

/-- A physical position among the 120 spatial tables, before the two resource installations. -/
def spatialTable {ctx : InstalledAssembly.Context} (w : EnsembleWitness (assembly ctx)) (i : Fin 120) : Table F :=
  w.tables[i.val]'(by rw [← w.same_length,table_count]; exact i.isLt)

private def ordinaryPosition (id : InstructionChipId) : Fin 120 :=
  ⟨position (.ordinary id),(publisherIndex (.ordinary id)).isLt.trans (by decide)⟩

/-- In physical order, every Program occurrence is in the fixed ROM, the ordinary
instruction tables, the legacy HALT padding table, or the genuine syscall instruction. -/
theorem spatial_program_ledger {ctx : InstalledAssembly.Context} (w : EnsembleWitness (assembly ctx)) :
    w.interactionsWith program =
      (spatialTable w 6 :: InstructionChipId.all.map (fun id => spatialTable w (ordinaryPosition id)) ++
        [spatialTable w 57,spatialTable w 58]).flatMap (·.interactionsWith program) := by
  have size := w.same_length.symm.trans (table_count ctx)
  have rows : (List.finRange 120).map (spatialTable w) = w.tables := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_finRange,size]
    intro n within _
    simp only [List.getElem_map,List.getElem_finRange,spatialTable,Fin.val_cast]
  have scope (i : Fin 120) (_ : i ∈ List.finRange 120) (off : readsProgram i.val = false) :
      (spatialTable w i).interactionsWith program = [] := by
    apply Table.interactionsWith_nil_of_channel_not_mem
    apply outside ctx off
    have present : w.tables[i.val]? = some (spatialTable w i) := List.getElem?_eq_getElem (by rw [size]; exact i.isLt)
    rw [← w.tables_map_component,List.getElem?_map,present,Option.map_some]
  have selected : (List.finRange 120).filter (fun i => readsProgram i.val) =
      (6 : Fin 120) :: InstructionChipId.all.map ordinaryPosition ++ [57,58] := by decide
  change w.verifierInteractionsWith program ++ w.tables.flatMap _ = _
  rw [show w.verifierInteractionsWith program = [] from verifier_no_program ctx _,List.nil_append,← rows,List.flatMap_map,
    filter_silent _ _ _ scope,selected]
  simp only [List.flatMap_cons,List.flatMap_append,List.flatMap_map,List.flatMap_nil]

end SP1Clean.Export.NativeShard.SpatialReads
