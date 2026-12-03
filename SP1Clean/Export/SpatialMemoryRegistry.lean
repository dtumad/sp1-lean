import SP1Clean.Export.FinalMemoryLedgerRegistry
import SP1Clean.Export.MixedPhysicalMemorySides
import SP1Clean.Export.SpatialOriginalSlots

/-! # Complete physical scope of the unified Memory ledger

The verifier, other original tables and the observation tail are silent. The source and
finalizer banks, the 29 transfer families, and the checkpoint's legacy zero-weight
row enumerate all physical SP1Memory sites.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.MemoryFunding
open Circuit Air.Flat Channels Semantics Soundness Machine TraceGen FormalModel.Shard
open WriteProbe WriteProbe.AccessInventory WriteSourceRegistry WriteObservationAssembly
private abbrev F := ZMod SP1Prime
private abbrev bus := (memoryChannel (p := SP1Prime)).toRaw
private abbrev finish (ctx : InstalledAssembly.Context) := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints

/-- The complete set of positions on the original spatial memory channel. -/
def reads (n : ℕ) : Bool := n == 0 || n == 1 || n == 57 || (sourceAt n).isSome

private def excludes (c : Component F) : Prop := bus ∉ c.circuit.channels
private theorem byName {c : Component F} (excluded : bus.name ∉ c.circuit.channels.map RawChannel.name) : excludes c :=
  fun seen => excluded (List.mem_map_of_mem seen)
private theorem byArity {c : Component F} (excluded : bus.arity ∉ c.circuit.channels.map RawChannel.arity) : excludes c :=
  fun seen => excluded (List.mem_map_of_mem seen)

private theorem fixed (ctx : InstalledAssembly.Context) (id : WriteMixedFixedResources.Index) :
    excludes (WriteMixedFixedResources.component ctx.image ctx.source ctx.target id) := by
  cases id with
  | program =>
    apply byName
    change bus.name ∉ (FixedProgramProvider.Preprocessed.circuit (p := SP1Prime) ctx.image).channels.map RawChannel.name
    rw [FixedProgramProvider.Preprocessed.circuit_channels]
    decide
  | hint word => cases word <;> exact byName (of_decide_eq_true rfl)
  | permission fixed | check fixed | final fixed | initial fixed =>
    cases fixed <;> first
      | exact byArity (of_decide_eq_true rfl)
      | exact byName (of_decide_eq_true rfl)

private theorem byte (id : ByteProviderDemand.Id) : excludes (ByteProviderDemand.component (p := SP1Prime) id) := by
  rcases id with op | width
  · cases op <;> exact byName (of_decide_eq_true rfl)
  · exact byName (of_decide_eq_true rfl)

private theorem hosts (id : WriteMixedHostTables.Index) : excludes (WriteMixedHostTables.component id) := by
  rcases id with ⟨d, _ | s⟩ | i
  · cases d <;> exact byName (of_decide_eq_true rfl)
  · cases d <;> exact byName (of_decide_eq_true rfl)
  · fin_cases i <;> exact byName (of_decide_eq_true rfl)

private theorem controls (id : WriteMixedControlTables.Index) (off : reads (WriteMixedControlTables.position id) = false) :
    excludes (WriteMixedControlTables.component id) := by
  rcases id with _ | _ | _ | _ | _ | (_|_) <;> first | contradiction | exact byName (of_decide_eq_true rfl)

private theorem sources_off (id : Source) (off : reads (position id) = false) : excludes (original id) := by
  simp [reads,sourceAt_position] at off

private theorem absent {n : ℕ} (off : reads n = false) : sourceAt n = none := by
  cases choice : sourceAt n with
  | none => rfl
  | some id => simp [reads,choice] at off

private theorem early_slot (ctx : InstalledAssembly.Context) (i : Fin 6) (off : reads i.val = false) {c : Component F}
    (located : (OrderedGaps.assembly ctx).tables[i.val]? = some c) : excludes c := by
  let s := ctx.source.sail.memorySnapshot
  have head : ((OrderedGaps.assembly ctx).tables.take 6)[i.val]? = some c := by rw [List.getElem?_take_of_lt i.isLt,located]
  rw [OrderedGaps.boundary_layout] at head
  change (([OrderedMemoryGapProviders.component s .registers, OrderedMemoryGapProviders.component s .ram,
    OrderedMemoryGapProviders.component s .terminal] ++ (OrderedGaps.finalComponents ++ _)).take 6)[i.val]? = some c at head
  fin_cases i
  all_goals first
    | exact False.elim (Bool.noConfusion (show true = false from off))
    | simp only [OrderedGaps.finalComponents,List.cons_append,List.nil_append,List.take_succ_cons,List.take_zero,
        List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at head
      subst c
      exact byName (of_decide_eq_true rfl)

section
attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly WriteSourceRegistry.base WriteSourceRegistry.withSources

/-- All positions outside the enumerated Memory families exclude the channel syntactically. -/
theorem outside (ctx : InstalledAssembly.Context) {n : ℕ} (off : reads n = false) {c : Component F}
    (located : (OrderedGaps.assembly ctx).tables[n]? = some c) : excludes c := by
  by_cases early : n < 6
  · exact early_slot ctx ⟨n,early⟩ off located
  rw [SnapshotMembership.after_source_prefix ctx (by omega), original_components] at located
  let src := withSources ctx.image ctx.source ctx.target (finish ctx)
  let orig := base ctx.image ctx.source ctx.target (finish ctx)
  have size : orig.tables.length = 98 := base_length ..
  have count : src.tables.length = 98 := (sameRows ctx.image ctx.source ctx.target (finish ctx)).length.symm.trans size
  change ((src.tables ++ tables ctx.source ctx.target) ++ [_])[n]? = some c at located
  by_cases first : n < 98
  · rw [List.getElem?_append_left (by rw [List.length_append]; omega),List.getElem?_append_left (by omega),
      show src.tables = orig.tables.mapIdx decorate from WriteSourceRegistry.tables_eq ..,List.getElem?_mapIdx] at located
    obtain ⟨prior,found,rfl⟩ := Option.map_eq_some_iff.mp located
    unfold decorate
    rw [absent off]
    exact supervisorCases (by omega) found (fun i c => reads i = false → excludes c)
      sources_off (fun id _ => hosts id) (fun id _ => fixed ctx id) controls (fun i _ => byte _) off
  · rw [List.append_assoc,List.getElem?_append_right (by omega)] at located
    rcases List.mem_append.mp (List.mem_of_getElem? located) with obs | decl
    · have all : (tables ctx.source ctx.target).all (fun c => !(c.circuit.channels.map RawChannel.name).contains bus.name) = true := rfl
      apply byName
      simpa using List.all_eq_true.mp all _ obs
    · obtain rfl := List.mem_singleton.mp decl
      exact byName (of_decide_eq_true rfl)

end

private theorem in_pre (ctx : InstalledAssembly.Context) :
    bus ∈ (preprocessing ctx.image ctx.source ctx.target (finish ctx)).channels := by
  have used : bus ∈ (base ctx.image ctx.source ctx.target (finish ctx)).channels := by
    apply (base ctx.image ctx.source ctx.target (finish ctx)).tables_channels _
      (List.mem_of_getElem? (original_at ctx.image ctx.source ctx.target (finish ctx) .refresh))
    repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  change bus ∈ WriteObservationAssembly.channels ++ (withSources ctx.image ctx.source ctx.target (finish ctx)).channels
  rw [channels_eq]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ used)

/-- SP1Memory is originally registered and the public verifier contributes zero occurrences. -/
theorem registered (ctx : InstalledAssembly.Context) : bus ∈ (NativeShard.assembly ctx).channels := by
  unfold NativeShard.assembly
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (in_pre ctx)))

theorem verifier (ctx : InstalledAssembly.Context) (env : Environment F) :
    (OrderedGaps.assembly ctx).verifierOperations.interactionValuesWith bus env = [] := by
  let pre := preprocessing ctx.image ctx.source ctx.target (finish ctx)
  let observed := HostFinalMemory.Installed (p := SP1Prime) ctx.image ctx.source ctx.target (finish ctx)
  have core : bus ∈ HostLocalCore.registry (p := SP1Prime) ctx.image ctx.source (HintReadWordChip.stateChannel.toRaw ::
      HostFinalMemory.sourceChannels ctx.target.sail.memorySnapshot) := by
    simp [HostLocalCore.registry,LocalCore.baseEnsemble,sp1Ensemble_channels]
  have inObserved : bus ∈ observed.channels := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ core))
  have inPre : bus ∈ pre.channels := in_pre ctx
  rw [public_verifier_values ctx bus env inPre (ne_of_apply_ne RawChannel.name (by decide)) (ne_of_apply_ne RawChannel.name (by decide))]
  change (HostObserved.ensemble ctx.image ctx.source ctx.target (finish ctx)).verifierOperations.interactionValuesWith bus env = []
  rw [HostObserved.verifier_interactions,ite_eq_right (ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl)),List.append_nil]
  change ((SailBoundary.checker ctx.source ctx.target).install observed).verifierOperations.interactionValuesWith bus env = []
  rw [PublicVerifier.install_verifier_interactions_of_mem _ _ _ _ inObserved]
  have quiet : bus ∉ (HostHintQueueBoundary.boundary ctx.source (finish ctx) ctx.target.host).circuit.channels := by
    intro mem
    apply (show "SP1Memory" ∉ (HostHintQueueBoundary.boundaryChannels (p := SP1Prime)).map RawChannel.name by decide)
    exact List.mem_map_of_mem (HostHintQueueBoundary.boundary_channels_subset _ _ _ mem)
  rw [show observed.verifierOperations.interactionValuesWith bus env = _ from
    HostFinalMemory.verifier_core_values core quiet (ne_of_apply_ne RawChannel.name (by decide)) env]
  have old := LocalCore.verifier_memory_silent (p := SP1Prime) ctx.image ctx.source env
  rw [LocalCore.ensemble,PublicVerifier.install_verifier_interactions_of_mem _ _ _ _ (by simp [LocalCore.baseEnsemble,sp1Ensemble_channels])] at old
  exact old

/-- The original post-boundary and finalizer source indices in the 118-table registry. -/
def index (id : Source) : Fin 118 := ⟨position id,(publisherIndex id).isLt.trans (by decide)⟩

/-- The physical table at an ordered-shard position. -/
def atIndex {ctx : InstalledAssembly.Context} (w : EnsembleWitness (OrderedGaps.assembly ctx)) (i : Fin 118) : Table F :=
  w.tables[i.val]'(by rw [← w.same_length, OrderedGaps.table_count]; exact i.isLt)

private theorem filter_silent {α β : Type} (ids : List α) (keep : α → Bool) (f : α → List β)
    (silent : ∀ i ∈ ids, keep i = false → f i = []) : ids.flatMap f = (ids.filter keep).flatMap f := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have rest := ih (fun j h => silent j (List.mem_cons_of_mem _ h))
    cases h : keep i <;> simp only [List.filter_cons,h,↓reduceIte,Bool.false_eq_true,List.flatMap_cons,rest]
    rw [silent i List.mem_cons_self h,List.nil_append]

/-- Reordering the literal non-silent slots into the two boundary pairs, checkpoint,
and mixed interior preserves every evaluated occurrence. -/
theorem participants {ctx : InstalledAssembly.Context} (w : EnsembleWitness (OrderedGaps.assembly ctx)) :
    let entries := ([0,index (.finalizer false),1,index (.finalizer true),57] : List (Fin 118)) ++ MixedPhysicalMemory.interior.map index
    (w.interactionsWith bus).Perm (entries.flatMap (fun i => (atIndex w i).interactionsWith bus)) := by
  intro entries
  have size := w.same_length.symm.trans (OrderedGaps.table_count ctx)
  have rows : (List.finRange 118).map (atIndex w) = w.tables := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, size]
    intro i _ _
    simp only [List.getElem_map,List.getElem_finRange,atIndex,Fin.val_cast]
  have silent (i : Fin 118) (_ : i ∈ List.finRange 118) (off : reads i.val = false) :
      (atIndex w i).interactionsWith bus = [] := by
    apply Table.interactionsWith_nil_of_channel_not_mem
    apply outside ctx off
    have cell : w.tables[i.val]? = some (atIndex w i) := List.getElem?_eq_getElem (by omega)
    rw [← w.tables_map_component,List.getElem?_map,cell,Option.map_some]
  have same : ((List.finRange 118).filter fun i => reads i.val).Perm entries := by decide
  change (w.verifierInteractionsWith bus ++ w.tables.flatMap _).Perm _
  rw [show w.verifierInteractionsWith bus = [] from verifier ctx _,List.nil_append,← rows,List.flatMap_map,
    filter_silent _ _ _ silent]
  exact same.flatMap_right _

end SP1Clean.Export.NativeShard.SpatialReads.MemoryFunding
