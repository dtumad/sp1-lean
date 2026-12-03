import SP1Clean.Export.SnapshotMembershipCapacity
import SP1Clean.Export.SpatialReadLedgerRegistry
import SP1Clean.Export.WriteSupervisorInventory

/-! # Physical participants in the four snapshot membership protocols

In each address space the unique dynamic reader precedes the immutable bank. The
source reader carries its additional gap multiplicity; the target reader is the checker.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.SnapshotMembership

open Circuit Air.Flat Semantics Machine Soundness TraceGen Channels
open WriteSourceRegistry WriteObservationAssembly WriteProbe WriteProbe.AccessInventory
private abbrev F := ZMod SP1Prime
private abbrev finish (ctx : InstalledAssembly.Context) := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints

/-- Physical reader and bank positions in the ordered and spatial registries. -/
def clientIndex (closing ram : Bool) := if closing then WriteMixedFixedResources.position (.check ram) else if ram then 1 else 0
/-- The regenerated fixed-bank role selected at each endpoint. -/
def bankRole (closing : Bool) : SnapshotClients.Role := if closing then .target else .source
/-- Position of the immutable bank belonging to this reader. -/
def bankIndex (closing ram : Bool) := WriteMixedFixedResources.position ((bankRole closing).resource ram)

private def quiet (k : String) (c : Component F) := !(c.circuit.channels.map RawChannel.name).contains k

private theorem silent {ctx : InstalledAssembly.Context} {closing ram : Bool} {c : Component F}
    (off : quiet (name closing ram) c = true) : channel ctx closing ram ∉ c.circuit.channels := by
  intro used
  have same := List.mem_map_of_mem (f := RawChannel.name) used
  rw [channel_name] at same
  change (!_) = true at off
  rw [List.contains_iff_mem.mpr same] at off
  contradiction

private def names := [name false false,name false true,name true false,name true true]

private def quietAll (c : Component F) := (c.circuit.channels.map RawChannel.name).all (!names.contains ·)

private theorem all_silent {ctx : InstalledAssembly.Context} {closing ram : Bool} {c : Component F}
    (off : quietAll c = true) : channel ctx closing ram ∉ c.circuit.channels := by
  intro used
  have found := List.all_eq_true.mp off _ (List.mem_map_of_mem (f := RawChannel.name) used)
  rw [channel_name] at found
  cases closing <;> cases ram <;> contradiction

private theorem ordinary (id : Source) : quietAll (original (p := SP1Prime) id) = true := by
  cases id with
  | ordinary chip => cases chip <;> rfl
  | host f => cases f with
    | ecall => rfl
    | word last => cases last <;> rfl
  | refresh => rfl
  | finalizer ram => cases ram <;> rfl

private theorem control (id : WriteMixedControlTables.Index) : quietAll (WriteMixedControlTables.component id) = true := by
  rcases id with _ | _ | _ | _ | _ | (_|_) <;> rfl

private theorem host (id : WriteMixedHostTables.Index) : quietAll (WriteMixedHostTables.component id) = true := by
  rcases id with ⟨d, _ | s⟩ | i
  · cases d <;> rfl
  · cases d <;> rfl
  · fin_cases i <;> rfl

private theorem byte (id : ByteProviderDemand.Id) : quietAll (ByteProviderDemand.component (p := SP1Prime) id) = true := by
  rcases id with op | width
  · cases op <;> rfl
  · rfl

private theorem fixed (ctx : InstalledAssembly.Context) (closing ram : Bool) (id : WriteMixedFixedResources.Index)
    (nc : WriteMixedFixedResources.position id ≠ clientIndex closing ram)
    (nb : WriteMixedFixedResources.position id ≠ bankIndex closing ram) :
    channel ctx closing ram ∉ (WriteMixedFixedResources.component ctx.image ctx.source ctx.target id).circuit.channels := by
  cases id with
  | program =>
    apply all_silent
    change ((FixedProgramProvider.Preprocessed.circuit (p := SP1Prime) ctx.image).channels.map RawChannel.name).all _ = true
    rw [FixedProgramProvider.Preprocessed.circuit_channels]
    rfl
  | hint word => cases word <;> exact all_silent rfl
  | permission fixed =>
    cases fixed <;> apply all_silent
    all_goals change ((_ :: _).all (!names.contains ·)) = true
    all_goals change (((ctx.image.writePermissionTable (p := SP1Prime)).name :: _).all _) = true
    all_goals rw [ProgramImage.writePermissionTable]; rfl
  | check target | final target | initial target =>
    cases target <;> cases closing <;> cases ram <;> first
      | exact False.elim (nc rfl)
      | exact False.elim (nb rfl)
      | apply silent; first | rfl | change (!( [(ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name].contains _)) = true; rw [MemorySnapshot.registerTable]; rfl

private theorem original_scope (ctx : InstalledAssembly.Context) {n : ℕ} (inside : 6 ≤ n)
    (closing ram : Bool) (nc : n ≠ clientIndex closing ram) (nb : n ≠ bankIndex closing ram)
    {c : Component F} (atSlot : (base ctx.image ctx.source ctx.target (finish ctx)).tables[n]? = some c) :
    channel ctx closing ram ∉ c.circuit.channels := by
  exact supervisorCases inside atSlot
    (fun i c => i ≠ clientIndex closing ram → i ≠ bankIndex closing ram → channel ctx closing ram ∉ c.circuit.channels)
    (fun id _ _ => all_silent (ordinary id)) (fun id _ _ => all_silent (host id))
    (fixed ctx closing ram) (fun id _ _ => all_silent (control id)) (fun i _ _ => all_silent (byte _)) nc nb

/-- Ordered gap replacement leaves all physical component positions after its six-table boundary intact. -/
theorem after_source_prefix (ctx : InstalledAssembly.Context) {n : ℕ} (h : 6 ≤ n) :
    (OrderedGaps.assembly ctx).tables[n]? = (NativeShard.assembly ctx).tables[n]? := by
  rw [OrderedGaps.boundary_layout,List.getElem?_append_right (by change 3 ≤ n; omega)]
  change (OrderedGaps.finalComponents ++ (NativeShard.assembly ctx).tables.drop 6)[n-3]? = _
  rw [List.getElem?_append_right (by change 3 ≤ n-3; omega),List.getElem?_drop]
  congr 1
  change 6 + (n - 3 - 3) = n
  omega

private theorem early (ctx : InstalledAssembly.Context) (closing ram : Bool) (i : Fin 6) (nc : i.val ≠ clientIndex closing ram)
    (c : Component F) (located : (OrderedGaps.assembly ctx).tables[i.val]? = some c) :
    channel ctx closing ram ∉ c.circuit.channels := by
  let s := ctx.source.sail.memorySnapshot
  have head : ((OrderedGaps.assembly ctx).tables.take 6)[i.val]? = some c := by rw [List.getElem?_take_of_lt i.isLt,located]
  rw [OrderedGaps.boundary_layout] at head
  change (([OrderedMemoryGapProviders.component s .registers,OrderedMemoryGapProviders.component s .ram,
    OrderedMemoryGapProviders.component s .terminal] ++ (OrderedGaps.finalComponents ++ _)).take 6)[i.val]? = some c at head
  fin_cases i <;> simp only [OrderedGaps.finalComponents,List.cons_append,List.nil_append,List.take_succ_cons,List.take_zero,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at head <;> subst c
  all_goals cases closing <;> cases ram <;> first
    | exact False.elim (nc rfl)
    | exact all_silent rfl
    | apply silent; first | rfl | change (!((ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name :: _).contains _) = true; rw [MemorySnapshot.registerTable]; rfl

/-- Every physical table outside the registered reader and its bank is silent. -/
theorem outside (ctx : InstalledAssembly.Context) {n : ℕ} (closing ram : Bool)
    (nc : n ≠ clientIndex closing ram) (nb : n ≠ bankIndex closing ram)
    {c : Component F} (located : (OrderedGaps.assembly ctx).tables[n]? = some c) :
    channel ctx closing ram ∉ c.circuit.channels := by
  by_cases inside : n < 6
  · exact early ctx closing ram ⟨n,inside⟩ nc c located
  rw [after_source_prefix ctx (by omega),original_components] at located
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
    cases pos : sourceAt n with
    | none => exact original_scope ctx (by omega) closing ram nc nb found
    | some id =>
      intro used
      rcases publisher_channels id used with old | added
      · exact all_silent (ordinary id) old
      · exact (ne_of_apply_ne RawChannel.name (by rw [channel_name]; cases closing <;> cases ram <;> decide)) added
  · rw [List.append_assoc,List.getElem?_append_right (by omega)] at located
    rcases List.mem_append.mp (List.mem_of_getElem? located) with obs | decl
    · have all : (tables ctx.source ctx.target).all quietAll = true := rfl
      exact all_silent (List.all_eq_true.mp all _ obs)
    · obtain rfl := List.mem_singleton.mp decl
      exact all_silent rfl

private theorem core_silent {ch : RawChannel F} (closing ram : Bool) (named : ch.name = name closing ram) (env : Environment F) :
    (LocalCore.boundaryVerifier (p := SP1Prime)).circuitOperations.interactionValuesWith ch env = [] := by
  rw [Operations.interactionValuesWith,List.map_eq_nil_iff]
  apply List.filter_eq_nil_iff.mpr
  intro a used eq
  simp only [decide_eq_true_eq] at eq
  have seen := List.mem_map_of_mem (f := fun a : AbstractInteraction F => a.channel.name) used
  change a.channel.name ∈ _ at seen
  rw [eq,named] at seen
  simp only [LocalCore.boundaryVerifier,sp1StateVerifierProgram,OrderedBoundaryVerifier.verifierProgram,
    Verifier.Program.circuitOperations,Verifier.Program.operations,Verifier.ofInteractions,sp1StateVerifierMain,
    OrderedBoundaryVerifier.main, circuit_norm] at seen
  cases closing <;> cases ram <;> revert seen <;> exact of_decide_eq_true rfl

/-- Snapshot membership is checked in the physical tables; the public verifier has no
membership message on any of the four private channels. -/
theorem verifier (ctx : InstalledAssembly.Context) (closing ram : Bool) (env : Environment F) :
    (OrderedGaps.assembly ctx).verifierOperations.interactionValuesWith (channel ctx closing ram) env = [] := by
  let ch : RawChannel F := channel ctx closing ram
  let pre := preprocessing ctx.image ctx.source ctx.target (finish ctx)
  let orig := HostFinalMemory.Installed (p := SP1Prime) ctx.image ctx.source ctx.target (finish ctx)
  have away (c : RawChannel F) (ne : c.name ≠ name closing ram) : c ≠ ch :=
    ne_of_apply_ne RawChannel.name (by change c.name ≠ (channel ctx closing ram).name; rw [channel_name]; exact ne)
  have core : ch ∈ HostLocalCore.registry (p := SP1Prime) ctx.image ctx.source
      (HintReadWordChip.stateChannel.toRaw :: HostFinalMemory.sourceChannels ctx.target.sail.memorySnapshot) := by
    cases closing <;> cases ram
    · exact List.mem_of_getElem? (i := 5) rfl
    · exact List.mem_of_getElem? (i := 6) rfl
    · exact List.mem_of_getElem? (i := 25) rfl
    · exact List.mem_of_getElem? (i := 26) rfl
  have inPre : ch ∈ pre.channels := by
    cases closing <;> cases ram
    · exact List.mem_of_getElem? (i := 25) rfl
    · exact List.mem_of_getElem? (i := 26) rfl
    · exact List.mem_of_getElem? (i := 45) rfl
    · exact List.mem_of_getElem? (i := 46) rfl
  rw [public_verifier_values ctx ch env inPre (away _ (by cases closing <;> cases ram <;> decide)) (away _ (by cases closing <;> cases ram <;> decide))]
  change (HostObserved.ensemble ctx.image ctx.source ctx.target (finish ctx)).verifierOperations.interactionValuesWith ch env = []
  rw [HostObserved.verifier_interactions,ite_eq_right (away _ (by cases closing <;> cases ram <;> decide)).symm,List.append_nil]
  change ((SailBoundary.checker ctx.source ctx.target).install orig).verifierOperations.interactionValuesWith ch env = []
  rw [PublicVerifier.install_verifier_interactions_of_mem _ orig env _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ core)))]
  rw [show orig.verifierOperations.interactionValuesWith ch env = _ from HostFinalMemory.verifier_core_values core
    (HostHintQueueBoundary.boundary_silent _ (away _ (by cases closing <;> cases ram <;> decide)).symm
      (away _ (by cases closing <;> cases ram <;> decide)).symm (away _ (by cases closing <;> cases ram <;> decide)).symm
      (away _ (by cases closing <;> cases ram <;> decide)).symm)
    (away _ (by cases closing <;> cases ram <;> decide)).symm env]
  exact core_silent closing ram (channel_name ctx closing ram) env

/-- Registered immutable bank or target checker, after widening the source prefix. -/
theorem after_boundary (ctx : InstalledAssembly.Context) (role : SnapshotClients.Role) (ram : Bool) :
    (OrderedGaps.assembly ctx).tables[WriteMixedFixedResources.position (role.resource ram)]? =
      some (WriteMixedFixedResources.component ctx.image ctx.source ctx.target (role.resource ram)) := by
  rw [after_source_prefix ctx (by cases role <;> cases ram <;> decide)]
  exact SnapshotClients.registered ctx role ram

/-- Widened source reader at its original zero-based register or RAM index. -/
theorem source_at (ctx : InstalledAssembly.Context) (ram : Bool) :
    (OrderedGaps.assembly ctx).tables[clientIndex false ram]? =
      some (OrderedMemoryGapProviders.component ctx.source.sail.memorySnapshot (if ram then .ram else .registers)) := by
  rw [OrderedGaps.boundary_layout]; cases ram <;> rfl

end SP1Clean.Export.NativeShard.SpatialReads.SnapshotMembership
