module

public import SP1Clean.Export.SpatialRetainedLedgers
import SP1Clean.Proofs.Completeness.OrderedMemoryGapCapacity
public import SP1Clean.Export.CheckedLedger
import SP1Clean.Soundness.HostFinalMemoryDeclarations
import ToClean.Air.TableEvaluation

/-! # The two ordered Memory walks on the spatial witness

The incoming and outgoing walks visit the same sorted register and RAM keys. Their
two verifier endpoints, padded provider rows and terminal give the exact occurrence count.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary WriteObservationAssembly OrderedMemoryGapProviders

/-- The incoming and final Memory inventories each have their own ordered channel. -/
inductive MemoryOrder
  | initial
  | final

namespace MemoryOrder

/-- The name used by the physical ordered register, RAM and terminal components. -/
@[expose] def name : MemoryOrder → String
  | .initial => SnapshotMemoryEnsemble.channelName
  | .final => OrderedFinalProvider.channelName

/-- Full raw channel including the four-limb order cursor. -/
abbrev channel (k : MemoryOrder) := (OrderedBoundary.channel (p := SP1Prime) k.name).toRaw

private def quiet (k : MemoryOrder) (c : Component SP1Field) : Bool :=
  !(c.circuit.channels.map RawChannel.name).contains k.name

private theorem silent {k : MemoryOrder} {c : Component SP1Field} (off : quiet k c = true) : k.channel ∉ c.circuit.channels := by
  intro used
  have named : (c.circuit.channels.map RawChannel.name).contains k.name = true :=
    List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)
  change (!_) = true at off
  rw [named] at off
  contradiction

private theorem core_tail (k : MemoryOrder) (image : ProgramImage) (source : ExecutionSnapshot)
    (i : ℕ) (after : 6 ≤ i) (c : Component SP1Field) (atSlot : (LocalCore.tables image source)[i]? = some c) :
    k.channel ∉ c.circuit.channels := by
  have inside (n : ℕ) (h : n ≤ i) : c ∈ (LocalCore.tables (p := SP1Prime) image source).drop n := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨i-n,by rw [List.getElem?_drop,Nat.add_sub_of_le h]; exact atSlot⟩
  cases k with
  | initial => exact LocalCore.afterSourceTables_silent image source c (inside 3 (by omega))
  | final =>
    apply LocalCore.afterFinalTables_silent image source c
    have tail := inside 6 after
    rw [LocalCore.tables,LocalCore.afterSourceTables,NativeCore.afterInitialTables_eq,List.append_assoc,
      List.drop_append,(by rfl : 6 - ((SnapshotMemoryEnsemble.inventory (p := SP1Prime) source.sail.memorySnapshot).views.map (·.component)).length = 3)] at tail
    exact tail

open WriteSourceRegistry WriteProbe.AccessInventory in
private theorem supervisor_tail (k : MemoryOrder) (image : ProgramImage) (source target : ExecutionSnapshot) (finish : HostHintQueue.State SP1Field)
    (i : ℕ) (after : 6 ≤ i) (c : Component SP1Field) (atSlot : (base image source target finish).tables[i]? = some c) :
    k.channel ∉ c.circuit.channels := by
  have inside := (List.getElem?_eq_some_iff.mp atSlot).1
  rw [base_length] at inside
  by_cases ordinary : 7 ≤ i ∧ i < 32
  · let j : Fin InstructionChipId.all.length := ⟨i-7,by change i-7 < 25; omega⟩
    let id := InstructionChipId.all[j.val]
    have pos : position (.ordinary id) = i := by
      change 7 + InstructionChipId.all.idxOf InstructionChipId.all[j.val] = i
      rw [InstructionChipId.all_nodup.idxOf_getElem j]; dsimp only [j]; omega
    have found := original_at image source target finish (.ordinary id)
    rw [pos,atSlot] at found
    rw [Option.some.inj found]
    cases k <;> cases id <;> exact silent rfl
  by_cases early : i < 61
  · by_cases special : i = 57 ∨ i = 58
    · rcases special with rfl | rfl
      · rw [halt_at] at atSlot
        cases Option.some.inj atSlot; cases k <;> exact silent rfl
      · rw [show (base image source target finish).tables[58]? = _ from original_at image source target finish (.host .ecall)] at atSlot
        cases Option.some.inj atSlot; cases k <;> exact silent rfl
    rw [retained_core_at _ _ _ _ _ early (by omega) (by omega) (by omega) (by omega) (by omega)] at atSlot
    exact core_tail k image source i after c atSlot
  by_cases host : i < 94
  · by_cases guards : i < 63
    · have alternatives : i = 61 ∨ i = 62 := by omega
      rcases alternatives with rfl | rfl
      · rw [show (base image source target finish).tables[61]? = _ from WriteMixedFixedResources.registered_at image source target finish (.permission false)] at atSlot
        cases Option.some.inj atSlot
        apply silent
        change (!((image.writePermissionTable (p := SP1Prime)).name :: _).contains k.name) = true
        rw [ProgramImage.writePermissionTable]; cases k <;> rfl
      · rw [show (base image source target finish).tables[62]? = _ from WriteMixedFixedResources.registered_at image source target finish (.permission true)] at atSlot
        cases Option.some.inj atSlot
        apply silent
        change (!((image.writePermissionTable (p := SP1Prime)).name :: _).contains k.name) = true
        rw [ProgramImage.writePermissionTable]; cases k <;> rfl
    rw [WriteSourceRegistry.retained_at _ _ _ _ i (by omega) host (by omega),HostFinalMemory.beforeChecks,HostLocalCore.tables,
      List.getElem?_append_right (by rw [List.length_set,ProtectedLocalCore.tables_length]; omega),List.length_set,ProtectedLocalCore.tables_length] at atSlot
    let hosts : List (Component SP1Field) := (HostHintReadHandoff.receiver :: HostCallReceivers.available).map (·.component) ++
      (HostHintReadHandoff.wordResources ++ HostHintReadLocal.sourceResources source.host.io.hints)
    change hosts[i-63]? = some c at atSlot
    have all : hosts.all (quiet k) = true := by cases k <;> rfl
    exact silent (List.all_eq_true.mp all c (List.mem_of_getElem? atSlot))
  let j : Fin 4 := ⟨i-94,by omega⟩
  rw [show i = 94+j.val by dsimp only [j]; omega,target_check_at] at atSlot
  have all : (FinalMemoryChecks.checkTables (p := SP1Prime) target.sail.memorySnapshot).all (quiet k) = true := by cases k <;> rfl
  exact silent (List.all_eq_true.mp all c (List.mem_of_getElem? atSlot))

open WriteSourceRegistry in
private theorem tail_silent (ctx : InstalledAssembly.Context) (k : MemoryOrder) :
    ∀ c ∈ (NativeShard.assembly ctx).tables.drop 6, k.channel ∉ c.circuit.channels := by
  let finish := ctx.rebasedHintQueue
  let base := WriteSourceRegistry.base ctx.image ctx.source ctx.target finish
  let old := withSources ctx.image ctx.source ctx.target finish
  have count : 6 ≤ old.tables.length := by
    change 6 ≤ (withSources _ _ _ _).tables.length
    rw [withSources_length]; decide
  intro c used
  change c ∈ ((old.tables ++ tables ctx.source ctx.target) ++ [CommitmentDeclaration.source ctx.commitments]).drop 6 at used
  rw [List.append_assoc,List.drop_append_of_le_length count,List.mem_append,List.mem_append] at used
  rcases used with core | obs | decl
  · obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp core
    rw [List.getElem?_drop,show old.tables = base.tables.mapIdx decorate from WriteSourceRegistry.tables_eq ..,List.getElem?_mapIdx] at found
    obtain ⟨prior,priorAt,chosen⟩ := Option.map_eq_some_iff.mp found
    subst c
    unfold decorate
    cases loc : sourceAt (6+j) with
    | none => exact supervisor_tail k _ _ _ _ _ (by omega) _ priorAt
    | some id =>
      change k.channel ∉ (publisher id).circuit.channels
      have original := original_at ctx.image ctx.source ctx.target finish id
      rw [position_of_sourceAt loc,priorAt] at original
      rw [Option.some.inj original] at priorAt
      intro emitted
      exact (publisher_channels id emitted).elim (supervisor_tail k _ _ _ _ _ (by omega) _ priorAt)
        (ne_of_apply_ne RawChannel.name (by cases k <;> decide))
  · have all : (tables ctx.source ctx.target).all (quiet k) = true := by cases k <;> rfl
    exact silent (List.all_eq_true.mp all c obs)
  · obtain rfl := List.mem_singleton.mp decl
    cases k <;> exact silent rfl

/-- The two Memory order protocols are registered on the original native assembly. -/
theorem native_registered (ctx : InstalledAssembly.Context) (k : MemoryOrder) :
    k.channel ∈ (NativeShard.assembly ctx).channels := by
  cases k
  · exact List.mem_of_getElem? (i := 23) rfl
  · exact List.mem_of_getElem? (i := 24) rfl

private theorem endpoints (ctx : InstalledAssembly.Context) (k : MemoryOrder) (env : Environment SP1Field) :
    (NativeShard.assembly ctx).verifierOperations.interactionValuesWith k.channel env =
      (OrderedBoundaryVerifier.verifierProgram (PublicIO := unit) k.name OrderedMemoryEnsemble.startKey OrderedMemoryEnsemble.endKey).circuitOperations.interactionValuesWith k.channel env := by
  let finish := ctx.rebasedHintQueue
  let cursors := withCursors ctx.image ctx.source ctx.target finish
  let orig := HostFinalMemory.Installed (p := SP1Prime) ctx.image ctx.source ctx.target finish
  have reg : k.channel ∈ cursors.channels := by
    cases k
    · exact List.mem_of_getElem? (i := 23) rfl
    · exact List.mem_of_getElem? (i := 24) rfl
  have observerReg : k.channel ∈ (observer ctx).channels := List.mem_append_left _ reg
  let declared := (CommitmentBoundary.checker ctx.commitments).install (withDeclarations ctx)
  change ((ResourceBoundary.checker ctx.limits ctx.source ctx.target).install declared).verifierOperations.interactionValuesWith k.channel env = _
  rw [PublicVerifier.install_verifier_interactions_of_mem _ declared env _ (List.mem_append_left _ observerReg)]
  change ((CommitmentBoundary.checker ctx.commitments).install (withDeclarations ctx)).verifierOperations.interactionValuesWith k.channel env = _
  rw [PublicVerifier.install_verifier_interactions_of_mem _ (withDeclarations ctx) env _ observerReg]
  change ((WriteEffects.checker ctx.source.host ctx.target.host).install cursors).verifierOperations.interactionValuesWith k.channel env = _
  rw [PublicVerifier.install_verifier_interactions_of_mem _ cursors env _ reg,show cursors = _ from rfl,withCursors_ledger]
  have outside (ch : RawChannel SP1Field) (ne : ch.name ≠ k.name) : ch ≠ k.channel := ne_of_apply_ne RawChannel.name ne
  have cursor := outside WriteEffects.cursorChannel.toRaw (by cases k <;> decide)
  have close := outside WriteEffects.closeChannel.toRaw (by cases k <;> decide)
  simp only [List.filter_cons,List.filter_nil,Channel.pushedValue,Channel.pulledValue,
    cursor,close,decide_false,Bool.false_eq_true,↓reduceIte,List.append_nil]
  change (HostObserved.ensemble ctx.image ctx.source ctx.target finish).verifierOperations.interactionValuesWith k.channel env = _
  rw [HostObserved.verifier_interactions,ite_eq_right (outside _ (by cases k <;> decide)).symm,List.append_nil]
  change ((SailBoundary.checker ctx.source ctx.target).install orig).verifierOperations.interactionValuesWith k.channel env = _
  have baseReg : k.channel ∈ HostLocalCore.registry ctx.image ctx.source
      (HintReadWordChip.stateChannel.toRaw :: HostFinalMemory.sourceChannels ctx.target.sail.memorySnapshot) := by
    cases k
    · exact List.mem_of_getElem? (i := 3) rfl
    · exact List.mem_of_getElem? (i := 4) rfl
  have known : k.channel ∈ orig.channels := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ baseReg))
  rw [PublicVerifier.install_verifier_interactions_of_mem _ orig env _ known]
  rw [show orig = _ from rfl,HostFinalMemory.verifier_core_values baseReg
    (HostHintQueueBoundary.boundary_silent _ (outside _ (by cases k <;> decide)).symm (outside _ (by cases k <;> decide)).symm
      (outside _ (by cases k <;> decide)).symm (outside _ (by cases k <;> decide)).symm)
    (outside _ (by cases k <;> decide)).symm]
  have fixed := OrderedBoundaryVerifier.interactionValues (p := SP1Prime) k.name OrderedMemoryEnsemble.startKey OrderedMemoryEnsemble.endKey () 0 env
  simp only [OrderedBoundaryVerifier.verifierProgram, Verifier.Program.circuitOperations, Verifier.Program.operations, Verifier.ofInteractions_values, fixed]
  cases k
  · exact LocalCore.verifier_source_interactions env
  · exact LocalCore.verifier_final_interactions env

private theorem funded_initial (s : MemorySnapshot) (ram : Bool) (ts : List (Terminal SP1Field))
    (data : ProverData SP1Field) (fit) (reads : List (Word SP1Field × Word SP1Field)) (k : MemoryOrder) :
    (fundedInitial s ram ts data fit reads).interactionsWith k.channel =
      (initialTable s ram ts data fit).interactionsWith k.channel := by
  apply fundedTable_preserves
  exact ne_of_apply_ne RawChannel.name (by cases k <;> decide)

private theorem published_final (ram : Bool) (ts : List (Terminal SP1Field)) (data : ProverData SP1Field) (fit)
    (k : MemoryOrder) :
    (AccessInventory.publish (.finalizer ram) (finalTable ram ts data fit) rfl).interactionsWith k.channel =
      (finalTable ram ts data fit).interactionsWith k.channel := by
  apply Table.interactionsWith_eq_of_rows (AccessInventory.publish (.finalizer ram) (finalTable ram ts data fit) rfl) (finalTable ram ts data fit) k.channel rfl
  exact final_original_interactions ram k.channel (ne_of_apply_ne RawChannel.name (by cases k <;> decide))

private noncomputable def generatedLedger (s : MemorySnapshot) (ts : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fits : ∀ ram : Bool, WitnessGeneration.demandHeight (ts.filter (fun r => r.ram == ram)).length ≤ UInt64.size)
    (env : Environment SP1Field) : MemoryOrder → List (Interaction SP1Field)
  | .initial => orderLedger SnapshotMemoryEnsemble.channelName (initialTable s false ts data (fits false))
      (initialTable s true ts data (fits true)) (terminalTable SnapshotMemoryEnsemble.channelName (by decide) ts data) env
  | .final =>
    let last (ram : Bool) := finalTable ram ts data (by simpa only [finalInputs,orderedInputs_length] using fits ram)
    orderLedger OrderedFinalProvider.channelName (last false) (last true) (terminalTable OrderedFinalProvider.channelName (by decide) ts data) env

private theorem source_ledger (s : MemorySnapshot) (ts : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fits) (opens : List (QuietOpening.Inputs SP1Field)) (k : MemoryOrder) :
    (gapTables s ts data fits opens).flatMap (·.interactionsWith k.channel) =
      (initialTable s false ts data (fits false)).interactionsWith k.channel ++
      ((initialTable s true ts data (fits true)).interactionsWith k.channel ++
        (terminalTable SnapshotMemoryEnsemble.channelName (by decide) ts data).interactionsWith k.channel) := by
  have terminal : (fundedTerminal s ts data (openingEdges opens)).interactionsWith k.channel =
      (terminalTable SnapshotMemoryEnsemble.channelName (by decide) ts data).interactionsWith k.channel :=
    fundedTable_preserves _ .terminal _ rfl _ k.channel (ne_of_apply_ne RawChannel.name (by cases k <;> decide))
  simp only [gapTables,List.flatMap_cons,List.flatMap_nil,List.append_nil,funded_initial,terminal]

private theorem source_silent (s : MemorySnapshot) (ts : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fits) (opens : List (QuietOpening.Inputs SP1Field)) :
    (gapTables s ts data fits opens).flatMap (·.interactionsWith MemoryOrder.final.channel) = [] := by
  rw [source_ledger]
  have off (ram : Bool) : (initialTable s ram ts data (fits ram)).interactionsWith MemoryOrder.final.channel = [] := by
    apply Table.interactionsWith_nil_of_channel_not_mem
    cases ram <;> apply silent
    · change (!((s.registerTable (p := SP1Prime)).name :: _).contains _) = true
      rw [MemorySnapshot.registerTable]; rfl
    · rfl
  have terminal : (terminalTable SnapshotMemoryEnsemble.channelName (by decide) ts data).interactionsWith MemoryOrder.final.channel = [] :=
    Table.interactionsWith_nil_of_channel_not_mem (silent rfl)
  rw [off,off,terminal]; rfl

private theorem final_ledger (ts : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fits : ∀ ram : Bool, WitnessGeneration.demandHeight (ts.filter (fun r => r.ram == ram)).length ≤ UInt64.size)
    (k : MemoryOrder) :
    let last (ram : Bool) := finalTable ram ts data (by simpa only [finalInputs,orderedInputs_length] using fits ram)
    (OrderedGaps.finalTables ts data fits).flatMap (·.interactionsWith k.channel) =
      (last false).interactionsWith k.channel ++ ((last true).interactionsWith k.channel ++
        (terminalTable OrderedFinalProvider.channelName (by decide) ts data).interactionsWith k.channel) := by
  intro last
  simp only [OrderedGaps.finalTables,List.flatMap_cons,List.flatMap_nil,published_final,List.append_nil]
  rfl

private theorem final_silent (ts : List (Terminal SP1Field)) (data : ProverData SP1Field) (fits) :
    (OrderedGaps.finalTables ts data fits).flatMap (·.interactionsWith MemoryOrder.initial.channel) = [] := by
  rw [final_ledger]
  have off (ram : Bool) (fit) : (finalTable ram ts data fit).interactionsWith MemoryOrder.initial.channel = [] := by
    apply Table.interactionsWith_nil_of_channel_not_mem
    cases ram <;> exact silent rfl
  have terminal : (terminalTable OrderedFinalProvider.channelName (by decide) ts data).interactionsWith MemoryOrder.initial.channel = [] :=
    Table.interactionsWith_nil_of_channel_not_mem (silent rfl)
  rw [off,off,terminal]; rfl

private theorem boundary_ledger (s : MemorySnapshot) (ts : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fits) (opens : List (QuietOpening.Inputs SP1Field)) (k : MemoryOrder) (env : Environment SP1Field) :
    (OrderedBoundaryVerifier.verifierProgram (PublicIO := unit) k.name OrderedMemoryEnsemble.startKey OrderedMemoryEnsemble.endKey).circuitOperations.interactionValuesWith k.channel env ++
      (gapTables s ts data fits opens ++ OrderedGaps.finalTables ts data fits).flatMap (·.interactionsWith k.channel) =
        generatedLedger s ts data fits env k := by
  rw [List.flatMap_append]
  cases k with
  | initial =>
    rw [source_ledger,final_silent,List.append_nil]
    simp only [generatedLedger,orderLedger,List.append_assoc]
    rfl
  | final =>
    rw [source_silent,final_ledger,List.nil_append]
    simp only [generatedLedger,orderLedger,List.append_assoc]
    rfl

private theorem install_ledger (ctx : InstalledAssembly.Context) (w : EnsembleWitness (NativeShard.assembly ctx))
    (ts : List (Terminal SP1Field)) (data : ProverData SP1Field) (fits) (opens : List (QuietOpening.Inputs SP1Field)) (k : MemoryOrder) :
    let next := OrderedGaps.install ctx w ts data fits opens
    next.interactionsWith k.channel = generatedLedger ctx.source.sail.memorySnapshot ts data fits next.data.publicEnvironment k := by
  intro next
  have tail : (w.tables.drop 6).flatMap (·.interactionsWith k.channel) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t member
    apply t.interactionsWith_nil_of_channel_not_mem
    apply tail_silent ctx k
    have included := List.mem_map_of_mem (f := Table.component) member
    rwa [List.map_drop,w.tables_map_component] at included
  change (NativeShard.assembly ctx).verifierOperations.interactionValuesWith k.channel next.data.publicEnvironment ++
    next.tables.flatMap (·.interactionsWith k.channel) = _
  rw [endpoints]
  apply Eq.trans _ (boundary_ledger _ ts data fits opens k next.data.publicEnvironment)
  apply congrArg (_ ++ ·)
  simp only [next,OrderedGaps.install,EnsembleWitness.ofTables_tables,withDerivedData_interactionsWith,
    List.flatMap_append,tail,List.append_nil]

/-- The two physical order ledgers have the exact same size at their generated heights.
The public endpoints and terminal account for four occurrences, including on an empty tape. -/
@[expose] noncomputable def sites (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) (mixed : List MixedCompiledRow)
    (packets : List WriteObservations.Packet) (data : ProverData SP1Field) (hint : ProverHint SP1Field) : ℕ :=
  let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
  orderCost (terminals ctx.source.sail.memorySnapshot (MixedMemoryHistory.stream ctx.image ctx.source events mixed) keys data hint)

/-- The compiled event-counted spatial witness funds either physical order walk. -/
theorem compiled (ctx : InstalledAssembly.Context) {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    (old : EnsembleWitness (NativeShard.assembly ctx)) (block added : List (Table SP1Field))
    (roles : block.map Table.component = packetComponents) (extraRows : added.map Table.component = extra ctx) (k : MemoryOrder) :
    let ordered := OrderedGaps.withSnapshots ctx run routed data hint packets old
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    CheckedLedger (event.interactionsWith k.channel) (sites ctx events mixed packets data hint) := by
  intro ordered spatial event
  have registry := native_registered ctx k
  have reg : k.channel ∈ (assembly ctx).channels := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ registry)
  have read := ProgramCounterInstallation.prior_ledger (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events k.channel reg
  have empty {cs : List (Component SP1Field)} {ts : List (Table SP1Field)} (located : ts.map Table.component = cs)
      (off : cs.all (quiet k) = true) : ts.flatMap (·.interactionsWith k.channel) = [] :=
    List.flatMap_eq_nil_iff.mpr fun t inside => t.interactionsWith_nil_of_channel_not_mem
      (silent (List.all_eq_true.mp off _ (located ▸ List.mem_map_of_mem inside)))
  have packetsOff : packetComponents.all (quiet k) = true := by cases k <;> rfl
  have addedOff : (extra ctx).all (quiet k) = true := by
    apply List.all_eq_true.mpr
    intro c member
    simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;>
      change (!((QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name :: _).contains k.name) = true
    all_goals rw [QuietOpening.source,ByteMemory.wordTable]; cases k <;> rfl
  have retained := retain_ledger ctx ordered block added roles extraRows k.channel
    ((empty (original_packet_window ctx ordered) packetsOff).trans (empty roles packetsOff).symm)
  rw [empty extraRows addedOff,List.append_nil] at retained
  let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
  let needed := !(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty
  let keys := registerRequests needed
  let rows := terminals ctx.source.sail.memorySnapshot stream keys data hint
  have layout := MixedMemoryHistory.addresses_in_layout run routed
  have heights := terminal_native_heights run routed needed data hint
  have small : orderCost rows < SP1Prime := by
    change WitnessGeneration.demandHeight (rows.filter _).length ≤ 2^5 ∧
      WitnessGeneration.demandHeight (rows.filter _).length ≤ 2^29 at heights
    unfold orderCost
    exact (by omega : _ ≤ 4 + 2 * 2^5 + 2 * 2^29).trans_lt (by decide)
  have localLedger := compiled_order ctx.source.sail.memorySnapshot stream keys layout data hint ordered.data.publicEnvironment
  have physical := install_ledger ctx (SnapshotClients.install ctx run routed data hint keys old) rows data
    (fun ram => terminal_count_fit ram _ _ _ layout.canonical data hint)
    (QuietOpening.inputs ctx.source.sail.memory (QuietWordIntervals.touchedCells stream) (rows.map Terminal.key).toArray
      (WriteBuffer.packetRows (p := SP1Prime) events packets)) k
  change ordered.interactionsWith k.channel = _ at physical
  change CheckedLedger (event.interactionsWith k.channel) (orderCost rows)
  rw [show event.interactionsWith k.channel = ordered.interactionsWith k.channel from read.trans retained,physical]
  cases k
  · exact CheckedLedger.of_size_lt localLedger.2.2.2.2.2.2.1 small localLedger.2.2.2.2.1
  · exact CheckedLedger.of_size_lt localLedger.2.2.2.2.2.2.2 small localLedger.2.2.2.2.2.1

end MemoryOrder

end SP1Clean.Export.NativeShard.SpatialReads
