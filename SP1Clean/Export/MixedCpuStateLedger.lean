import SP1Clean.Export.SpatialCpuState
import SP1Clean.Export.MixedCpuStatePayloads
import SP1Clean.Proofs.Completeness.GeneratedControlState
import SP1Clean.Proofs.Completeness.MixedStateBalance

/-! # The physical CPU State ledger of the mixed compiler

Each instruction bucket pays the State edge of every routed event. Decoding the
actual projected tables preserves the cells and evaluator, including all padding.
-/

namespace SP1Clean.Export.MixedCpuState
open Circuit Air.Flat Channels Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteSourceRegistry WriteProbe.AccessInventory WriteMixedSourceTables
private abbrev F := ZMod SP1Prime
private abbrev installed := ProtectedOrdinaryReceipt.component (p := SP1Prime)
private abbrev state := Channels.stateChannel (p := SP1Prime)

private def ordinaryPair (r : RoutedEvent) := MixedStateBalance.pair (r.pullState,r.rawPushState)

private noncomputable def physicalPair (evaluation : ProverData F) (r : DecodedInstructionRow SP1Prime) :=
  (statePairInteractions (r.toChipRow evaluation).is_real (decodedStateEdge evaluation r)).map TypedInteraction.raw

private theorem disabled (edge : StateMsg F × StateMsg F) (msg : Array F) :
    balanceOf ((statePairInteractions 0 edge).map TypedInteraction.raw) msg = 0 := by
  simp only [statePairInteractions,List.map_cons,List.map_nil,TypedInteraction.pulledIfValue_raw,
    TypedInteraction.pushedIfValue_raw,balanceOf_cons,show balanceOf ([] : List (Interaction F)) msg = 0 from rfl,
    Channel.pulledIfValue,Channel.pushedIfValue,Interaction.signedMult,neg_zero,ite_self,add_zero]

private theorem disabled_padding {α : Type*} (n : ℕ) (pad : α) (pairs : α → List (Interaction F))
    (msg : Array F) (off : balanceOf (pairs pad) msg = 0) :
    balanceOf ((List.replicate n pad).flatMap pairs) msg = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.flatMap_cons,balanceOf_append,off,ih,add_zero]

private theorem collect {α : Type*} (xs : List α) (f g : α → List (Interaction F)) (msg : Array F)
    (same : ∀ x ∈ xs, balanceOf (f x) msg = balanceOf (g x) msg) :
    balanceOf (xs.flatMap f) msg = balanceOf (xs.flatMap g) msg := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    rw [List.flatMap_cons,List.flatMap_cons,balanceOf_append,balanceOf_append,same a List.mem_cons_self,
      ih (fun x h => same x (List.mem_cons_of_mem _ h))]

private theorem decoded_buckets (ids : List InstructionChipId) (tables : InstructionChipId → Table F) :
    decodeInstructionTables (ids.map (supportedChipFor (p := SP1Prime))) (ids.map tables) =
      ids.flatMap (fun id => (tables id).table.map (⟨supportedChipFor id,·⟩ : Array F → DecodedInstructionRow SP1Prime)) := by
  induction ids with
  | nil => rfl
  | cons id tail ih => simp only [List.map_cons,decodeInstructionTables,List.flatMap_cons,ih]

private theorem bucket_balance (id : InstructionChipId) (es : List id.Event)
    (valid : ∀ e ∈ es, id.Valid e) (data evaluation : ProverData F) (hint : ProverHint F) (fit) (msg : Array F) :
    balanceOf ((InstalledInstructionTables.table id es data hint fit).table.flatMap (fun cells =>
      physicalPair evaluation ⟨supportedChipFor id,cells⟩)) msg = balanceOf (es.flatMap fun e => ordinaryPair ⟨id,e⟩) msg := by
  let c := installed id
  let d := c.inputData (InstalledInstructionTables.inputs id es) data
  let value (i : c.Input F) := physicalPair evaluation ⟨supportedChipFor id,c.buildRow i d hint⟩
  let pad := InstalledInstructionTables.paddingInput id
  have off : balanceOf (value pad) msg = 0 := by
    change balanceOf ((statePairInteractions ((supportedChipFor id).decodeRow evaluation (c.buildRow pad d hint)).is_real _).map _) msg = 0
    rw [InstalledInstructionTables.padding_inactive id d evaluation hint]
    exact disabled _ _
  change balanceOf (((InstalledInstructionTables.inputs id es).map (c.buildRow · d hint)).flatMap _) msg = _
  rw [List.flatMap_map]
  change balanceOf ((InstalledInstructionTables.inputs id es).flatMap value) msg = _
  rw [InstalledInstructionTables.inputs,List.flatMap_append,balanceOf_append,disabled_padding _ pad value msg off,add_zero,List.flatMap_map]
  apply congrArg (fun xs => balanceOf xs msg)
  apply List.flatMap_congr
  intro e he
  let cells := c.buildRow (InstalledInstructionTables.activeInput id e) d hint
  let row := (supportedChipFor id).decodeRow evaluation cells
  change (statePairInteractions row.is_real (statePullMessage row,statePushMessage row)).map TypedInteraction.raw = _
  rw [show row.is_real = 1 from InstalledInstructionTables.active_is_real id e (valid e he) d evaluation hint,
    show statePullMessage row = _ from GeneratedInstructionView.pulled id e d evaluation hint,
    show statePushMessage row = _ from GeneratedInstructionView.pushed id e (valid e he) d evaluation hint]
  rfl

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (finish : HostHintQueue.State F) (data : ProverData F) (hint : ProverHint F)
    (header : SP1PublicIO F) (packets : List WriteObservations.Packet)
    (bank : WriteMixedControlTables.Remaining image source target finish)

/-- The physical decoder reconstructs every active ordinary State edge with its event's
multiplicity. The disabled cells in all twenty-five padded arrays contribute zero signed weight. -/
theorem ordinary_state_sum (msg : Array F) :
    let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank
    let core := HostLocalCore.localWitness (hostWitness w)
    balanceOf ((LocalCore.instructionRows core).flatMap (physicalPair core.data)) msg =
      balanceOf ((rows.filterMap MixedCompiledRow.ordinaryObservation?).flatMap ordinaryPair) msg := by
  intro w core
  let src (id : InstructionChipId) := compiledSource run routed data hint packets (.ordinary id)
  let es := rows.filterMap MixedCompiledRow.ordinaryObservation?
  let b := EventBuckets.ofChronological es
  obtain ⟨rs, emitted, _, ready⟩ := releaseAdmissibleExecution_instructionBuckets run
  rw [routeObservations?,routed,Option.map_some] at emitted
  cases Option.some.inj emitted
  have cells := ordinary_cells run routed finish data hint header packets bank
  have placed : LocalCore.instructionRows core =
      InstructionChipId.all.flatMap (fun id => (src id).table.map (⟨supportedChipFor id,·⟩ : Array F → DecodedInstructionRow SP1Prime)) := by
    apply (decodeInstructionTables_congr_rows supportedChips (tables := InstructionChipId.all.map src) ?_).trans
      (decoded_buckets _ src)
    simpa only [List.map_map,Function.comp_def] using cells
  have groups := collect InstructionChipId.all
    (fun id => (src id).table.flatMap (fun cells => physicalPair core.data ⟨supportedChipFor id,cells⟩))
    (fun id => (b id).flatMap (fun e => ordinaryPair ⟨id,e⟩)) msg
    (fun id _ => bucket_balance id (b id) (ready id).2 data core.data hint ((heights run routed).ordinary id) msg)
  rw [placed,List.flatMap_assoc]
  simp only [List.flatMap_map]
  apply groups.trans
  have perm := (EventBuckets.physical_perm es).flatMap_right ordinaryPair
  exact balanceOf_perm (by simpa only [EventBuckets.physical,List.flatMap_assoc,List.flatMap_map,Function.comp_def] using perm)

private def bumpsAt (r : MixedCompiledRow) : List (Interaction F) :=
  if r.bumpInput.raw = r.bumpInput.raw.normalize then []
  else MixedStateBalance.pair (r.bumpInput.raw,r.bumpInput.raw.normalize)

private theorem tape_sum (rows : List MixedCompiledRow) (msg : Array F) :
    balanceOf ((rows.filterMap MixedCompiledRow.ordinaryObservation?).flatMap ordinaryPair) msg +
      balanceOf (rows.flatMap bumpsAt) msg +
      balanceOf ((rows.flatMap ecallAt).map TypedInteraction.raw) msg =
    balanceOf ((rows.flatMap MixedCompiledRow.stateEdges).flatMap MixedStateBalance.pair) msg := by
  have row_edges (r : MixedCompiledRow) :
      r.stateEdges.flatMap MixedStateBalance.pair =
        MixedStateBalance.pair (r.pulledState,r.bumpInput.raw) ++ bumpsAt r := by
    unfold MixedCompiledRow.stateEdges bumpsAt
    split <;> simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  induction rows with
  | nil => rfl
  | cons r tail ih =>
    rw [List.flatMap_cons (f := MixedCompiledRow.stateEdges),List.flatMap_append,row_edges]
    cases r with
    | ordinary r =>
      simp only [MixedCompiledRow.ordinaryObservation?,List.filterMap_cons,List.flatMap_cons,ecallAt,
        List.nil_append,balanceOf_append,MixedCompiledRow.pulledState,MixedCompiledRow.bumpInput,MixedBumpInput.ofOrdinary,ordinaryPair]
      linear_combination ih
    | syscall f base call =>
      have edge : (ecallAt (.syscall f base call)).map TypedInteraction.raw = MixedStateBalance.pair
          (StateRecord.canonical call.clock call.pc.toNat,syscallPushedState call) := rfl
      simp only [MixedCompiledRow.ordinaryObservation?,List.filterMap_cons,List.flatMap_cons,edge,
        List.map_append,balanceOf_append,MixedCompiledRow.pulledState,MixedCompiledRow.bumpInput,MixedBumpInput.ofSyscall]
      linear_combination ih

/-- Every verifier, ordinary, ECALL, legacy checkpoint and normalized State row of the
generated projected core pays the chronological release chain on the canonical public header. -/
theorem core_state_balanced (statement : CommitmentStatement) :
    let header := SP1StateBoundary.ofExecution (p := SP1Prime) source target statement
    let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank
    let core := HostLocalCore.localWitness (hostWitness w)
    LogUpBalanced ((NativeShard.SpatialReads.cpuStateRows core).map TypedInteraction.raw) := by
  intro h w core msg
  let ins := rows.map MixedCompiledRow.bumpInput
  let stateRows := MixedBumpInput.stateRows ins
  have inputs := system_inputs run routed finish data hint h packets bank
  have groups := ordinary_state_sum run routed finish data hint h packets bank msg
  have bump : balanceOf (((LocalCore.systemTable core 1).table.flatMap (fun cells => bumpPair (stateBumpRow core.data cells))).map TypedInteraction.raw) msg =
      balanceOf (rows.flatMap bumpsAt) msg := by
    rw [← List.flatMap_map,inputs.1,List.flatMap_append,List.map_append,balanceOf_append,bump_active]
    have rest := disabled_padding (WitnessGeneration.demandPadding stateRows.length) StateBumpChip.paddingInputs
      (fun i => (bumpPair i).map TypedInteraction.raw) msg (disabled _ _)
    rw [← List.map_flatMap] at rest
    rw [rest,add_zero]
    simp only [List.map_flatMap,List.flatMap_map]
    apply congrArg (fun xs => balanceOf xs msg)
    apply List.flatMap_congr
    intro r _
    unfold bumpsAt
    split <;> rfl
  have halt : balanceOf (((LocalCore.systemTable core 2).table.flatMap (fun cells =>
      let r := haltRow core.data cells
      statePairInteractions r.is_real (HaltChip.statePulledMessage r,HaltChip.statePushedMessage r))).map TypedInteraction.raw) msg = 0 := by
    let value (r : SP1Clean.HaltChip.Inputs F) := statePairInteractions r.is_real (HaltChip.statePulledMessage r,HaltChip.statePushedMessage r)
    change balanceOf (((LocalCore.systemTable core 2).table.flatMap (fun c => value (haltRow core.data c))).map _) msg = 0
    rw [← List.flatMap_map,inputs.2.1,MixedHaltPadding.inputs]
    split
    · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact disabled _ _
    · rfl
  have system : balanceOf (((LocalCore.systemTable core 3).table.flatMap (fun cells => ecallPair (syscallInstrsRow core.data cells))).map TypedInteraction.raw) msg =
      balanceOf ((rows.flatMap ecallAt).map TypedInteraction.raw) msg := by
    rw [← List.flatMap_map,inputs.2.2,ecall_pairs,List.map_append,balanceOf_append]
    have rest := disabled_padding (WitnessGeneration.demandPadding (rows.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).length)
      MixedSyscallTable.padding (fun i => (ecallPair i).map TypedInteraction.raw) msg (disabled _ _)
    rw [← List.map_flatMap] at rest
    rw [rest,add_zero]
  have pub : core.publicInput = h := rfl
  have chain := MixedStateBalance.chronological run.1 routed statement msg
  rw [balanceOf_append] at chain
  have tape := tape_sum rows msg
  have ordinary : balanceOf (((LocalCore.instructionRows core).flatMap (fun r =>
      statePairInteractions (r.toChipRow core.data).is_real (decodedStateEdge core.data r))).map TypedInteraction.raw) msg =
        balanceOf ((rows.filterMap MixedCompiledRow.ordinaryObservation?).flatMap ordinaryPair) msg := by
    rw [List.map_flatMap]
    exact groups
  unfold NativeShard.SpatialReads.cpuStateRows
  simp only [List.map_append,balanceOf_append,pub]
  change _ + balanceOf (((LocalCore.instructionRows core).flatMap _).map _) msg + _ + _ + _ = 0
  unfold bumpPair at bump
  unfold ecallPair at system
  rw [ordinary,bump,halt,system,add_zero]
  linear_combination chain + tape

end SP1Clean.Export.MixedCpuState

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Channels Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteObservationAssembly WriteSourceRegistry WriteProbe SnapshotMemoryEnsemble
private abbrev F := ZMod SP1Prime
private abbrev bus := (Channels.stateChannel (p := SP1Prime)).toRaw
private abbrev last (ctx : InstalledAssembly.Context) := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly OrderedGaps.withSnapshots
  ProgramCounterInstallation.compile CumulativeInstallation.compile fundedWitness install

/-- The canonical 123-table compiler funds its public CPU State channel, before and
after Byte regeneration, using the original observed and paid padded row count. -/
theorem compiled_cpu_state {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (block added : List (Table F)) (roles extraRows) :
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      ⟨execution.1.1.mono bounds,execution.1.2⟩
    let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
    let original := WriteGeneratedByteClients.supervisor run routed (last ctx) data hint ctx.header packets bank
    let core := HostLocalCore.localWitness (hostWitness original)
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full := CumulativeInstallation.compile (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes
    CheckedLedger (full.interactionsWith bus) (cpuStateRows core).length ∧
      ∀ typed, CheckedLedger ((ByteFunding.replace ctx full typed).interactionsWith bus) (cpuStateRows core).length := by
  intro run bank original core initial ordered spatial event full
  have shape := compiled_cpu_state_geometry (ctx := ctx) execution bounds routed data hint packets prepared block added roles extraRows
  have capacity := compiled_cpu_state_capacity (ctx := ctx) execution bounds routed data hint packets prepared preset block added roles extraRows
  have size := (congrArg List.length shape.1).trans (List.length_map _)
  have small := size ▸ capacity.1
  have signed := MixedCpuState.core_state_balanced run routed (last ctx) data hint packets bank ctx.commitments
  have pay := CheckedLedger.of_size_lt size (small.trans_lt (lt_trans (by decide : 6 * 2^21 + 4 < 2^25) pow25_lt_sp1Prime))
    (shape.1.symm ▸ signed)
  exact ⟨pay,fun typed => (shape.1.trans (shape.2 typed).symm) ▸ pay⟩

end SP1Clean.Export.NativeShard.SpatialReads
