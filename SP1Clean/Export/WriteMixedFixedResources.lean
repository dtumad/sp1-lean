module

public import SP1Clean.Export.WriteMixedHostAssembly
public import SP1Clean.Proofs.Completeness.MixedTargetMembership
public import SP1Clean.Proofs.Completeness.MixedProgramFetches
public import SP1Clean.Proofs.Completeness.MixedPermissionDemand
public import SP1Clean.Proofs.Completeness.HintQueueFixedReaders

/-! # Installing the counted ROM and snapshot tables

The fixed ROM counts each decoded instruction fetched by the mixed row compiler. The register
and RAM memberships at both endpoints count their actual signed client ledger. The target
checkers consume each terminal with its actual outgoing Sail word and snapshot change selector.
The permission guard and its fixed inventory use each actual store and HINT_READ byte.
The two incoming hint resources pay their full share of metadata and word reads.
-/

public section

namespace SP1Clean.Export.WriteMixedFixedResources

open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard
open WriteSourceRegistry WriteProbe.SparseBoundary

/-- Verifier-fixed providers constructed from the mixed execution. -/
inductive Index
  | program
  | initial (ram : Bool)
  | permission (fixed : Bool)
  | hint (word : Bool)
  | check (ram : Bool)
  | final (ram : Bool)
  deriving DecidableEq

/-- The actual original position of each fixed resource. -/
@[expose] def position : Index → ℕ
  | .program => 6
  | .initial ram => if ram then 60 else 59
  | .permission fixed => if fixed then 62 else 61
  | .hint word => if word then 87 else 86
  | .check ram => if ram then 95 else 94
  | .final ram => if ram then 97 else 96

/-- Identify the fixed resource at a physical supervisor position. -/
@[expose] def indexAt (i : ℕ) : Option Index :=
  [.program,.initial false,.initial true,.permission false,.permission true,.hint false,.hint true,.check false,.check true,.final false,.final true].find? (fun id => position id == i)

/-- A selected fixed resource occupies precisely its registered physical slot. -/
theorem position_of_indexAt {i : ℕ} {id : Index} (found : indexAt i = some id) : position id = i :=
  eq_of_beq (List.find?_some (p := fun it => position it == i) found)

variable (image : ProgramImage) (source target : ExecutionSnapshot) (finish : HostHintQueue.State SP1Field)

/-- The original named component for each fixed resource. -/
@[expose] def component : Index → Component SP1Field
  | .program => FixedProgramProvider.Preprocessed.component image
  | .initial ram => (members source.sail.memorySnapshot ram).component (members_fit source.sail.memorySnapshot ram)
  | .permission fixed => if fixed then WritePermissionProvider.membershipComponent image else WritePermissionProvider.component image
  | .hint word => if word then HostHintQueue.sourceWord source.host.io.hints else HostHintQueue.source source.host.io.hints
  | .check ram => MixedTargetMemory.checkComponent target.sail.memorySnapshot ram
  | .final ram => (MixedTargetMemory.targetMembers target.sail.memorySnapshot ram).component (MixedTargetMemory.targetMembers_fit _ ram)

/-- The counted components coincide with the fixed tables of the actual original verifier. -/
theorem registered_at (id : Index) :
    (base image source target finish).tables[position id]? = some (component image source target id) := by
  cases id with
  | program => exact program_at image source target finish
  | initial ram =>
    cases ram <;>
      rw [retained_at _ _ _ _ _ (by decide) (by decide) (by decide), HostFinalMemory.beforeChecks, HostLocalCore.tables,
        List.getElem?_append_left (by rw [List.length_set, ProtectedLocalCore.tables_length]; decide), List.getElem?_set_ne (by decide)] <;> rfl
  | permission fixed =>
    cases fixed <;>
      rw [retained_at _ _ _ _ _ (by decide) (by decide) (by decide), HostFinalMemory.beforeChecks, HostLocalCore.tables,
        List.getElem?_append_left (by rw [List.length_set, ProtectedLocalCore.tables_length]; decide), List.getElem?_set_ne (by decide)] <;> rfl
  | hint word =>
    cases word <;>
      rw [retained_at _ _ _ _ _ (by decide) (by decide) (by decide), HostFinalMemory.beforeChecks, HostLocalCore.tables,
        List.getElem?_append_right (by rw [List.length_set, ProtectedLocalCore.tables_length]; decide),
        List.length_set, ProtectedLocalCore.tables_length] <;> rfl
  | check ram =>
    cases ram
    · exact target_check_at image source target finish 0
    · exact target_check_at image source target finish 1
  | final ram =>
    cases ram
    · exact target_check_at image source target finish 2
    · exact target_check_at image source target finish 3

private abbrev components := (base image source target finish).tables.drop 6

/-- Original positions still awaiting another physical provider. -/
def Remaining := (i : Fin (components image source target finish).length) →
  sourceAt (6 + i.val) = none → WriteMixedHostTables.indexAt (6 + i.val) = none →
  indexAt (6 + i.val) = none → { t : Table SP1Field // t.component = (components image source target finish)[i] }

/-- The counted fixed resources and their endpoint/permission consumers leave 30 original positions. -/
theorem remaining_count :
    ((List.range' 6 (components image source target finish).length).filter
      (fun i => (sourceAt i).isNone && (WriteMixedHostTables.indexAt i).isNone && (indexAt i).isNone)).length = 30 := by
  rw [List.length_drop, base_length]
  decide

variable {image source target finish} {events : List ExecutionEvent}
    (native : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)

/-- The fixed register or eight-byte RAM membership inventory for one endpoint. -/
private def fixed (source target : ExecutionSnapshot) (closing ram : Bool) : StaticTable SP1Field (MembershipRow ram) :=
  if closing then MixedTargetMemory.targetMembers target.sail.memorySnapshot ram else members source.sail.memorySnapshot ram

private theorem fixed_fits (source target : ExecutionSnapshot) (closing ram : Bool) :
    (fixed source target closing ram).height < UInt64.size := by
  cases closing
  · exact members_fit _ ram
  · exact MixedTargetMemory.targetMembers_fit _ ram

variable (keys : List ℕ)

/-- The original checker or initializer supplying the actual signed reads for the fixed table. -/
@[expose] noncomputable def client (closing ram : Bool) : Table SP1Field :=
  if closing then MixedTargetMemory.fromExecution native routed keys data hint ram else
    let stream := MixedMemoryHistory.stream image source events rows
    initialTable source.sail.memorySnapshot ram (terminals source.sail.memorySnapshot stream keys data hint) data
      (terminal_count_fit ram _ _ _ (MixedMemoryHistory.canonical native routed) data hint)

private theorem readers (closing ram : Bool) :
    let t := fixed source target closing ram
    let c := client native routed data hint keys closing ram
    ∃ ids, t.readers? (c.interactionsWith t.channel.toRaw) = some ids ∧
      let provider := t.buildMembership (fixed_fits source target closing ram) (fun i => ((ReaderCounts.counts ids)[i] : SP1Field)) data
      provider.Constraints ∧ provider.Guarantees ∧ provider.length = t.height ∧
        LogUpBalanced (provider.interactionsWith t.channel.toRaw ++ c.interactionsWith t.channel.toRaw) := by
  cases closing
  · exact initial_memberships source.sail.memorySnapshot _ keys
      (MixedMemoryHistory.addresses_in_layout native routed) data hint ram
  · exact MixedTargetMemory.target_memberships native routed keys data hint ram

private theorem funded_readers (closing ram : Bool) :
    let t := fixed source target closing ram
    (t.readers? ((client native routed data hint keys closing ram).interactionsWith t.channel.toRaw)).isSome := by
  obtain ⟨ids, found, _⟩ := readers native routed data hint keys closing ram
  exact Option.isSome_iff_exists.mpr ⟨ids, found⟩

/-- Allocate every physical membership count using the original source or target reader. -/
noncomputable def provider (closing ram : Bool) : Table SP1Field :=
  let t := fixed source target closing ram
  let ledger := (client native routed data hint keys closing ram).interactionsWith t.channel.toRaw
  let ids := (t.readers? ledger).get (funded_readers native routed data hint keys closing ram)
  t.buildMembership (fixed_fits _ _ closing ram) (fun i => ((ReaderCounts.counts ids)[i] : SP1Field)) data

/-- Every original snapshot provider is locally valid and funds its entire client ledger. -/
theorem funded (closing ram : Bool) :
    let t := fixed source target closing ram
    let physical := provider native routed data hint keys closing ram
    physical.Constraints ∧ physical.Guarantees ∧ physical.length = t.height ∧
      LogUpBalanced (physical.interactionsWith t.channel.toRaw ++
        (client native routed data hint keys closing ram).interactionsWith t.channel.toRaw) := by
  obtain ⟨ids, selected, valid⟩ := readers native routed data hint keys closing ram
  have chosen := Option.some_get (funded_readers native routed data hint keys closing ram)
  have eqIds := Option.some.inj (chosen.trans selected)
  simp only [provider, eqIds]
  exact valid

/-- Generate the fixed Program or private snapshot provider from this execution. -/
@[expose] noncomputable def table : Index → Table SP1Field
  | .program => MixedProgramFetches.table run.1 routed data
  | .initial ram => provider run.1 routed data hint (WriteBoundaryBuild.demandKeys events packets) false ram
  | .permission fixed => if fixed then MixedPermissionDemand.membershipTable run.1 routed data else MixedPermissionDemand.guardTable run.1 routed data
  | .hint word => if word then HintQueueReaders.fixedWords run.1 data else HintQueueReaders.fixedNodes run.1 data
  | .check ram => client run.1 routed data hint (WriteBoundaryBuild.demandKeys events packets) true ram
  | .final ram => provider run.1 routed data hint (WriteBoundaryBuild.demandKeys events packets) true ram

/-- Every selected table retains its exact original circuit and witness scheduler. -/
theorem table_component (id : Index) : (table run routed data hint packets id).component = component image source target id := by
  cases id with
  | program | initial | final => rfl
  | permission fixed => cases fixed <;> rfl
  | hint word => cases word <;> rfl
  | check ram => cases ram <;> rfl

/-- Every funded fixed resource satisfies its original local row conditions. -/
theorem table_valid (id : Index) :
    (table run routed data hint packets id).Constraints ∧ (table run routed data hint packets id).Guarantees := by
  cases id with
  | program => exact ⟨(MixedProgramFetches.funded run.1 routed data).1,(MixedProgramFetches.funded run.1 routed data).2.1⟩
  | initial ram => exact ⟨(funded run.1 routed data hint (WriteBoundaryBuild.demandKeys events packets) false ram).1,(funded run.1 routed data hint (WriteBoundaryBuild.demandKeys events packets) false ram).2.1⟩
  | permission fixed =>
    cases fixed
    · exact MixedPermissionDemand.guard_valid run.1 routed data
    · have funded := MixedPermissionDemand.membership_funded run.1 routed data
      exact ⟨funded.1,funded.2.1⟩
  | hint word =>
    cases word
    · have good := HintQueueReaders.fixedNodes_checked run.1 data
      exact ⟨good.constraints,good.guarantees⟩
    · have good := HintQueueReaders.fixedWords_checked run.1 data
      exact ⟨good.constraints,good.guarantees⟩
  | check ram => exact MixedTargetMemory.fromExecution_valid run.1 routed _ data hint ram
  | final ram => exact ⟨(funded run.1 routed data hint (WriteBoundaryBuild.demandKeys events packets) true ram).1,(funded run.1 routed data hint (WriteBoundaryBuild.demandKeys events packets) true ram).2.1⟩

/-- Install each generated fixed table at its authenticated position in the supervisor. -/
noncomputable def install (remaining : Remaining image source target finish) :
    WriteMixedHostTables.Remaining image source target finish :=
  fun i absent old => match found : indexAt (6 + i.val) with
    | none => remaining i absent old found
    | some id => ⟨table run routed data hint packets id, by
        have atSlot := registered_at image source target finish id
        rw [position_of_indexAt found, ← List.getElem?_drop, List.getElem?_eq_getElem i.isLt] at atSlot
        exact (table_component run routed data hint packets id).trans (Option.some.inj atSlot).symm⟩

/-- The physical row arrays for every counted resource survive installation alongside the
Memory and host providers and canonicalization against the supervisor's public input. -/
theorem original_arrays (header : SP1PublicIO SP1Field) (remaining : Remaining image source target finish) (id : Index) :
    let host := install run routed data hint packets remaining
    let w := WriteMixedSourceTables.ofExecution run routed finish data hint header (WriteMixedHostTables.install run.1 data host) packets
    (w.tables.map Table.table)[position id]? = some (table run routed data hint packets id).table := by
  intro host w
  have location : 6 ≤ position id ∧ sourceAt (position id) = none ∧ WriteMixedHostTables.indexAt (position id) = none ∧ indexAt (position id) = some id := by
    cases id <;> first | (rename_i flag; cases flag <;> decide) | decide
  have size := (List.getElem?_eq_some_iff.mp (registered_at image source target finish id)).1
  let i : Fin ((base image source target finish).tables.drop 6).length := ⟨position id - 6, by rw [List.length_drop]; omega⟩
  have offset : 6 + i.val = position id := by dsimp only [i]; omega
  have absent : sourceAt (6 + i.val) = none := offset ▸ location.2.1
  have old : WriteMixedHostTables.indexAt (6 + i.val) = none := offset ▸ location.2.2.1
  have found : indexAt (6 + i.val) = some id := offset ▸ location.2.2.2
  have physical : (w.tables.map Table.table)[6 + i.val]? = some ((WriteMixedHostTables.install run.1 data host i absent).1.table) :=
    WriteMixedSourceTables.remaining_arrays image source target finish rows (HintReadTransfers.history image source events)
      (WriteMixedSourceTables.heights run routed) data hint (WriteMixedHostTables.install run.1 data host) _ _ _ header i absent
  have same : (WriteMixedHostTables.install run.1 data host i absent).1 = table run routed data hint packets id := by
    dsimp only [WriteMixedHostTables.install]
    split
    · dsimp only [host,install]
      split
      · rename_i missing
        exact False.elim (by rw [found] at missing; cases missing)
      · rename_i other h
        cases Option.some.inj (h.symm.trans found)
        rfl
    · rename_i other h
      exact False.elim (by rw [old] at h; cases h)
  rwa [same,offset] at physical

/-- Each generated resource slot discharges its own local constraints and guarantees. -/
theorem install_valid (remaining : Remaining image source target finish)
    (checked : ∀ i absent old missing, let t := (remaining i absent old missing).1; t.Constraints ∧ t.Guarantees) :
    ∀ i absent old, let t := (install run routed data hint packets remaining i absent old).1; t.Constraints ∧ t.Guarantees := by
  intro i absent old
  dsimp only [install]
  split
  · exact checked i absent old _
  · exact table_valid run routed data hint packets _

end SP1Clean.Export.WriteMixedFixedResources
