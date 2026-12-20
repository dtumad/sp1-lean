module

public import SP1Clean.Export.WriteMixedFixedResources
public import ToClean.Air.ComputedReadCounts

/-! # Fixed source, target and permission tables from actual sparse client ledgers

The two source initializers, two target checkers and write guard emit the physical reads
used to fill their registered membership tables. The caller supplies the real ordered
terminal records, with no separate reader assignments or semantic provider proofs.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteMixedFixedResources
open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard WitnessGeneration
open WriteSourceRegistry WriteProbe.SparseBoundary

/-- Materialize the original guard and its fixed interval provider from real write-byte occurrences. -/
@[expose] def permissionTables? (image : ProgramImage) (bytes : List Nat) (data : ProverData SP1Field) : Option (Table SP1Field × Table SP1Field) := do
  if h : demandHeight bytes.length ≤ UInt64.size then
    let guard := PermissionTables.table image bytes data h
    let intervals ← (image.writePermissionTable (p := SP1Prime)).countedMembership? (WritePermissionProvider.membership_height_lt_uint64 image) guard data
    return (guard,intervals)
  else none

/-- Materialize the initial membership, target checker and target membership for one address kind. -/
@[expose] def endpointTables? (source target : MemorySnapshot) (ram : Bool) (ends : List (Terminal SP1Field)) (data : ProverData SP1Field) :
    Option (Table SP1Field × Table SP1Field × Table SP1Field) := do
  if h : demandHeight (ends.filter (fun r => r.ram == ram)).length ≤ UInt64.size then
    let init := initialTable source ram ends data h
    let check := MixedTargetMemory.checkTable source target ram ends data h
    let first ← (members source ram).countedMembership? (members_fit source ram) init data
    let last ← (MixedTargetMemory.targetMembers target ram).countedMembership? (MixedTargetMemory.targetMembers_fit target ram) check data
    return (first,check,last)
  else none

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (keys : List Nat)

private abbrev closing (target : ExecutionSnapshot) : HostHintQueue.State SP1Field := HostHintQueueBoundary.initial target.host.io.hints

private theorem inventory_channel {R : TypeMap} [ProvableType R] (t : StaticTable SP1Field R) (bounded) :
    t.channel.toRaw ∈ (t.component bounded).circuit.channels := List.mem_cons_self

/-- The permission guard and provider agree exactly with the existing released execution compiler. -/
theorem permissionTables?_of_execution :
    permissionTables? image (MixedPermissionDemand.bytes events rows) data =
      some (MixedPermissionDemand.guardTable run.1 routed data,MixedPermissionDemand.membershipTable run.1 routed data) := by
  let ens := base image source target (closing target)
  let t := image.writePermissionTable (p := SP1Prime)
  let guard := MixedPermissionDemand.guardTable run.1 routed data
  have actual : guard.component ∈ ens.tables :=
    List.mem_of_getElem? (registered_at image source target (closing target) (.permission false))
  have channel : t.channel.toRaw ∈ ens.channels :=
    ens.tables_channels _ (List.mem_of_getElem? (registered_at image source target (closing target) (.permission true)))
      (inventory_channel t (WritePermissionProvider.membership_height_lt_uint64 image))
  have counted : t.countedMembership? (WritePermissionProvider.membership_height_lt_uint64 image) guard data =
      some (MixedPermissionDemand.membershipTable run.1 routed data) := by
    apply t.countedMembership?_of_registered ens _ guard data actual channel
    exact (Option.some_get _).symm
  rw [permissionTables?,dite_eq_left (MixedPermissionDemand.fit run.1 routed)]
  change ((t.countedMembership? _ guard data).bind _) = _
  rw [counted]
  rfl

private theorem initial_installed (ram : Bool) :
    (client run.1 routed data hint keys false ram).component ∈ (base image source target (closing target)).tables := by
  apply List.mem_of_mem_take (i := 6)
  rw [boundary_prefix]
  cases ram
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- The membership counts are selected from the two real incoming and outgoing physical
readers. Every padded checker and membership array equals the semantic compiler's array. -/
theorem endpointTables?_of_execution (ram : Bool) :
    let tape := MixedMemoryHistory.stream image source events rows
    let ends := terminals source.sail.memorySnapshot tape keys data hint
    endpointTables? source.sail.memorySnapshot target.sail.memorySnapshot ram ends data = some
      (provider run.1 routed data hint keys false ram,client run.1 routed data hint keys true ram,provider run.1 routed data hint keys true ram) := by
  intro tape ends
  let ens := base image source target (closing target)
  let a := members source.sail.memorySnapshot ram
  let b := MixedTargetMemory.targetMembers target.sail.memorySnapshot ram
  let r := client run.1 routed data hint keys false ram
  let c := client run.1 routed data hint keys true ram
  have aUsed : a.channel.toRaw ∈ ens.channels :=
    ens.tables_channels _ (List.mem_of_getElem? (registered_at image source target (closing target) (.initial ram))) (inventory_channel a (members_fit _ ram))
  have bUsed : b.channel.toRaw ∈ ens.channels :=
    ens.tables_channels _ (List.mem_of_getElem? (registered_at image source target (closing target) (.final ram))) (inventory_channel b (MixedTargetMemory.targetMembers_fit _ ram))
  have cUsed : c.component ∈ ens.tables := by
    have located := registered_at image source target (closing target) (.check ram)
    cases ram <;> exact List.mem_of_getElem? located
  have first : a.countedMembership? (members_fit _ ram) r data = some (provider run.1 routed data hint keys false ram) := by
    apply a.countedMembership?_of_registered ens _ r data (initial_installed run routed data hint keys ram) aUsed
    exact (Option.some_get _).symm
  have last : b.countedMembership? (MixedTargetMemory.targetMembers_fit _ ram) c data = some (provider run.1 routed data hint keys true ram) := by
    apply b.countedMembership?_of_registered ens _ c data cUsed bUsed
    exact (Option.some_get _).symm
  have fit := terminal_count_fit ram source.sail.memorySnapshot tape keys (MixedMemoryHistory.canonical run.1 routed) data hint
  rw [endpointTables?,dite_eq_left fit]
  change ((a.countedMembership? _ r data).bind fun a' => (b.countedMembership? _ c data).bind fun b' => some (a',c,b')) = _
  rw [first,Option.bind_some,last,Option.bind_some]

end SP1Clean.Export.WriteMixedFixedResources
