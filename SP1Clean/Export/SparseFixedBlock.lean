module

public import SP1Clean.Export.SparseHostBlock
public import SP1Clean.Export.SparseFixedMembership
public import SP1Clean.Proofs.Completeness.SparseFixedPayloads

/-! # The eleven verifier-fixed resources on the actual sparse retirement pass

The fixed ROM, both endpoint memberships and target checkers, write guard and interval
inventory, and immutable HINT sources all use the same chronological groups. WRITE
packets select the ordered boundary openings directly, before immutable counts are filled.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Machine FormalModel.Shard Export
open WriteAllocation WriteEffects WriteProbe.SparseBoundary

/-- The actual observed WRITE packets, independent of later immutable reader assignment. -/
@[expose] def observedPackets (groups : List Retirement) : List WriteObservations.Packet :=
  groups.filterMap fun r => r.host.write.map Witness.Prepared.packet

/-- Build all original fixed resources from the sparse pass and its outgoing queue store. -/
@[expose] def fixedTables? (image : ProgramImage) (source target : ExecutionSnapshot) (events : List ExecutionEvent)
    (groups : List Retirement) (cursor : SparseQueue.Cursor) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    Option (WriteMixedFixedResources.Index → Table SP1Field) := do
  let rows := groups.map Retirement.instruction
  let rom ← MixedProgramFetches.table? image rows data
  let permits ← WriteMixedFixedResources.permissionTables? image (MixedPermissionDemand.bytes events rows) data
  let hints ← fixedHintTables? source.host.io.hints (incoming source target groups cursor) data
  let ends := terminals source.sail.memorySnapshot (groups.flatMap Retirement.memory)
    (WriteBoundaryBuild.demandKeys events (observedPackets groups)) data hint
  let regs ← WriteMixedFixedResources.endpointTables? source.sail.memorySnapshot target.sail.memorySnapshot false ends data
  let ram ← WriteMixedFixedResources.endpointTables? source.sail.memorySnapshot target.sail.memorySnapshot true ends data
  return fun id => match id with
    | .program => rom
    | .initial wantRam => if wantRam then ram.1 else regs.1
    | .permission fixed => if fixed then permits.2 else permits.1
    | .hint word => if word then hints.2 else hints.1
    | .check wantRam => if wantRam then ram.2.1 else regs.2.1
    | .final wantRam => if wantRam then ram.2.2 else regs.2.2

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field)

/-- Every compiled table, including its physical rows and counts, agrees with the original resource. -/
theorem fixedTables?_of_cuts {groups : List Retirement} {out : SparseQueue.Cursor × AccessFrontier}
    (ending : AtCut image source events events.length out) (len : groups.length = events.length) (count : rows.length = events.length)
    (atRows : ∀ i event, events[i]? = some event → ∃ r, groups[i]? = some r ∧ Retirement.At image source events rows i event r) :
    fixedTables? image source target events groups out.1 data hint =
      some (WriteMixedFixedResources.table run routed data hint (observedPackets groups)) := by
  obtain ⟨inst,_,memory⟩ := physical_histories len count atRows
  let keys := WriteBoundaryBuild.demandKeys events (observedPackets groups)
  have endpoints := WriteMixedFixedResources.endpointTables?_of_execution run routed data hint keys
  simp only [fixedTables?,inst,memory,MixedProgramFetches.table?_of_execution run.1 routed,
    WriteMixedFixedResources.permissionTables?_of_execution run routed,incoming_of_cuts run.1 ending len atRows,
    fixedHintTables?_of_execution run.1,Bind.bind,Option.bind_some,Option.pure_def]
  rw [endpoints false,Option.bind_some,endpoints true,Option.bind_some]
  apply congrArg some
  funext id
  cases id <;> first | rfl | rename_i b; cases b <;> rfl

/-- One actual sparse pass produces all eleven fixed resources with their original physical
arrays for every provider bank and every public header. Its WRITE packets agree with those
of the existing semantic compiler for every immutable reader assignment. -/
theorem fixedTables?_of_release :
    ∃ (rows : List MixedCompiledRow)
      (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows),
      ∃ groups out fixed, retirements? image source events = some (groups,out) ∧
        fixedTables? image source target events groups out.1 data hint = some fixed ∧
        (∀ readers : Readers, ∃ entries, Witness.native? image source events readers = some entries ∧
          (Witness.inputs entries).packets = observedPackets groups) ∧
        ∀ finish header (bank : WriteMixedFixedResources.Remaining image source target finish) id,
          let packets := observedPackets groups
          let host := WriteMixedFixedResources.install run routed data hint packets bank
          let w := WriteMixedSourceTables.ofExecution run routed finish data hint header (WriteMixedHostTables.install run.1 data host) packets
          (w.tables.map Table.table)[WriteMixedFixedResources.position id]? = some (fixed id).table := by
  obtain ⟨rows,routed,count⟩ := admissibleExecution_routeMixedRows run.1
  obtain ⟨groups,out,made,ending,len,atRows⟩ := retirements?_of_admissible run.1 routed
  refine ⟨rows,routed,groups,out,_,made,fixedTables?_of_cuts run routed data hint ending len count atRows,?_,?_⟩
  · intro readers
    obtain ⟨_,written,_⟩ := host_inputs run.1 len atRows readers
    refine ⟨_,written,?_⟩
    simp only [Witness.inputs,List.map_filterMap,List.filterMap_map,observedPackets,Function.comp_def]
    apply List.filterMap_congr rfl
    intro r _
    cases eqn : r.host.write <;> rfl
  · intro finish header bank id
    exact WriteMixedFixedResources.original_arrays run routed data hint (observedPackets groups) header bank id

end SP1Clean.TraceGen.SparseTape
