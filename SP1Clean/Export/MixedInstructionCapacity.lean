module

public import SP1Clean.Export.WriteMixedSourceRecords
import SP1Clean.Export.OrdinaryRowCapacity
import SP1Clean.Export.FixedImageCapacity
public import SP1Clean.Export.InstalledFixedPreset
public import SP1Clean.Proofs.Completeness.MixedProgramFetches

/-! # Program and Byte costs of the mixed instruction tape

The 25 ordinary tables and the ECALL table divide one routed instruction stream. Each
bucket pads independently, including empty buckets. The fixed Program ROM uses the
same authenticated image as the stream.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteMixedSourceTables
open Circuit Air.Flat Channels Soundness Semantics Machine TraceGen FormalModel.Shard
open WriteProbe.AccessInventory WriteSourceRegistry WitnessGeneration

/-- Original instruction fetchers in physical order, through the guarded ECALL component. -/
@[expose] def instructionFetchers (src : Source → Table SP1Field) : List (Table SP1Field) :=
  InstructionChipId.all.map (fun id => src (.ordinary id)) ++ [src (.host .ecall)]

private theorem partition_length (rows : List MixedCompiledRow) :
    (rows.filterMap MixedCompiledRow.ordinaryObservation?).length +
      (rows.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases row <;> simp only [List.filterMap_cons,MixedCompiledRow.ordinaryObservation?,
      MixedCompiledRow.syscallInput?,List.length_cons] <;> omega

private theorem ecall_names :
    InstalledAssembly.rowOccurrences (original (.host .ecall)) "SP1Program" = 1 ∧
    InstalledAssembly.rowOccurrences (original (.host .ecall)) "SP1Byte" ≤ 126 := by
  simp only [InstalledAssembly.rowOccurrences,Component.interactions_eq]
  let sites := ((HostCallChip.main (p := SP1Prime) (varFromOffset SyscallInstrsChip.Inputs 0)).operations
    (size SyscallInstrsChip.Inputs)).interactions
  change sites.countP (·.channel.name == "SP1Program") = 1 ∧ sites.countP (·.channel.name == "SP1Byte") ≤ 126
  dsimp only [sites]
  simp only [HostCallChip.main,CoreSyscallChip.circuit,CoreSyscallChip.main,SyscallCodeGuard.circuit,SyscallInstrsChip.circuit,
    SyscallInstrsChip.main,circuit_norm,GeneralFormalCircuit.toSubcircuit_interactions,FormalAssertion.toSubcircuit_interactions,
    Readers.CPUState.circuit,Readers.CPUState.main,Readers.RegisterAccessCols.circuit,Readers.RegisterAccessCols.main,
    Readers.RegisterAccessTimestamp.circuit,Readers.RegisterAccessTimestamp.main,IsZeroOperation.circuit,IsZeroOperation.main,
    U16toU8OperationSafe.circuit,U16toU8OperationSafe.main,Gadgets.Equality.main,
    SyscallInstrsChip.CommitArm.circuit,SyscallInstrsChip.CommitArm.main,SyscallInstrsChip.DispatchArm.circuit,
    SyscallInstrsChip.DispatchArm.main,SyscallInstrsChip.FieldBoundArm.circuit,SyscallInstrsChip.FieldBoundArm.main,
    SyscallInstrsChip.PcArm.circuit,SyscallInstrsChip.PcArm.main,SyscallInstrsChip.WriteArm.circuit,SyscallInstrsChip.WriteArm.main,
    U16CompareOperation.circuit,U16CompareOperation.main]
  decide +kernel

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (keys : List ℕ)

/-- The independently padded physical instruction tables together use at most twice the
number of genuine events, even when a shard interleaves ordinary instructions and ECALLs. -/
theorem fetcher_heights :
    ((instructionFetchers (sourcesForKeys run routed data hint keys)).map Table.length).sum ≤ 2 * events.length := by
  let src := sourcesForKeys run routed data hint keys
  let ordinary := rows.filterMap MixedCompiledRow.ordinaryObservation?
  let syscalls := rows.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))
  have h (id : InstructionChipId) : (src (.ordinary id)).length = EventBuckets.paddedHeight ordinary id := by
    rw [show src (.ordinary id) = _ from sourcesForKeys_later run routed data hint keys (.ordinary id)
      (by change 6 ≤ 7 + _; omega),table,InstalledInstructionTables.table_length]
    rfl
  have e : (src (.host .ecall)).length = demandHeight syscalls.length := by
    rw [show src (.host .ecall) = _ from sourcesForKeys_later run routed data hint keys (.host .ecall) (by decide),
      table,MixedSyscallTable.table_length]
  have pad := EventBuckets.sum_padded_heights ordinary
  have epad := (demandHeight_bounds syscalls.length).2
  have parts : ordinary.length + syscalls.length = rows.length := partition_length rows
  obtain ⟨_,same,size⟩ := admissibleExecution_routeMixedRows run.1
  have length : rows.length = events.length := Option.some.inj (routed.symm.trans same) ▸ size
  change ((instructionFetchers src).map Table.length).sum ≤ _
  simp only [instructionFetchers,List.map_append,List.map_map,Function.comp_def,h,List.map_cons,List.map_nil,
    e,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
  change (InstructionChipId.all.map (EventBuckets.paddedHeight ordinary)).sum + demandHeight syscalls.length ≤ _
  omega

private theorem fetcher_sites (ch : RawChannel SP1Field) (limit : ℕ)
    (ordinary : InstalledAssembly.ordinaryRowBound ch.name ≤ limit)
    (ecall : InstalledAssembly.rowOccurrences (original (.host .ecall)) ch.name ≤ limit) :
    ((instructionFetchers (sourcesForKeys run routed data hint keys)).flatMap (·.interactionsWith ch)).length ≤
      2 * events.length * limit := by
  let src := sourcesForKeys run routed data hint keys
  let ts := instructionFetchers src
  have width (t : Table SP1Field) (used : t ∈ ts) : t.component.channelWidth ch ≤ limit := by
    apply (InstalledAssembly.channelWidth_le_rowOccurrences _ _).trans
    rcases List.mem_append.mp used with member | member
    · obtain ⟨id,_,rfl⟩ := List.mem_map.mp member
      rw [show (src (.ordinary id)).component = _ from sourcesForKeys_registered run routed data hint keys _]
      exact (InstalledAssembly.ordinary_row_width id ch.name).trans ordinary
    · obtain rfl := List.mem_singleton.mp member
      rw [show (src (.host .ecall)).component = _ from sourcesForKeys_registered run routed data hint keys _]
      exact ecall
  change (ts.flatMap _).length ≤ _
  rw [List.length_flatMap]
  calc
    _ ≤ (ts.map (fun t => t.length * limit)).sum := List.sum_le_sum (fun t used => by
      rw [Table.interactionsWith_length]; exact Nat.mul_le_mul_left _ (width t used))
    _ ≤ _ := by rw [List.sum_map_mul_right]; exact Nat.mul_le_mul_right _ (fetcher_heights run routed data hint keys)

/-- Program counts include fixed ROM padding and every fetch site. Byte counts include
the padding and disabled sites of all 26 generated instruction tables. -/
theorem instruction_reservation {limits : ResourceLimits}
    (execution : ReleaseAdmissibleExecution limits SP1Prime image source target events)
    (preset : limits.LE InstalledAssembly.fixedProviderPreset) :
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events :=
      ⟨execution.1.mono (InstalledAssembly.nativeBounds preset),execution.2⟩
    let ts := instructionFetchers (sourcesForKeys run routed data hint keys)
    let rom := MixedProgramFetches.table run.1 routed data
    (rom.interactionsWith programChannel.toRaw ++ ts.flatMap (·.interactionsWith programChannel.toRaw)).length ≤ 2^29 + 2^22 ∧
      (ts.flatMap (·.interactionsWith byteChannel.toRaw)).length ≤ 528482304 := by
  intro run ts rom
  have count := execution.1.work.1.trans (show limits.events ≤ 2^21 from preset.1)
  have imageBound := (execution.1.fixed_image_headroom (show limits.boundaryBytes ≤ 2^29 + 124 from preset.2.2.2.2.2.2.2.2.2.1)).1
  have fetch := fetcher_sites run routed data hint keys programChannel.toRaw 1 (by decide) (Nat.le_of_eq ecall_names.1)
  have byte := fetcher_sites run routed data hint keys byteChannel.toRaw 126 (by decide) ecall_names.2
  have fixed := fixedProgram_occurrences image rom rfl
  simp only [List.length_append,fixed]
  change (ts.flatMap _).length ≤ _ at byte fetch
  omega

end SP1Clean.Export.WriteMixedSourceTables
