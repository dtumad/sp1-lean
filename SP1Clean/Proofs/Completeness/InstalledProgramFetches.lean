module

public import SP1Clean.Proofs.Completeness.InstalledInstructionTables
public import SP1Clean.Soundness.TypedProgram

/-! # Program requests of generated ordinary instruction tables

Each physical instruction row supplies its decoded Program payload and activity bit.
The active prefix requests one message per routed event. Every padded row retains
its single zero-weight Program interaction.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.InstalledInstructionTables
open Air.Flat Circuit WitnessGeneration Soundness Channels

/-- Read the generated Program payload using the same decoder as instruction soundness. -/
@[expose] noncomputable def programPayload (id : InstructionChipId) (data : ProverData SP1Field) (physical : Array SP1Field) : ProgramMsg SP1Field :=
  programMessageOfView ((supportedChipFor id).decodeRow data physical).view

/-- The full physical Program ledger keeps one gated pull for every active and padded row. -/
theorem table_program (id : InstructionChipId) (events : List id.Event) (data : ProverData SP1Field)
    (hint : ProverHint SP1Field) (bounded : demandHeight events.length ≤ UInt64.size) (valid : ∀ e ∈ events, id.Valid e) :
    let built := table id events data hint bounded
    built.interactionsWith programChannel.toRaw = built.table.map (fun physical =>
      let row := (supportedChipFor (p := SP1Prime) id).decodeRow built.data physical
      programChannel.pulledIfValue row.is_real (programPayload id built.data physical)) := by
  intro built
  rw [List.map_eq_flatMap]
  apply List.flatMap_congr
  intro row used
  have checked := constraints_at id events data hint bounded valid built.data row used
  rw [Operations.ConstraintsHold,ProtectedOrdinaryReceipt.constraints,ProtectedOrdinaryReceipt.provider_constraints,
    ProtectedOrdinaryReceipt.lookups,ProtectedOrdinaryReceipt.provider_lookups] at checked
  have registered : supportedChipFor (p := SP1Prime) id ∈ supportedChips := List.mem_map.mpr ⟨id,id.mem_all,rfl⟩
  change (installedInstruction id).operations.interactionValuesWith programChannel.toRaw (Environment.fromArray row built.data) = _
  rw [Operations.interactionValuesWith,ProtectedOrdinaryReceipt.interactions id _ (ne_of_apply_ne RawChannel.name (by decide)),
    ProtectedOrdinaryReceipt.provider_interactions id _ (ne_of_apply_ne RawChannel.name (by decide))]
  exact supportedChip_programEmissionShape _ registered built.data row checked

/-- The physical unit pulls follow the active event bucket in order, with all operands intact. -/
theorem active_program (id : InstructionChipId) (events : List id.Event) (data : ProverData SP1Field)
    (hint : ProverHint SP1Field) (bounded : demandHeight events.length ≤ UInt64.size) (valid : ∀ e ∈ events, id.Valid e) :
    let built := table id events data hint bounded
    ((built.interactionsWith programChannel.toRaw).filter (fun i => decide (i.mult ≠ 0))) = events.map (fun e =>
      programChannel.pulledValue (programPayload id built.data ((installedInstruction id).buildRow (activeInput id e) built.data hint))) := by
  intro built
  rw [table_program id events data hint bounded valid]
  simp only [built,table,Table.build_data,Table.build_table,inputs_eq,List.map_append,List.map_replicate,
    List.map_map,Function.comp_def,List.filter_append]
  generalize (installedInstruction id).inputData _ data = generation
  have active := List.map_congr_left (l := events) (fun e used => congrArg
    (fun gate => programChannel.pulledIfValue gate
      (programPayload id generation ((installedInstruction id).buildRow (activeInput id e) generation hint)))
    (active_is_real id e (valid e used) generation generation hint))
  rw [active,padding_inactive]
  simp [Channel.pulledIfValue,Channel.pulledValue]

end SP1Clean.TraceGen.InstalledInstructionTables
