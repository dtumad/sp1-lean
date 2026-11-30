import SP1Clean.Proofs.Completeness.InstalledInstructionTables
import SP1Clean.Soundness.TypedProgram

/-! # Program requests of generated ordinary instruction tables

Each physical instruction row supplies its decoded Program payload and activity bit.
The active prefix requests one message per routed event. Every padded row retains
its single zero-weight Program interaction.
-/

namespace SP1Clean.TraceGen.InstalledInstructionTables
open Air.Flat Circuit WitnessGeneration Soundness Channels
private abbrev F := ZMod SP1Prime
local notation "installed" => ProtectedOrdinaryReceipt.component (p := SP1Prime)
private abbrev program := (programChannel (p := SP1Prime)).toRaw

/-- Read the generated Program payload using the same decoder as instruction soundness. -/
noncomputable def programPayload (id : InstructionChipId) (data : ProverData F) (physical : Array F) : ProgramMsg F :=
  programMessageOfView ((supportedChipFor id).decodeRow data physical).view

/-- The full physical Program ledger keeps one gated pull for every active and padded row. -/
theorem table_program (id : InstructionChipId) (events : List id.Event) (data : ProverData F)
    (hint : ProverHint F) (bounded : demandHeight events.length ≤ UInt64.size) (valid : ∀ e ∈ events, id.Valid e) :
    let built := table id events data hint bounded
    built.interactionsWith program = built.table.map (fun physical =>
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
  change (installed id).operations.interactionValuesWith program (Environment.fromArray row built.data) = _
  rw [Operations.interactionValuesWith,ProtectedOrdinaryReceipt.interactions id _ (ne_of_apply_ne RawChannel.name (by decide)),
    ProtectedOrdinaryReceipt.provider_interactions id _ (ne_of_apply_ne RawChannel.name (by decide))]
  exact supportedChip_programEmissionShape _ registered built.data row checked

/-- The physical unit pulls follow the active event bucket in order, with all operands intact. -/
theorem active_program (id : InstructionChipId) (events : List id.Event) (data : ProverData F)
    (hint : ProverHint F) (bounded : demandHeight events.length ≤ UInt64.size) (valid : ∀ e ∈ events, id.Valid e) :
    let built := table id events data hint bounded
    ((built.interactionsWith program).filter (fun i => decide (i.mult ≠ 0))) = events.map (fun e =>
      programChannel.pulledValue (programPayload id built.data ((installed id).buildRow (activeInput id e) built.data hint))) := by
  intro built
  rw [table_program id events data hint bounded valid]
  simp only [built,table,Table.build_data,Table.build_table,inputs,List.map_append,List.map_replicate,
    List.map_map,Function.comp_def,List.filter_append]
  generalize (installed id).inputData _ data = generation
  have active := List.map_congr_left (l := events) (fun e used => congrArg
    (fun gate => programChannel.pulledIfValue gate
      (programPayload id generation ((installed id).buildRow (activeInput id e) generation hint)))
    (active_is_real id e (valid e used) generation generation hint))
  rw [active,padding_inactive]
  simp [Channel.pulledIfValue,Channel.pulledValue]

end SP1Clean.TraceGen.InstalledInstructionTables
