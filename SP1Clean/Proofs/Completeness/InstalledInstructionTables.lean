module

public import SP1Clean.Proofs.Completeness.Assembly
public import SP1Clean.Soundness.ProtectedOrdinaryReceipt
public import SP1Clean.Math.SP1Field
public import ToClean.Air.DemandPadding

/-! # Constructing the installed ordinary instruction tables

Each chronological bucket supplies its active rows in order. The suffix uses the actual
generation mode on the protected, receipt-publishing component, including DivRem's nonzero
denominator. Heights and receipt counts include all demand padding.
-/

public section

namespace SP1Clean.TraceGen

open Air.Flat Circuit WitnessGeneration Soundness

/-- The component used for ordinary rows at the installed field, including
store permissions and the ordinary successor receipt. -/
abbrev installedInstruction (id : InstructionChipId) : Component SP1Field :=
  ProtectedOrdinaryReceipt.component id

namespace InstalledInstructionTables

/-- Adding permissions and publishing a receipt leave the compiler's input contract unchanged. -/
@[expose, reducible] def compiler (id : InstructionChipId) :
    InstructionCompiler id.Valid (installedInstruction id).circuit.ProverAssumptions := by
  let original := instructionCompiler (p := SP1Prime) id
  cases id <;> exact original

/-- Pack an active event using the registered family compiler. -/
@[expose] def activeInput (id : InstructionChipId) := (compiler id).active

/-- The registered inactive input used by the physical generator. -/
@[expose] def paddingInput (id : InstructionChipId) := (compiler id).padding

/-- The physical generator and the proved local contract use literally the same packed input. -/
theorem generation_padding (id : InstructionChipId) :
    ∃ mode, (installedInstruction id).generation = .demand mode ∧ mode.padding = paddingInput id := by
  cases id <;> refine ⟨_, rfl, ?_⟩ <;>
    first | rfl | apply ProvableType.toElements_inj_iff.mp; decide +kernel

/-- The per-chip physical input sequence, in scheduler order. -/
@[expose] def inputs (id : InstructionChipId) (events : List id.Event) : List ((installedInstruction id).Input SP1Field) :=
  (compiler id).inputs events (demandPadding events.length)

/-- Expand the demand suffix while keeping the installed active and padding encoders folded. -/
theorem inputs_eq (id : InstructionChipId) (events : List id.Event) :
    inputs id events =
      events.map (activeInput id) ++ List.replicate (demandPadding events.length) (paddingInput id) :=
  rfl

@[simp] theorem inputs_length (id : InstructionChipId) (events : List id.Event) :
    (inputs id events).length = demandHeight events.length := by
  rw [inputs, InstructionCompiler.inputs_length, add_demandPadding]

/-- Build the physical rows of the installed component with Clean's canonical row generator. -/
@[expose] def table (id : InstructionChipId) (events : List id.Event) (data : ProverData SP1Field)
    (hint : ProverHint SP1Field) (bounded : demandHeight events.length ≤ UInt64.size) : Table SP1Field :=
  Table.build (installedInstruction id) (inputs id events) ((installedInstruction id).inputData (inputs id events) data)
    hint (by rwa [inputs_length]) (by
      obtain ⟨mode, hmode, _⟩ := generation_padding id
      simp [Component.FixedRowsMatch, hmode]) ((installedInstruction id).inputData_consistent _ data)

/-- The exact installed rows satisfy all assertions, fixed lookups and channel guarantees. -/
theorem table_valid (id : InstructionChipId) (events : List id.Event) (data : ProverData SP1Field)
    (hint : ProverHint SP1Field) (bounded : demandHeight events.length ≤ UInt64.size)
    (valid : ∀ e ∈ events, id.Valid e) :
    (table id events data hint bounded).Constraints ∧ (table id events data hint bounded).Guarantees :=
  Table.build_valid _ _ _ _ _ _ _ ((compiler id).inputs_valid valid _ hint)

/-- Every physical row remains checked when the complete inventory supplies its canonical data. -/
theorem constraints_at (id : InstructionChipId) (events : List id.Event) (data : ProverData SP1Field)
    (hint : ProverHint SP1Field) (bounded : demandHeight events.length ≤ UInt64.size)
    (valid : ∀ e ∈ events, id.Valid e) (evaluation : ProverData SP1Field) :
    ∀ row ∈ (table id events data hint bounded).table,
      (installedInstruction id).operations.ConstraintsHold (Environment.fromArray row evaluation) := by
  intro row member
  apply (installedInstruction id).constraintsHold_setData (data := (table id events data hint bounded).data)
  · rw [ProtectedOrdinaryReceipt.lookups, ProtectedOrdinaryReceipt.provider_lookups,
      supportedChipFor_lookups_empty]
  · exact (table_valid id events data hint bounded valid).1 row member

@[simp] theorem table_length (id : InstructionChipId) (events : List id.Event) (data : ProverData SP1Field)
    (hint : ProverHint SP1Field) (bounded : demandHeight events.length ≤ UInt64.size) :
    (table id events data hint bounded).length = demandHeight events.length := by
  simp only [table, Table.build_length, inputs_length]

/-- The entire receipt ledger is decoded from the registered physical rows in sequence. -/
theorem table_receipts (id : InstructionChipId) (events : List id.Event) (data : ProverData SP1Field)
    (hint : ProverHint SP1Field) (bounded : demandHeight events.length ≤ UInt64.size) :
    let built := table id events data hint bounded
    built.interactionsWith InstructionReceipt.channel.toRaw =
      built.table.map (fun physical =>
        let row := (supportedChipFor (p := SP1Prime) id).decodeRow built.data physical
        InstructionReceipt.channel.pushedIfValue row.is_real (statePushMessage row)) := by
  dsimp only
  simp only [Table.interactionsWith, Table.environment, table, Table.build_component, Table.build_data,
    ProtectedOrdinaryReceipt.row_receipt, List.map_eq_flatMap]

/-- A disabled receipt still costs one physical occurrence. -/
theorem table_receipt_count (id : InstructionChipId) (events : List id.Event) (data : ProverData SP1Field)
    (hint : ProverHint SP1Field) (bounded : demandHeight events.length ≤ UInt64.size) :
    ((table id events data hint bounded).interactionsWith InstructionReceipt.channel.toRaw).length =
      demandHeight events.length := by
  rw [table_receipts, List.length_map]
  exact table_length id events data hint bounded

private theorem padding_gate (id : InstructionChipId)
    (cols : (supportedChipFor (p := SP1Prime) id).kind.Cols SP1Field) :
    ((supportedChipFor (p := SP1Prime) id).kind.view (paddingInput id) cols).is_real = 0 := by
  cases id <;> dsimp only [paddingInput]
  all_goals try rfl
  case loadByte =>
    change LoadByteChip.isReal (0 : LoadByteChip.Inputs SP1Field) = 0
    decide +kernel
  case loadHalf =>
    change LoadHalfChip.isReal (0 : LoadHalfChip.Inputs SP1Field) = 0
    decide +kernel
  case loadWord =>
    change LoadWordChip.isReal (0 : LoadWordChip.Inputs SP1Field) = 0
    decide +kernel
  case loadDouble =>
    change (0 : LoadDoubleChip.Inputs SP1Field).is_real = 0
    decide +kernel
  case loadX0 =>
    change LoadX0Chip.isReal (0 : LoadX0Chip.Inputs SP1Field) = 0
    decide +kernel
  case storeByte =>
    change (0 : StoreByteChip.Inputs SP1Field).is_real = 0
    decide +kernel
  case storeHalf =>
    change (0 : StoreHalfChip.Inputs SP1Field).is_real = 0
    decide +kernel
  case storeWord =>
    change (0 : StoreWordChip.Inputs SP1Field).is_real = 0
    decide +kernel
  case storeDouble =>
    change (0 : StoreDoubleChip.Inputs SP1Field).is_real = 0
    decide +kernel

/-- The decoded activity of a physical padding row is zero, even at different evaluation data. -/
theorem padding_inactive (id : InstructionChipId) (data evaluation : ProverData SP1Field)
    (hint : ProverHint SP1Field) :
    ((supportedChipFor (p := SP1Prime) id).decodeRow evaluation
      ((installedInstruction id).buildRow (paddingInput id) data hint)).is_real = 0 := by
  let chip := supportedChipFor (p := SP1Prime) id
  let env := Environment.fromArray ((installedInstruction id).buildRow (paddingInput id) data hint) evaluation
  change (chip.kind.view ((installedInstruction id).rowInput env) (chip.table.rowOutput env)).is_real = 0
  rw [(installedInstruction id).rowInput_buildRow (paddingInput id) data evaluation hint]
  exact padding_gate id _

private theorem active_gate (id : InstructionChipId) (event : id.Event) (valid : id.Valid event)
    (cols : (supportedChipFor (p := SP1Prime) id).kind.Cols SP1Field) :
    ((supportedChipFor (p := SP1Prime) id).kind.view (activeInput id event) cols).is_real = 1 := by
  cases id <;> try rfl
  case bitwise => exact (bitwiseFlags_spec (p := SP1Prime) valid.2).2.2.2
  case lt => exact (ltFlags_spec (p := SP1Prime) valid.2).2.2
  case shiftLeft => exact (shiftLeftFlags_spec (p := SP1Prime) valid.2).2.2
  case shiftRight => exact (shiftRightFlags_spec (p := SP1Prime) valid.2).2.2.2.2
  case branch => exact ITypeEvent.toBranchInputs_is_real valid.2.1
  case mul => exact (mulFlags_spec (p := SP1Prime) valid.2).2.2.2.2.2
  case loadByte =>
    change LoadByteChip.isReal (MemoryEvent.toLoadByteInputs event) = (1 : SP1Field)
    by_cases h : event.opcode = 29 <;> simp [LoadByteChip.isReal, MemoryEvent.toLoadByteInputs, h]
  case loadHalf =>
    change LoadHalfChip.isReal (MemoryEvent.toLoadHalfInputs event) = (1 : SP1Field)
    by_cases h : event.opcode = 30 <;> simp [LoadHalfChip.isReal, MemoryEvent.toLoadHalfInputs, h]
  case loadWord =>
    change LoadWordChip.isReal (MemoryEvent.toLoadWordInputs event) = (1 : SP1Field)
    by_cases h : event.opcode = 31 <;> simp [LoadWordChip.isReal, MemoryEvent.toLoadWordInputs, h]
  case loadX0 =>
    change LoadX0Chip.isReal (MemoryEvent.toLoadX0Inputs event) = (1 : SP1Field)
    rcases valid.2 with (h | h) | ⟨(h | h), _⟩ | ⟨(h | h), _⟩ | ⟨h, _⟩ <;>
      simp [LoadX0Chip.isReal, MemoryEvent.toLoadX0Inputs, h]

/-- The decoded activity of each correctly routed event survives generation and data replacement. -/
theorem active_is_real (id : InstructionChipId) (event : id.Event) (valid : id.Valid event)
    (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) :
    ((supportedChipFor (p := SP1Prime) id).decodeRow evaluation
      ((installedInstruction id).buildRow (activeInput id event) data hint)).is_real = 1 := by
  let chip := supportedChipFor (p := SP1Prime) id
  let env := Environment.fromArray ((installedInstruction id).buildRow (activeInput id event) data hint) evaluation
  change (chip.kind.view ((installedInstruction id).rowInput env) (chip.table.rowOutput env)).is_real = 1
  rw [(installedInstruction id).rowInput_buildRow (activeInput id event) data evaluation hint]
  exact active_gate id event valid _

/-- The installed receipt ledger has an ordered unit-weight prefix and a zero-weight suffix. -/
theorem receipt_weights (id : InstructionChipId) (events : List id.Event)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (bounded : demandHeight events.length ≤ UInt64.size)
    (valid : ∀ e ∈ events, id.Valid e) :
    ((table id events data hint bounded).interactionsWith InstructionReceipt.channel.toRaw).map (·.mult) =
      List.replicate events.length 1 ++ List.replicate (demandPadding events.length) 0 := by
  rw [table_receipts]
  simp only [table, Table.build_table, Table.build_data, inputs_eq, List.map_append, List.map_replicate,
    List.map_map, Function.comp_def, Channel.pushedIfValue, padding_inactive]
  congr 1
  calc _ = events.map (fun _ => (1 : SP1Field)) :=
          List.map_congr_left (fun e he => active_is_real id e (valid e he) _ _ hint)
       _ = _ := by simp

/-- Dropping the active input prefix leaves every zero-multiplicity receipt, in its physical slot. -/
theorem padding_receipt_weights (id : InstructionChipId) (events : List id.Event)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (bounded : demandHeight events.length ≤ UInt64.size) :
    ((((table id events data hint bounded).interactionsWith InstructionReceipt.channel.toRaw).drop
      events.length).map (·.mult)) = List.replicate (demandPadding events.length) 0 := by
  rw [table_receipts]
  simp [table, inputs_eq, Channel.pushedIfValue, padding_inactive]

end InstalledInstructionTables

end SP1Clean.TraceGen
