module

public import SP1Clean.Proofs.Completeness.OrdinaryRegisterLedger
public import SP1Clean.Proofs.Completeness.OrdinaryProgramFetches
import SP1Clean.Proofs.Completeness.InstalledProgramPayload
import SP1Clean.Alignment.Chips.FixedProgramProvider.Bridge
import SP1Clean.Soundness.SyscallGrounding
import SP1Clean.Soundness.FetchDiscriminant

/-! # Semantic effects of generated ordinary instruction rows

The original chip's bundled witness theorem supplies the local constraints and channel
guarantees. The exact Program message grounds its decode in the public image. Binding its
typed Memory inputs to the actual source then identifies the generated result with Sail's
deterministic step, including the updated RAM word of a store.
-/

public section

open Clean

namespace SP1Clean.TraceGen.OrdinaryMemory

open Circuit Air.Flat Channels Semantics Soundness FormalModel.Shard
open Semantics Soundness

/-- Byte, Program and Memory guarantees of the real original instruction follow from its
constructed input. The two installed wrappers preserve each of these original channel lists. -/
theorem generated_inputs (id : InstructionChipId) (e : id.Event) (valid : id.Valid e)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let cells := (installedInstruction id).buildRow (InstalledInstructionTables.activeInput id e) data hint
    let r : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
    DecodedRowStaticInputs r data ∧
      r.chip.table.operations.ChannelGuarantees memoryChannel.toRaw (r.environment data) := by
  intro cells r
  have full := ((installedInstruction id).buildRow_constraintsHold (InstalledInstructionTables.activeInput id e) data hint
    ((InstalledInstructionTables.compiler id).active_valid e valid data hint)).2
  have kept (ch : RawChannel SP1Field) (permission : ch ≠ WritePermissionProvider.channel.toRaw)
      (receipt : ch ≠ InstructionReceipt.channel.toRaw) :
      r.chip.table.operations.ChannelGuarantees ch (r.environment data) := by
    rw [Operations.ChannelGuarantees, ← Operations.forall_interactionsWith_iff]
    intro i member
    change i ∈ (supportedChipFor id).table.operations.interactionsWith ch at member
    rw [← ProtectedOrdinaryReceipt.provider_interactions id ch permission,
      ← ProtectedOrdinaryReceipt.interactions id ch receipt] at member
    exact full i (List.mem_filter.mp member).1
  have reg : supportedChipFor (p := SP1Prime) id ∈ supportedChips := List.mem_map.mpr ⟨id, id.mem_all, rfl⟩
  exact ⟨⟨reg, active_constraints id e valid data data hint, kept _ (ne_of_apply_ne RawChannel.name (by decide)) (ne_of_apply_ne RawChannel.name (by decide)),
    kept _ (ne_of_apply_ne RawChannel.name (by decide)) (ne_of_apply_ne RawChannel.name (by decide))⟩, kept _ (ne_of_apply_ne RawChannel.name (by decide)) (ne_of_apply_ne RawChannel.name (by decide))⟩

/-- The full Program payload from an active constructed row decodes as an ordinary instruction
in the verifier's ROM, including all operand modes used to reach the generated effect. -/
theorem generated_decode {image : ProgramImage} (imageValid : image.Valid)
    (id : InstructionChipId) (e : id.Event) (valid : id.Valid e)
    (route : InstructionProgram.opcode id e ∈ id.route.opcodes.map Opcode.toNat)
    (listed : InstructionProgram.message id e ∈ image.programRows) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let cells := (installedInstruction id).buildRow (InstalledInstructionTables.activeInput id e) data hint
    let r : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
    decodedInROM image.program (programAccess (r.toChipRow data).view).toRow := by
  intro cells r
  have physical := InstructionProgram.active_payload id e valid route data data hint
  change programMessageOfView (r.toChipRow data).view = _ at physical
  have committed := FixedProgramProvider.Preprocessed.programRow_committed imageValid (physical ▸ listed)
  rw [rowOfMsg_programMessageOfView] at committed
  have static := (generated_inputs id e valid data hint).1
  have active := InstalledInstructionTables.active_is_real id e valid data data hint
  rw [image.program_eq imageValid]
  exact committed.decoded_of_opcode_ne
    (supportedChip_fetchDiscriminantShape r.chip static.registered data r.physical static.constraints static.byte active)

/-- Binding the real pulls to the incoming state identifies the generated row's complete
architectural effect and all its outgoing value classifications on the actual Sail successor. -/
theorem effect_of_pulls (id : InstructionChipId) (e : id.Event) (valid : id.Valid e)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) {program : GuestProgram} {source target : SailState}
    (configured : SailConfigured source) (rom : RomLoaded program source) (sail : SailStep source target) :
    let cells := (installedInstruction id).buildRow (InstalledInstructionTables.activeInput id e) data hint
    let r : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
    let v := (r.toChipRow data).view
    let rf := r.ordinaryRowFacts data
    decodedInROM program (programAccess v).toRow →
      source.regs.get? LeanRV64D.Register.PC = some (rcvPcOf (stateAccess v)) →
      MemoryPullsBound rf source →
      RowWiring v rf ∧ RowEffect program v source target := by
  intro cells r v rf decoded pc pulls
  obtain ⟨static, memory⟩ := generated_inputs id e valid data hint
  have active := InstalledInstructionTables.active_is_real id e valid data data hint
  have contracts := supportedChip_groundingContracts r.chip static.registered
  have guard := contracts.routingLocal data r rfl static.constraints active _ decoded
  have inputs : DecodedRowOpenSoundnessInputs r data :=
    ⟨contracts.assumptionsLocal data r rfl static active _ decoded memory, memory⟩
  have wiring := contracts.wiringLocal data r rfl static active _ decoded inputs
  have operands : ValueOperandsBound v source := by
    constructor
    · intro idx reg key
      obtain ⟨m, used, location, word⟩ := wiring.opB_pull idx reg key
      simpa only [location, word, locContent, v] using pulls m used
    · intro idx reg key
      obtain ⟨m, used, location, word⟩ := wiring.opC_pull idx reg key
      simpa only [location, word, locContent, v] using pulls m used
  have a : SourceAValueBound v source := by
    intro idx key
    obtain ⟨m, used, location, word⟩ := wiring.opA_pull idx key
    simpa only [location, word, locContent, v] using pulls m used
  have ready := contracts.readinessLocal data r rfl static active guard _ decoded inputs source operands a pulls
  obtain ⟨next, step, effect⟩ := r.chip.kind.advance (r.toChipRow data).inputs
    (r.toChipRow data).cols data program source active (static.chipSpec inputs)
    configured rom pc operands decoded ready
  have same := Option.some.inj ((TimedGrounding.stepOnce_of_sailStep step).symm.trans (TimedGrounding.stepOnce_of_sailStep sail))
  exact ⟨wiring, same ▸ effect⟩

end SP1Clean.TraceGen.OrdinaryMemory
