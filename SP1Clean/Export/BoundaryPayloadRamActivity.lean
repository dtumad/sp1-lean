module

public import SP1Clean.Export.BoundaryPayloadSourceRecords
import SP1Clean.Soundness.TypedSelectors

/-! # Physical selector bits at every signed RAM publisher -/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Soundness BoundaryPayload

private theorem ordinary_gate (id : InstructionChipId) (used : id ∈ RamSources.instructions)
    (data : ProverData SP1Field) (cells : Array SP1Field) :
    let c := RamSources.original (.ordinary id used)
    let r : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id,cells⟩
    let env := Environment.fromArray cells data
    env ((RamSources.projection (.ordinary id used)).gate c.rowInputVar c.rowOffset) = (r.toChipRow data).is_real := by
  let env := Environment.fromArray cells data
  cases id <;> try solve | simp [RamSources.instructions] at used
  case loadByte =>
    change env ((varFromOffset LoadByteChip.Inputs 0).is_lb + (varFromOffset LoadByteChip.Inputs 0).is_lbu) = (valueFromOffset LoadByteChip.Inputs 0 env).is_lb + (valueFromOffset LoadByteChip.Inputs 0 env).is_lbu
    rw [← eval_varFromOffset_valueFromOffset LoadByteChip.Inputs 0 env]
    simp only [circuit_norm]
  case loadHalf =>
    change env ((varFromOffset LoadHalfChip.Inputs 0).is_lh + (varFromOffset LoadHalfChip.Inputs 0).is_lhu) = (valueFromOffset LoadHalfChip.Inputs 0 env).is_lh + (valueFromOffset LoadHalfChip.Inputs 0 env).is_lhu
    rw [← eval_varFromOffset_valueFromOffset LoadHalfChip.Inputs 0 env]
    simp only [circuit_norm]
  case loadWord =>
    change env ((varFromOffset LoadWordChip.Inputs 0).is_lw + (varFromOffset LoadWordChip.Inputs 0).is_lwu) = (valueFromOffset LoadWordChip.Inputs 0 env).is_lw + (valueFromOffset LoadWordChip.Inputs 0 env).is_lwu
    rw [← eval_varFromOffset_valueFromOffset LoadWordChip.Inputs 0 env]
    simp only [circuit_norm]
  case loadDouble =>
    change env ((varFromOffset LoadDoubleChip.Inputs 0).is_real) = (valueFromOffset LoadDoubleChip.Inputs 0 env).is_real
    rw [← eval_varFromOffset_valueFromOffset LoadDoubleChip.Inputs 0 env]
    simp only [circuit_norm]
  case loadX0 =>
    change env ((varFromOffset LoadX0Chip.Inputs 0).is_lb + (varFromOffset LoadX0Chip.Inputs 0).is_lbu + (varFromOffset LoadX0Chip.Inputs 0).is_lh + (varFromOffset LoadX0Chip.Inputs 0).is_lhu + (varFromOffset LoadX0Chip.Inputs 0).is_lw + (varFromOffset LoadX0Chip.Inputs 0).is_lwu + (varFromOffset LoadX0Chip.Inputs 0).is_ld) = (valueFromOffset LoadX0Chip.Inputs 0 env).is_lb + (valueFromOffset LoadX0Chip.Inputs 0 env).is_lbu + (valueFromOffset LoadX0Chip.Inputs 0 env).is_lh + (valueFromOffset LoadX0Chip.Inputs 0 env).is_lhu + (valueFromOffset LoadX0Chip.Inputs 0 env).is_lw + (valueFromOffset LoadX0Chip.Inputs 0 env).is_lwu + (valueFromOffset LoadX0Chip.Inputs 0 env).is_ld
    rw [← eval_varFromOffset_valueFromOffset LoadX0Chip.Inputs 0 env]
    simp only [circuit_norm]
  case storeByte =>
    change env ((varFromOffset StoreByteChip.Inputs 0).is_real) = (valueFromOffset StoreByteChip.Inputs 0 env).is_real
    rw [← eval_varFromOffset_valueFromOffset StoreByteChip.Inputs 0 env]
    simp only [circuit_norm]
  case storeHalf =>
    change env ((varFromOffset StoreHalfChip.Inputs 0).is_real) = (valueFromOffset StoreHalfChip.Inputs 0 env).is_real
    rw [← eval_varFromOffset_valueFromOffset StoreHalfChip.Inputs 0 env]
    simp only [circuit_norm]
  case storeWord =>
    change env ((varFromOffset StoreWordChip.Inputs 0).is_real) = (valueFromOffset StoreWordChip.Inputs 0 env).is_real
    rw [← eval_varFromOffset_valueFromOffset StoreWordChip.Inputs 0 env]
    simp only [circuit_norm]
  case storeDouble =>
    change env ((varFromOffset StoreDoubleChip.Inputs 0).is_real) = (valueFromOffset StoreDoubleChip.Inputs 0 env).is_real
    rw [← eval_varFromOffset_valueFromOffset StoreDoubleChip.Inputs 0 env]
    simp only [circuit_norm]

private theorem ordinary_bool (id : InstructionChipId) (used : id ∈ RamSources.instructions) (data : ProverData SP1Field) (cells : Array SP1Field)
    (checked : (RamSources.original (.ordinary id used)).operations.ConstraintsHold (Environment.fromArray cells data)) :
    let c := RamSources.original (.ordinary id used)
    IsBool (Environment.fromArray cells data ((RamSources.projection (.ordinary id used)).gate c.rowInputVar c.rowOffset)) := by
  intro c
  rw [ordinary_gate]
  have spec := supportedChip_selectorConstraintShape (supportedChipFor (p := SP1Prime) id)
    (List.mem_map.mpr ⟨id,InstructionChipId.mem_all _,rfl⟩)
  apply spec data cells
  change (WriteProbe.OrdinarySources.component id).operations.ConstraintsHold _ at checked
  simpa only [Operations.ConstraintsHold,WriteProbe.OrdinarySources.constraints,WriteProbe.OrdinarySources.lookups,
    ProtectedOrdinaryReceipt.constraints,ProtectedOrdinaryReceipt.lookups,
    ProtectedOrdinaryReceipt.provider_constraints,ProtectedOrdinaryReceipt.provider_lookups] using checked

private theorem hint_bool (last : Bool) (env : Environment SP1Field) (checked : (RamSources.original (.hint last)).operations.ConstraintsHold env) :
    let c := RamSources.original (.hint last)
    IsBool (env ((RamSources.projection (.hint last)).gate c.rowInputVar c.rowOffset)) := by
  intro c
  let old := WriteProbe.HostSources.original (p := SP1Prime) (.word last)
  let marked := WriteProbe.HostSources.component (p := SP1Prime) (.word last)
  have cons : marked.operations.constraints = old.operations.constraints := Receipt.many_constraints _ _ (fun _ _ => trivial) _
  have look : marked.operations.lookups = old.operations.lookups := Receipt.many_lookups _ _ (fun _ _ => trivial) _
  change marked.operations.ConstraintsHold env at checked
  have raw : old.operations.ConstraintsHold env := by simpa only [Operations.ConstraintsHold,cons,look] using checked
  exact (HintReadCoverage.view last).activity_of_constraints env raw

/-- On any locally satisfying 125-table verifier witness, all eleven original
RAM selectors are Boolean, including every disabled row. -/
theorem ram_gate_bool (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) (checked : w.Constraints)
    (f : RamSources.Family) : ∀ g ∈ ramOccurrences ctx w f, IsBool g.1 := by
  intro g member
  let slot := sourceSlot ctx (.inl f)
  let t := slot.table w
  obtain ⟨cells, present, rfl⟩ := List.mem_map.mp member
  have ok := slot.table_constraints w checked cells present
  change t.component.operations.ConstraintsHold (t.environment cells) at ok
  rw [show t.component = RamSources.original f from slot.table_component w] at ok
  cases f with
  | ordinary id used => exact ordinary_bool id used t.data cells ok
  | hint last => exact hint_bool last (t.environment cells) ok

end SP1Clean.Export.NativeShard.SpatialReads.Payload
