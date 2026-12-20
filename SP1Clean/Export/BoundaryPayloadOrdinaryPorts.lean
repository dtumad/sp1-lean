module

public import SP1Clean.Export.BoundaryPayloadSourceCells
public import SP1Clean.Export.BoundaryPayloadReplaySources
import SP1Clean.Proofs.Completeness.OrdinaryMemoryMessageShape
import SP1Clean.Alignment.Chips.LoadByteChip.Grounding
import SP1Clean.Alignment.Chips.LoadDoubleChip.Grounding
import SP1Clean.Alignment.Chips.LoadHalfChip.Grounding
import SP1Clean.Alignment.Chips.LoadWordChip.Grounding
import SP1Clean.Alignment.Chips.LoadX0Chip.Grounding
import SP1Clean.Alignment.Chips.StoreByteChip.Grounding
import SP1Clean.Alignment.Chips.StoreDoubleChip.Grounding
import SP1Clean.Alignment.Chips.StoreHalfChip.Grounding
import SP1Clean.Alignment.Chips.StoreWordChip.Grounding

/-! # The genuine decoded RAM transfer on every active ordinary instruction -/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Channels Semantics Soundness BoundaryPayload WriteObservationAssembly
open TraceGen.OrdinaryMemory TraceGen.MemoryHistoryAccess WriteProbe.OrdinarySources

/-- A decoded ordinary RAM port carries its real displaced and posted words at the
original CPU clock and the aligned key used by the original Memory circuit. -/
@[expose] def ordinaryMessage (v : Trace.RowView SP1Field) (r : Trace.RamAccessView SP1Field) : HostRamAccessChip.Message SP1Field :=
  let state := statePullOfView v
  ⟨state.clk_high,state.clk_low,r.address[0],r.address[1],r.address[2],r.priorValue,r.newValue⟩

private abbrev Ch := memoryChannel (p := SP1Prime)
/-- Read the instruction input in the representation selected by its physical chip. -/
local instance (id : InstructionChipId) : ProvableType (supportedChipFor (p := SP1Prime) id).kind.Inputs :=
  (supportedChipFor id).kind.provableInputs

/-- Decode the RAM publisher's columns using the selected instruction chip's layout. -/
local instance (id : InstructionChipId) : ProvableType (supportedChipFor (p := SP1Prime) id).kind.Cols :=
  (supportedChipFor id).kind.provableCols

private theorem load_prefix {chip : SupportedChip SP1Prime} (shape : LoadMemoryInteractionShape chip)
    (row : DecodedInstructionRow SP1Prime) (data : ProverData SP1Field) (same : row.chip = chip) :
    let v := (row.toChipRow data).view
    let r := decodedRamAccess row data
    ∃ tail, row.interactionsWith data Ch = TypedInteraction.pulledIfValue Ch v.is_real (ramPriorMessage r) ::
      TypedInteraction.pushedIfValue Ch v.is_real (ramPushMessage v r) :: tail := by
  obtain eq := shape.access_eq row data same
  change _ = some _ at eq
  simp only [decodedRamAccess, eq, Option.getD_some,shape.interactions row data same,loadMemoryInteractions]
  exact ⟨_,rfl⟩

private theorem immutable_prefix {chip : SupportedChip SP1Prime} (shape : ImmutableRamMemoryInteractionShape chip)
    (row : DecodedInstructionRow SP1Prime) (data : ProverData SP1Field) (same : row.chip = chip) :
    let v := (row.toChipRow data).view
    let r := decodedRamAccess row data
    ∃ tail, row.interactionsWith data Ch = TypedInteraction.pulledIfValue Ch v.is_real (ramPriorMessage r) ::
      TypedInteraction.pushedIfValue Ch v.is_real (ramPushMessage v r) :: tail := by
  have eq := shape.access_eq row data same
  simp only [decodedRamAccess, eq, Option.getD_some,shape.interactions row data same,immutableRamMemoryInteractions]
  exact ⟨_,rfl⟩

private theorem first_ports (id : InstructionChipId) (isRam : id ∈ RamSources.instructions)
    (row : DecodedInstructionRow SP1Prime) (data : ProverData SP1Field) (eq : row.chip = supportedChipFor id) :
    let v := (row.toChipRow data).view
    let r := decodedRamAccess row data
    ∃ tail, row.interactionsWith data Ch = TypedInteraction.pulledIfValue Ch v.is_real (ramPriorMessage r) ::
      TypedInteraction.pushedIfValue Ch v.is_real (ramPushMessage v r) :: tail := by
  cases id <;> try solve | simp [RamSources.instructions] at isRam
  case loadByte => exact load_prefix loadByteChip_loadMemoryInteractionShape row data eq
  case loadHalf => exact load_prefix loadHalfChip_loadMemoryInteractionShape row data eq
  case loadWord => exact load_prefix loadWordChip_loadMemoryInteractionShape row data eq
  case loadDouble => exact load_prefix loadDoubleChip_loadMemoryInteractionShape row data eq
  case loadX0 => exact immutable_prefix loadX0Chip_immutableRamMemoryInteractionShape row data eq
  case storeByte => exact immutable_prefix storeByteChip_immutableRamMemoryInteractionShape row data eq
  case storeHalf => exact immutable_prefix storeHalfChip_immutableRamMemoryInteractionShape row data eq
  case storeWord => exact immutable_prefix storeWordChip_immutableRamMemoryInteractionShape row data eq
  case storeDouble => exact immutable_prefix storeDoubleChip_immutableRamMemoryInteractionShape row data eq

private theorem first_two {A B : Type} (xs : List A) (f : A → B) {a b : B} {tail : List B}
    (eq : xs.map f = a :: b :: tail) (n : 2 ≤ xs.length) :
    f (xs[0]'(by omega)) = a ∧ f (xs[1]'(by omega)) = b := by
  cases xs with
  | nil => simp at n
  | cons x xs => cases xs with
    | nil => simp at n
    | cons y ys => exact ⟨(List.cons.inj eq).1,(List.cons.inj (List.cons.inj eq).2).1⟩

private theorem write_eval (env : Environment SP1Field) (i : ChannelInteraction Ch) (direction : i.direction = .push) :
    i.toRaw.eval env = Ch.pushedIfValue (env i.mult) (eval env i.msg) := by
  obtain ⟨direction', mult, msg⟩ := i
  change direction' = .push at direction
  subst direction'
  exact (Channel.eval_pushedIf (channel := Ch) (enabled := mult) (msg := msg) (env := env)).trans
    (congrArg (fun gate => Ch.pushedIfValue gate (eval env msg)) (ProvableType.Clean.eval_field env mult))

private def pack {R : Type} (s : Channels.StateMsg R) (old new : Channels.MemoryMsg R) : HostRamAccessChip.Message R :=
  ⟨s.clk_high,s.clk_low,old.addr0,old.addr1,old.addr2,old.value,new.value⟩

private theorem pack_eval (env : Environment SP1Field) (s : Channels.StateMsg (Expression SP1Field))
    (old new : Channels.MemoryMsg (Expression SP1Field)) :
    eval env (pack s old new) = pack (eval env s) (eval env old) (eval env new) := by
  rcases s with ⟨_,_,_,_,_⟩
  rcases old with ⟨_,_,_,_,_,_⟩
  rcases new with ⟨_,_,_,_,_,_⟩
  simp only [pack,circuit_norm]

/-- The evaluated original RAM publisher carries precisely the prior and post of the
decoded ordinary row, even when the row is disabled. -/
theorem ordinary_port (id : InstructionChipId) (isRam : id ∈ RamSources.instructions)
    (data : ProverData SP1Field) (cells : Array SP1Field) :
    let row : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id,cells⟩
    let c := RamSources.original (.ordinary id isRam)
    let proj := RamSources.projection (.ordinary id isRam)
    let env := row.environment data
    (env (proj.gate c.rowInputVar c.rowOffset), eval env (proj.message c.rowInputVar c.rowOffset)) =
      ((row.toChipRow data).is_real, ordinaryMessage (row.toChipRow data).view (decodedRamAccess row data)) := by
  intro row c proj env
  let input := varFromOffset (F := SP1Field) (supportedChipFor (p := SP1Prime) id).kind.Inputs 0
  let off := size (supportedChipFor (p := SP1Prime) id).kind.Inputs
  let bus := (layout id).memory input off
  have length : 2 ≤ bus.length := by cases id <;> exact of_decide_eq_true rfl
  let old := bus[0]'(by omega)
  let new := bus[1]'(by omega)
  let v := (row.toChipRow data).view
  let r := decodedRamAccess row data
  let state := (layout id).incoming input
  obtain ⟨tail,ports⟩ := first_ports id isRam row data rfl
  have ledger := congrArg (List.map TypedInteraction.raw) ports
  rw [DecodedInstructionRow.interactionsWith_raw] at ledger
  simp only [Operations.interactionValuesWith, Component.interactionsWith_eq, Component.rowOperations] at ledger
  change ((((supportedChipFor id).circuit.main input).operations off).interactionsWith Ch.toRaw).map (AbstractInteraction.eval env) = _ at ledger
  rw [original_memory] at ledger
  simp only [List.map_map,Function.comp_def,List.map_cons,TypedInteraction.pulledIfValue_raw,TypedInteraction.pushedIfValue_raw] at ledger
  have pair := first_two bus (fun i => i.toRaw.eval env) ledger length
  have signed := RamSources.ordinary_pair id isRam input off
  have pull := (evaluated_pull env old signed.1).symm.trans pair.1
  have post := (write_eval env new signed.2.1).symm.trans pair.2
  have gate : env old.mult = v.is_real := congrArg Interaction.mult pull
  have oldEq : eval env old.msg = ramPriorMessage r :=
    ProvableType.toElements_inj_iff.mp (Vector.toArray_inj.mp (congrArg Interaction.msg pull))
  have newEq : eval env new.msg = ramPushMessage v r :=
    ProvableType.toElements_inj_iff.mp (Vector.toArray_inj.mp (congrArg Interaction.msg post))
  have orig := incoming_agrees (p := SP1Prime) id input off env
  have authenticClock : eval env state = statePullOfView v := by
    rw [eval_varFromOffset_valueFromOffset] at orig
    exact orig
  have clock := congrArg (fun s : Channels.StateMsg SP1Field => (s.clk_high,s.clk_low)) authenticClock
  change (env old.mult,eval env (pack state old.msg new.msg)) = _
  rw [gate,pack_eval,oldEq,newEq]
  exact congrArg (fun t : SP1Field × SP1Field => ((v.is_real,⟨t.1,t.2,r.address[0],r.address[1],r.address[2],r.priorValue,r.newValue⟩) : SP1Field × HostRamAccessChip.Message SP1Field)) clock

private theorem register_cost {m : Channels.MemoryMsg SP1Field} {r : SP1Field}
    (a : m.addr0 = r) (b : m.addr1 = 0) (c : m.addr2 = 0) (small : r.val < 32) : recordCost m = 0 := by
  have key : MemoryMsg.locOf m = .reg (BitVec.ofNat 5 r.val) := by simp [MemoryMsg.locOf,a,b,c,small]
  simp only [recordCost,key,payloadCost,Nat.cast_zero]

private theorem register_delta (id : InstructionChipId) (v : Trace.RowView SP1Field) (a : v.adapter.op_a.val < 32)
    (b : v.adapter.imm_b = 0 → v.adapter.op_b[0].val < 32)
    (c : v.adapter.imm_c = 0 → v.adapter.op_c[0].val < 32) :
    ((registerPosts id v).map recordCost).sum = 0 ∧ ((registerPriors v).map recordCost).sum = 0 := by
  have prior (r : SP1Field) (access : Circuits.Types.RegisterAccessCols SP1Field) (bound : r.val < 32) :
      recordCost (rtypePriorMessage v r access) = 0 := register_cost rfl rfl rfl bound
  have post (r : SP1Field) (access : Circuits.Types.RegisterAccessCols SP1Field) (offset : SP1Field) (bound : r.val < 32) :
      recordCost (rtypeReadBackMessage v r access offset) = 0 := register_cost rfl rfl rfl bound
  have write : recordCost (rtypeWriteMessage v) = 0 := register_cost rfl rfl rfl a
  by_cases hb : v.adapter.imm_b = 0 <;> by_cases hc : v.adapter.imm_c = 0 <;> cases ha : readsA id <;>
    simp [registerPosts,registerPriors,ha,hb,hc,prior _ _ a,post _ _ _ a,write,prior,post,b,c]

/-- The original pulled/pushed multisets have only one possible RAM contribution.
All register operand and destination records have zero RAM cost under their ROM-certified indices. -/
theorem ordinary_ram_row (id : InstructionChipId) (row : DecodedInstructionRow SP1Prime) (data : ProverData SP1Field)
    (registered : row.chip = supportedChipFor id)
    (checked : row.chip.table.operations.ConstraintsHold (row.environment data))
    (active : (row.toChipRow data).is_real = 1) {program : Semantics.GuestProgram}
    (decode : Semantics.decodedInROM program (programAccess (row.toChipRow data).view).toRow) (cut : ℕ) :
    let chip := row.toChipRow data
    let cost (r : Trace.RamAccessView SP1Field) := recordCost (ramPushMessage chip.view r) - recordCost (ramPriorMessage r)
    rowRamBefore cut (row.ordinaryRowFacts data) =
      if StateMsg.timeNat (statePullMessage chip) < cut then (chip.ramAccess.map cost).getD 0 else 0 := by
  intro chip cost
  have authentic := TraceGen.OrdinaryMemory.active id row data registered checked active decode.immediate_flags_binary.2
  have regs := register_delta id chip.view decode.register_bounds.1 decode.register_bounds.2.1 decode.register_bounds.2.2
  unfold rowRamBefore
  simp only [DecodedInstructionRow.ordinaryRowFacts_statePull,DecodedInstructionRow.ordinaryRowFacts_memPulls,
    DecodedInstructionRow.ordinaryRowFacts_memPushes, List.map_map, Function.comp_def,authentic.1,authentic.2]
  unfold opened posted
  change (if _ then ((chip.ramAccess.toList.map (ramPushMessage chip.view) ++ registerPosts id chip.view).map recordCost).sum -
    ((chip.ramAccess.toList.map ramPriorMessage ++ registerPriors chip.view).map recordCost).sum else 0) = _
  simp only [List.map_append,List.sum_append,regs.1,regs.2,add_zero]
  cases chip.ramAccess <;> simp [cost,chip]

end SP1Clean.Export.NativeShard.SpatialReads.Payload
