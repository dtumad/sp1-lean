module

public import SP1Clean.Export.BoundaryPayloadRamRecords
import SP1Clean.Export.BoundaryPayloadRamWindow
import SP1Clean.Alignment.Chips.LoadByteChip.Grounding
import SP1Clean.Alignment.Chips.LoadDoubleChip.Grounding
import SP1Clean.Alignment.Chips.LoadHalfChip.Grounding
import SP1Clean.Alignment.Chips.LoadWordChip.Grounding
import SP1Clean.Alignment.Chips.LoadX0Chip.Grounding
import SP1Clean.Alignment.Chips.StoreByteChip.Grounding
import SP1Clean.Alignment.Chips.StoreDoubleChip.Grounding
import SP1Clean.Alignment.Chips.StoreHalfChip.Grounding
import SP1Clean.Alignment.Chips.StoreWordChip.Grounding
import SP1Clean.Proofs.Completeness.OrdinaryMemoryMessageShape
import SP1Clean.Soundness.FetchDiscriminant

/-! # The signed contribution of each original CPU event to the RAM byte count -/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Channels Semantics Soundness NativeCore TimedGrounding HostHintReadCPU WriteObservationAssembly
open TraceGen.MemoryHistoryAccess
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}

private theorem authentic_ram (id : InstructionChipId) (row : DecodedInstructionRow SP1Prime) (data : ProverData SP1Field)
    (registered : row.chip = supportedChipFor id) (checked : row.chip.table.operations.ConstraintsHold (row.environment data))
    (real : (row.toChipRow data).is_real = 1) {access : Trace.RamAccessView SP1Field}
    (present : (row.toChipRow data).ramAccess = some access) : RamAccessIsRam access := by
  have eqn : decodedRamAccess row data = access := by simp [decodedRamAccess,present]
  rw [← eqn]
  cases id with
  | loadByte => exact loadByteChip_isRam row data registered checked real
  | loadHalf => exact loadHalfChip_isRam row data registered checked real
  | loadWord => exact loadWordChip_isRam row data registered checked real
  | loadDouble => exact loadDoubleChip_isRam row data registered checked real
  | loadX0 => exact loadX0Chip_isRam row data registered checked real
  | storeByte => exact storeByteChip_isRam row data registered checked real
  | storeHalf => exact storeHalfChip_isRam row data registered checked real
  | storeWord => exact storeWordChip_isRam row data registered checked real
  | storeDouble => exact storeDoubleChip_isRam row data registered checked real
  | _ => obtain ⟨chip,cells⟩ := row; dsimp only at registered; subst chip; cases present

private theorem ram_cost {m : MemoryMsg SP1Field} {cell : RamCell} (key : MemoryMsg.locOf m = .ram cell)
    (bound : cell.toNat < 2^45) : recordCost m = (liveOctets m.value.toBitVec64 : ℤ) := by
  unfold recordCost
  rw [key]
  change ((if cell.toNat < 2^45 then liveOctets m.value.toBitVec64 else 0 : ℕ) : ℤ) = _
  rw [ite_eq_left bound]

private theorem measure_access (v : Trace.RowView SP1Field) (r : Trace.RamAccessView SP1Field) (ram : RamAccessIsRam r)
    (bounded : (ramCellOfAccess r).toNat < 2^45) (cut : ℕ) :
    (if StateMsg.timeNat (statePullOfView v) < cut then recordCost (ramPushMessage v r) - recordCost (ramPriorMessage r) else 0) =
      ramBefore cut (ordinaryMessage v r) := by
  rw [ram_cost (locOf_ramPushMessage v r ram) bounded,ram_cost (locOf_ramPriorMessage r ram) bounded]
  rfl

private theorem partial_measure {A B : Type*} (value : Option A) (f : A → ℤ) (g : A → B) (k : B → ℤ) (time cut : ℕ)
    (correct : ∀ x, value = some x → (if time < cut then f x else 0) = k (g x)) :
    (if time < cut then (value.map f).getD 0 else 0) = ((value.map g).map k).getD 0 := by
  cases value with
  | none => simp
  | some a => exact correct a rfl

private theorem measured (id : InstructionChipId) (row : DecodedInstructionRow SP1Prime) (data : ProverData SP1Field)
    (registered : row.chip = supportedChipFor id) (checked : row.chip.table.operations.ConstraintsHold (row.environment data))
    (real : (row.toChipRow data).is_real = 1) {program : Semantics.GuestProgram}
    (decode : Semantics.decodedInROM program (programAccess (row.toChipRow data).view).toRow)
    (window : ∀ access, (row.toChipRow data).ramAccess = some access → (ramCellOfAccess access).toNat < 2^45)
    (cut : ℕ) : rowRamBefore cut (row.ordinaryRowFacts data) =
      ((decodedRam data row).map (ramBefore cut)).getD 0 := by
  let chip := row.toChipRow data
  rw [ordinary_ram_row id row data registered checked real decode cut]
  apply partial_measure chip.ramAccess (fun r => recordCost (ramPushMessage chip.view r) - recordCost (ramPriorMessage r))
    (ordinaryMessage chip.view) (ramBefore cut) (StateMsg.timeNat (statePullMessage chip)) cut
  intro access present
  exact measure_access chip.view access (authentic_ram id row data registered checked real present) (window access present) cut

private theorem ordinary_cost (h : ReplayInputs w) {paths : MemoryPaths} (replay : RealizedMemoryReplay w paths)
    (cut : ℕ) {row : DecodedInstructionRow SP1Prime} (inActive : row ∈ LocalCore.activeInstructionRows (cpuCore w)) :
    rowRamBefore cut ((ExecutionRow.instruction row).facts (cpuBoundary w).data) =
      ((decodedRam (cpuCore w).data row).map (ramBefore cut)).getD 0 := by
  let core := cpuCore w
  let chip := row.toChipRow core.data
  obtain ⟨member,b⟩ := List.mem_filter.mp inActive
  have real := of_decide_eq_true b
  have valid : image.Valid := (LocalCore.public_contract_of_byte core h.cpu.sourceChecks h.cpu.verifierByte).2.1.1.1
  have fetch : core.BalancedChannel programChannel.toRaw :=
    Eq.mpr (congrArg BalancedInteractions (WriteSourceRegistry.core_program_ledger (supervisor (observed w)))) h.program
  have checked := LocalCore.instructionRows_constraints core h.coreChecked row member
  have byte := channelGuarantees_of_mem_decodeInstructionTables core.data byteChannel.toRaw (LocalCore.instructionTables_aligned core)
    (fun t m => core.same_data t (LocalCore.instructionTables_mem core m)) (fun t m => h.cpu.byte t (LocalCore.instructionTables_mem core m)) row member
  have committed := LocalCore.instructionRows_program_committed_of_balance valid core h.coreChecked fetch member real
  have decode := committed.decoded_of_opcode_ne
    (supportedChip_fetchDiscriminantShape row.chip (mem_chip_of_mem_decodeInstructionTables member) core.data row.physical checked byte real)
  obtain ⟨id,chipId,_⟩ := WriteSourceRegistry.ordinary_origin (supervisor (observed w)) member
  rw [(ExecutionRow.instruction row).facts_setData (cpuBoundary w).data core.data]
  apply measured id row core.data chipId checked real decode
  intro access present
  have loc := authentic_ram id row core.data chipId checked real present
  have key := locOf_ramPushMessage chip.view access loc
  have posted : ramPushMessage chip.view access ∈ (row.ordinaryRowFacts core.data).memPushes := by
    rw [DecodedInstructionRow.ordinaryRowFacts_memPushes,
      (TraceGen.OrdinaryMemory.active id row core.data chipId checked real decode.immediate_flags_binary.2).2]
    unfold TraceGen.OrdinaryMemory.posted
    change _ ∈ chip.ramAccess.toList.map (ramPushMessage chip.view) ++ _
    exact List.mem_append_left _ (List.mem_map_of_mem (Option.mem_toList.mpr present))
  let event := ExecutionRow.instruction row
  have memberEvent : event ∈ LocalCore.executionRows core := by
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem inActive))
  have included : ramPushMessage chip.view access ∈ (eventFacts (cpuBoundary w).data (cpuWords w) event).memPushes := by
    apply List.mem_append_left
    rw [event.facts_setData (cpuBoundary w).data core.data]
    exact posted
  exact replay.post_in_window memberEvent included key

private theorem reg_zero (m : MemoryMsg SP1Field) {r : SP1Field} (a : m.addr0 = r) (b : m.addr1 = 0) (c : m.addr2 = 0)
    (small : r.val < 32) : recordCost m = 0 := by
  have key : MemoryMsg.locOf m = .reg (BitVec.ofNat 5 r.val) := by simp [MemoryMsg.locOf,a,b,c,small]
  simp only [recordCost,key,payloadCost,Nat.cast_zero]

private theorem halt_cost (cut : ℕ) (r : HaltChip.Inputs SP1Field) : rowRamBefore cut (haltRowFacts r) = 0 := by
  unfold rowRamBefore haltRowFacts
  simp only [HaltChip.memoryPairs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have same (a : SP1Field) (access : Circuits.Types.RegisterAccessCols SP1Field) (off : SP1Field) :
      recordCost (HaltChip.memPushedMessage r access a off) = recordCost (HaltChip.memPulledMessage r access a) := rfl
  simp only [same,sub_self,ite_self]

private theorem syscall_cost (h : ReplayInputs w) (cut : ℕ) (r : SyscallInstrsChip.Inputs SP1Field)
    (active : ExecutionRow.syscall r ∈ LocalCore.executionRows (cpuCore w)) : rowRamBefore cut (syscallRowFacts r) = 0 := by
  have v : image.Valid := (LocalCore.public_contract_of_byte (cpuCore w) h.cpu.sourceChecks h.cpu.verifierByte).2.1.1.1
  obtain ⟨a,b,c⟩ := syscall_operands_of_committed r _ (h.syscall_program v r active)
  have prior (f : SP1Field) (access : Circuits.Types.RegisterAccessCols SP1Field) (small : f.val < 32) :
      recordCost (SyscallInstrsChip.memPulledMessage r access f) = 0 := reg_zero _ rfl rfl rfl small
  have post (f off : SP1Field) (val : Word SP1Field) (small : f.val < 32) :
      recordCost (SyscallInstrsChip.memPushedMessage r f off val) = 0 := reg_zero _ rfl rfl rfl small
  have x5 : (5 : SP1Field).val < 32 := by decide
  have x10 : (10 : SP1Field).val < 32 := by decide
  have x11 : (11 : SP1Field).val < 32 := by decide
  simp only [rowRamBefore, syscallRowFacts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    a,b,c,prior _ _ x5,prior _ _ x10,prior _ _ x11,post _ _ _ x5,post _ _ _ x10,post _ _ _ x11,add_zero,sub_self,ite_self]

private theorem option_sum {A : Type*} {B : Type*} (xs : List A) (pick : A → Option B) (f : B → ℤ) :
    ((xs.filterMap pick).map f).sum = (xs.map (fun x => ((pick x).map f).getD 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases eqn : pick x <;> simp [eqn,ih]

private theorem sum_zero {A : Type*} (rows : List A) (f : A → ℤ) (z : ∀ a ∈ rows, f a = 0) :
    (rows.map f).sum = 0 := by
  apply List.sum_eq_zero
  intro k m
  obtain ⟨a,member,rfl⟩ := List.mem_map.mp m
  exact z a member

/-- All ordinary and system CPU Memory messages contribute exactly the decodable RAM ports
on the same physical witness. HALT and the CPU part of ECALL retire only register accesses. -/
theorem cpu_ram_cost (h : ReplayInputs w) {paths : MemoryPaths} (replay : RealizedMemoryReplay w paths) (cut : ℕ) :
    ((LocalCore.executionRows (cpuCore w)).map (fun e => rowRamBefore cut (e.facts (cpuBoundary w).data))).sum =
      (((LocalCore.activeInstructionRows (cpuCore w)).filterMap (decodedRam (cpuCore w).data)).map (ramBefore cut)).sum := by
  rw [option_sum]
  simp only [LocalCore.executionRows,List.map_append,List.sum_append,List.map_map,Function.comp_def]
  let core := cpuCore w
  let data := (cpuBoundary w).data
  have sys := sum_zero (activeSystemRows (LocalCore.systemTable core 3) (syscallInstrsRow core.data) (·.is_real))
    (fun r => rowRamBefore cut ((ExecutionRow.syscall r).facts data))
    (fun r m => syscall_cost h cut r (List.mem_append_right _ (List.mem_map_of_mem m)))
  have halt := sum_zero (activeSystemRows (LocalCore.systemTable core 2) (haltRow core.data) (·.is_real))
    (fun r => rowRamBefore cut ((ExecutionRow.halt r).facts data)) (fun r _ => halt_cost cut r)
  rw [sys,halt,add_zero,add_zero]
  apply congrArg List.sum
  apply List.map_congr_left
  intro row m
  exact ordinary_cost h replay cut m

end SP1Clean.Export.NativeShard.SpatialReads.Payload
