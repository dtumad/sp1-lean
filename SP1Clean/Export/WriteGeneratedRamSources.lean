module

import SP1Clean.Proofs.Completeness.OrdinaryMemoryMessageShape
public import SP1Clean.Export.WriteGeneratedRegisterSources
import Mathlib.Tactic.IntervalCases

/-! # Original RAM receipts from generated loads and stores

The released Memory access reads its address from the witnessed AddressOperation output.
The bundled circuit specification identifies all three aligned limbs and the actual input
row provides the full previous timestamp and displaced word.
-/

public section

open Clean

namespace SP1Clean.Export.WriteSourceRegistry

open Circuit Air.Flat Channels Soundness Machine Semantics TraceGen FormalModel.Shard
open WriteProbe WriteProbe.AccessInventory Semantics TraceGen.OrdinaryMemory

private theorem aligned_fields {input : AddressOperation.Inputs SP1Field} {cols : Circuits.Types.AddressOperation SP1Field}
    {addr : ℕ} (spec : AddressOperation.Spec input cols) (raw : (Word.toNat input.b + Word.toNat input.cc) % 2 ^ 48 = addr) :
    AddressOperation.alignedValue input cols = Address.ofNat (addr / 8 * 8) := by
  have hz := spec.1.trans raw
  obtain ⟨low, middle, high⟩ := AddressOperation.limbBounds_of_spec spec
  have offset := spec.2.2.2.2.2.2.1.trans (congrArg (· % 8) raw)
  have offsetCast := congrArg (Nat.cast (R := SP1Field)) offset
  push_cast at offsetCast
  simp only [ZMod.natCast_zmod_val] at offsetCast
  have rem : addr % 8 ≤ cols.addr_operation.value[0].val := by omega
  apply Vector.ext
  intro i hi
  interval_cases i
  · change cols.addr_operation.value[0] - 4 * input.offset_bit2 - 2 * input.offset_bit1 - input.offset_bit0 = (((addr / 8 * 8) % 2 ^ 16 : ℕ) : SP1Field)
    rw [show addr / 8 * 8 % 2 ^ 16 = cols.addr_operation.value[0].val - addr % 8 by omega, Nat.cast_sub rem, ZMod.natCast_zmod_val, ← offsetCast]
    ring
  · change cols.addr_operation.value[1] = (((addr / 8 * 8 / 2 ^ 16) % 2 ^ 16 : ℕ) : SP1Field)
    rw [show addr / 8 * 8 / 2 ^ 16 % 2 ^ 16 = cols.addr_operation.value[1].val by omega, ZMod.natCast_zmod_val]
  · change cols.addr_operation.value[2] = (((addr / 8 * 8 / 2 ^ 32) % 2 ^ 16 : ℕ) : SP1Field)
    rw [show addr / 8 * 8 / 2 ^ 32 % 2 ^ 16 = cols.addr_operation.value[2].val by omega, ZMod.natCast_zmod_val]

private theorem ramPrior_of_spec (e : MemoryEvent) (fits : e.addr < 2 ^ 48)
    (access : Trace.RamAccessView SP1Field) {input : AddressOperation.Inputs SP1Field} {cols : Circuits.Types.AddressOperation SP1Field}
    (spec : AddressOperation.Spec input cols) (aligned : access.address = AddressOperation.alignedValue input cols)
    (base : input.b = Word.ofNat e.b) (imm : input.cc = Word.ofNat e.imm)
    (high : access.prevHigh = ((e.prevTsMem >>> 24 : ℕ) : SP1Field))
    (low : access.prevLow = ((e.prevTsMem % 2 ^ 24 : ℕ) : SP1Field)) (word : access.priorValue = Word.ofNat e.prevMem) :
    ramPriorMessage access = (ramEntry e).toMemoryMsg := by
  have addr : (Word.toNat input.b + Word.toNat input.cc) % 2 ^ 48 = e.addr := by
    rw [base, imm, Word.toNat_ofNat, Word.toNat_ofNat]
    unfold MemoryEvent.addr at fits ⊢
    omega
  have exactAddress := aligned.trans (aligned_fields spec addr)
  simp only [ramPriorMessage, exactAddress, high, low, word, Nat.shiftRight_eq_div_pow, ramEntry, MemRecordEntry.toMemoryMsg]
  rfl

private theorem generated_ram_payload (id : InstructionChipId) (e : id.Event) {ram : MemoryEvent}
    (family : RoutedEvent.memoryEvent? ⟨id, e⟩ = some ram) (valid : id.Valid e) (cols : (supportedChipFor id).kind.Cols SP1Field)
    (data : ProverData SP1Field) (spec : (installedInstruction id).circuit.Spec (InstalledInstructionTables.activeInput id e) cols data)
    (active : ((supportedChipFor id).kind.view (InstalledInstructionTables.activeInput id e) cols).is_real = 1) :
    ramPriorMessage (((supportedChipFor id).kind.ramAccess (InstalledInstructionTables.activeInput id e) cols).getD zeroRamAccess) =
      (ramEntry ram).toMemoryMsg := by
  cases id <;> simp only [RoutedEvent.memoryEvent?, reduceCtorEq] at family
  all_goals
    have same : e = ram := Option.some.inj family
    subst ram
  case loadByte =>
    have original : LoadByteChip.Spec e.toLoadByteInputs cols data := spec
    exact ramPrior_of_spec e valid.1.addr_lt _ (original.1.2.2.2 active) rfl rfl rfl rfl rfl rfl
  case loadHalf =>
    have original : LoadHalfChip.Spec e.toLoadHalfInputs cols data := spec
    exact ramPrior_of_spec e valid.1.addr_lt _ (original.1.2.2.2 active) rfl rfl rfl rfl rfl rfl
  case loadWord =>
    have original : LoadWordChip.Spec e.toLoadWordInputs cols data := spec
    exact ramPrior_of_spec e valid.1.addr_lt _ (original.1.2.2.2 active) rfl rfl rfl rfl rfl rfl
  case loadDouble =>
    have original : LoadDoubleChip.Spec e.toLoadDoubleInputs cols data := spec
    exact ramPrior_of_spec e valid.1.addr_lt _ (original.1.2.2.2 active) rfl rfl rfl rfl rfl rfl
  case loadX0 =>
    have original : LoadX0Chip.Spec e.toLoadX0Inputs cols data := spec
    exact ramPrior_of_spec e valid.1.addr_lt _ (original.1.2.2.2 active) rfl rfl rfl rfl rfl rfl
  case storeByte =>
    have original : StoreByteChip.Spec e.toStoreByteInputs cols data := spec
    exact ramPrior_of_spec e valid.addr_lt _ (original.1.2.2.2 active) rfl rfl rfl rfl rfl rfl
  case storeHalf =>
    have original : StoreHalfChip.Spec e.toStoreHalfInputs cols data := spec
    exact ramPrior_of_spec e valid.1.addr_lt _ (original.1.2.2.2 active) rfl rfl rfl rfl rfl rfl
  case storeWord =>
    have original : StoreWordChip.Spec e.toStoreWordInputs cols data := spec
    exact ramPrior_of_spec e valid.1.addr_lt _ (original.1.2.2.2 active) rfl rfl rfl rfl rfl rfl
  case storeDouble =>
    have original : StoreDoubleChip.Spec e.toStoreDoubleInputs cols data := spec
    exact ramPrior_of_spec e valid.1.addr_lt _ (original.1.2.2.2 active) rfl rfl rfl rfl rfl rfl

/-- The real RAM input of a generated load or store is the complete aligned word and prior
timestamp; instructions without the RAM port generate the empty list. -/
theorem generated_ram_priors (id : InstructionChipId) (e : id.Event) (valid : id.Valid e)
    (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let c := installedInstruction id
    let input := InstalledInstructionTables.activeInput id e
    let cells := c.buildRow input data hint
    let row : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
    (row.toChipRow evaluation).ramAccess.toList.map ramPriorMessage =
      (RoutedEvent.mk id e).memoryEvent?.toList.map (fun ram => (ramEntry ram).toMemoryMsg) := by
  intro c input cells row
  let env := Environment.fromArray cells evaluation
  let cols := (supportedChipFor id).table.rowOutput env
  have actual : c.rowInput env = input := c.rowInput_buildRow _ _ _ _
  have same : (row.toChipRow evaluation).ramAccess = (supportedChipFor id).kind.ramAccess input cols := by
    change (supportedChipFor id).kind.ramAccess (c.rowInput env) cols = _
    rw [actual]
  have port : ((supportedChipFor id).kind.ramAccess input cols).isSome =
      (RoutedEvent.mk id e).memoryEvent?.isSome := by cases id <;> rfl
  rw [same]
  cases h : (RoutedEvent.mk id e).memoryEvent? with
  | none =>
    cases access : (supportedChipFor id).kind.ramAccess input cols <;> simp_all
  | some ram =>
    have spec := InstalledInstructionTables.active_memory_spec id e valid h data evaluation hint
    have active := InstalledInstructionTables.active_is_real id e valid data evaluation hint
    change ((supportedChipFor id).kind.view (c.rowInput env) cols).is_real = 1 at active
    rw [actual] at active
    have payload := generated_ram_payload id e h valid cols data spec active
    change ramPriorMessage (((supportedChipFor id).kind.ramAccess input cols).getD zeroRamAccess) = _ at payload
    cases access : (supportedChipFor id).kind.ramAccess input cols with
    | none => simp [h, access] at port
    | some r => simpa only [access, Option.getD_some, Option.toList_some, List.map_cons, List.map_nil,
        List.cons.injEq, and_true] using payload

private theorem generated_ram_entry (id : InstructionChipId) (events : List id.Event) {e : id.Event}
    (used : e ∈ events) (valid : id.Valid e) {ram : MemoryEvent} (family : RoutedEvent.memoryEvent? ⟨id, e⟩ = some ram)
    (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    let base := (RoutedEvent.mk id e).clock
    ∃ cells ∈ (InstalledInstructionTables.table id events data hint fit).table,
      (1, AccessSupply.atClock (((base / 2 ^ 24 : ℕ) : SP1Field), ((base % 2 ^ 24 : ℕ) : SP1Field)) (ramEntry ram).toMemoryMsg) ∈
        rowRecords (.ordinary id) (Environment.fromArray cells evaluation) := by
  intro base
  let c := installedInstruction id
  let original := InstalledInstructionTables.table id events data hint fit
  let input := InstalledInstructionTables.activeInput id e
  let cells := c.buildRow input original.data hint
  let env := Environment.fromArray cells evaluation
  let row : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
  have actual : c.rowInput env = input := c.rowInput_buildRow _ _ _ _
  have present : cells ∈ original.table := by
    apply List.mem_map_of_mem (f := fun x => c.buildRow x original.data hint)
    exact List.mem_append_left _ (List.mem_map_of_mem used)
  obtain ⟨_, adapter⟩ := GeneratedInstructionView.of_cells id e evaluation cells actual
  have checked := active_constraints id e valid original.data evaluation hint
  have active := InstalledInstructionTables.active_is_real id e valid original.data evaluation hint
  have shape := (OrdinaryMemory.active id row evaluation rfl checked active (adapter ▸ event_imm id e valid)).1
  have ramRows := generated_ram_priors id e valid original.data evaluation hint
  rw [family] at ramRows
  have consumed : (ramEntry ram).toMemoryMsg ∈ row.consumedMemoryMessages evaluation := by
    rw [shape, opened]
    apply List.mem_append_left
    rw [show (row.toChipRow evaluation).ramAccess.toList.map ramPriorMessage = [(ramEntry ram).toMemoryMsg] from ramRows]
    exact List.mem_singleton_self _
  exact ⟨cells, present, ordinary_receipt_at_event id e evaluation cells actual consumed⟩

private theorem ram_origin (id : InstructionChipId) (e : id.Event) (valid : id.Valid e) {r : MemRecordEntry}
    (used : r ∈ (RoutedEvent.mk id e).predecessors) (large : 32 ≤ r.addr) :
    ∃ memory, RoutedEvent.memoryEvent? ⟨id, e⟩ = some memory ∧ r = ramEntry memory := by
  rw [split_predecessors] at used
  rcases List.mem_append.mp used with ram | reg
  · obtain ⟨memory, present, rfl⟩ := List.mem_map.mp ram
    exact ⟨memory, Option.mem_toList.mp present, rfl⟩
  · exact False.elim ((registerEntries_small id e valid r reg).not_ge large)

/-- Every physically valid operand on the canonical mixed Sail tape, including a witnessed
load or store address, supplies its full positive receipt from the selected original table. -/
theorem generated_ordinary {program : GuestProgram} {located : LocatedTransition} {view : SP1TransitionView}
    {frontier : AccessFrontier} {base : ℕ} {result : CompiledInstructionEvent}
    (projected : projectSP1Transition? program located = some view)
    (made : compileInstructionEvent? view frontier base = some result) (phase : activeClockPhase base)
    {touch : StampedTouch} (used : touch ∈ result.stamped) (legal : touch.touch.loc.CanonicalAddress)
    (events : List result.routed.id.Event) (bucket : result.routed.event ∈ events) (valid : result.routed.id.Valid result.routed.event)
    (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    ∃ cells ∈ (InstalledInstructionTables.table result.routed.id events data hint fit).table,
      (1, compiledReadback base (.ofStamped base touch)) ∈ rowRecords (.ordinary result.routed.id) (Environment.fromArray cells evaluation) := by
  cases loc : touch.touch.loc with
  | reg i => exact generated_ordinary_register projected made phase used loc events bucket valid data evaluation hint fit
  | ram cell =>
    have large : 32 ≤ (operandPredecessor touch).addr := by
      rw [loc] at legal
      change 32 ≤ touch.touch.loc.busAddress
      rw [loc]
      exact legal.1
    have entry : operandPredecessor touch ∈ result.routed.predecessors :=
      (compileInstructionEvent?_predecessors projected made) ▸ List.mem_map_of_mem used
    obtain ⟨ram, family, prior⟩ := ram_origin result.routed.id result.routed.event valid entry large
    have physical := generated_ram_entry result.routed.id events bucket valid family data evaluation hint fit
    have time := (compileInstructionEvent?_coordinates made).1
    rwa [show (RoutedEvent.mk _ _).clock = base from time, ← prior] at physical

end SP1Clean.Export.WriteSourceRegistry
