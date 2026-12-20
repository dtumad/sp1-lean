module

public import SP1Clean.Proofs.Completeness.GeneratedInstructionView
public import SP1Clean.Proofs.Completeness.InstructionPredecessors
public import SP1Clean.Soundness.WriteRegisterPredecessors
public import SP1Clean.Proofs.Completeness.Providers
public import SP1Clean.Semantics.Execution.ExecutionEncoding
public import SP1Clean.Proofs.Completeness.MemoryInstructionRows

/-! # Exact register inputs of the compiled ordinary Memory ledger

The chronological event records use C/B/A order. The physical adapters open them in
A/B/C order and compress the previous timestamp into the active register window.
-/

public section

open Clean

namespace SP1Clean.TraceGen.OrdinaryMemory

open Circuit Air.Flat Channels Semantics Soundness FormalModel.Shard
open WriteProbe.OrdinarySources

/-- The physical representation of a previous register at its CPU-relative offset. -/
@[expose] def packedRegister (base offset : ℕ) (r : MemRecordEntry) : MemoryMsg SP1Field :=
  ⟨((base / 2 ^ 24 : ℕ) : SP1Field), (prevLowOf r.clk (base + offset) : SP1Field), (r.addr : SP1Field), 0, 0, Word.ofNat r.value⟩

/-- A scheduled register's compressed previous clock encodes its exact complete record. -/
theorem packedRegister_canonical {base offset : ℕ} (r : MemRecordEntry)
    (small : r.addr < 32) (window : r.clk / 2 ^ 24 = base / 2 ^ 24) (phase : activeClockPhase base) (delta : offset ≤ 4) :
    packedRegister base offset r = r.toMemoryMsg := by
  have inside := phase.window
  change base % 2 ^ 24 + 4 < 2 ^ 24 at inside
  have later : (base + offset) / 2 ^ 24 = base / 2 ^ 24 := by omega
  simp only [packedRegister, MemRecordEntry.toMemoryMsg, prevLowOf, Nat.shiftRight_eq_div_pow, window, later, ↓reduceIte,
    Nat.mod_eq_of_lt (show r.addr < 2 ^ 16 by omega), Nat.div_eq_of_lt (show r.addr < 2 ^ 16 by omega),
    Nat.div_eq_of_lt (show r.addr < 2 ^ 32 by omega), Nat.zero_mod, Nat.cast_zero]

/-- The immediate selector of a generated real event is binary. -/
theorem event_imm (id : InstructionChipId) (e : id.Event) (valid : id.Valid e) :
    (GeneratedInstructionView.eventAdapter id e).imm_c = 0 ∨ (GeneratedInstructionView.eventAdapter id e).imm_c = 1 := by
  cases id <;> try first | exact Or.inl rfl | exact Or.inr rfl
  all_goals
    change (e.immC : SP1Field) = 0 ∨ (e.immC : SP1Field) = 1
    have bit : e.immC = 0 ∨ e.immC = 1 := by first | exact valid.immC_bool | exact valid.1.immC_bool
    rcases bit with h | h <;> simp [h]

/-- The installed wrapper builds cells satisfying every original chip constraint
when evaluated at arbitrary physical prover data. -/
theorem active_constraints (id : InstructionChipId) (e : id.Event) (valid : id.Valid e)
    (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let c := ProtectedOrdinaryReceipt.component (p := SP1Prime) id
    let input := InstalledInstructionTables.activeInput id e
    let cells := c.buildRow input data hint
    (supportedChipFor id).table.operations.ConstraintsHold (Environment.fromArray cells evaluation) := by
  intro c input cells
  have old := (c.buildRow_constraintsHold input data hint ((InstalledInstructionTables.compiler id).active_valid e valid _ _)).1
  have atData : c.operations.ConstraintsHold (Environment.fromArray cells evaluation) :=
    c.constraintsHold_setData (by rw [ProtectedOrdinaryReceipt.lookups, ProtectedOrdinaryReceipt.provider_lookups, supportedChipFor_lookups_empty]) old
  simpa only [c, Operations.ConstraintsHold, ProtectedOrdinaryReceipt.constraints, ProtectedOrdinaryReceipt.provider_constraints,
    ProtectedOrdinaryReceipt.lookups, ProtectedOrdinaryReceipt.provider_lookups] using atData

private def packedPriors (base : ℕ) (chronological : List MemRecordEntry) : List (MemoryMsg SP1Field) :=
  chronological.reverse.zipIdx.map fun (r, index) => packedRegister base (4 - index) r

private theorem canonical_packedPriors (base : ℕ) (records : List MemRecordEntry) (phase : activeClockPhase base)
    (limits : ∀ r ∈ records, r.addr < 32 ∧ r.clk / 2 ^ 24 = base / 2 ^ 24) :
    packedPriors base records = records.reverse.map MemRecordEntry.toMemoryMsg := by
  unfold packedPriors
  calc
    _ = records.reverse.zipIdx.map (fun p => p.1.toMemoryMsg) := by
      apply List.map_congr_left
      intro p mem
      obtain ⟨small, window⟩ := limits _ (List.mem_reverse.mp (List.fst_mem_of_mem_zipIdx mem))
      exact packedRegister_canonical _ small window phase (Nat.sub_le ..)
    _ = (records.reverse.zipIdx.map Prod.fst).map MemRecordEntry.toMemoryMsg := by rw [List.map_map]; rfl
    _ = _ := by rw [List.zipIdx_map_fst]

private theorem rType_packed (e : RTypeEvent) (v : Trace.RowView SP1Field)
    (state : v.state = cpuStateCols e.clk e.pc) (adapter : v.adapter = (rTypeReaderCols e).toAdapterView) :
    registerPriors v = packedPriors e.clk e.predecessors := by
  simp only [registerPriors, rtypePriorMessage, adapter, state, cpuStateCols_clk_high, Nat.shiftRight_eq_div_pow]
  rfl

private theorem iType_packed (e : ITypeEvent) (v : Trace.RowView SP1Field)
    (state : v.state = cpuStateCols e.clk e.pc) (adapter : v.adapter = (iTypeReaderCols e).toAdapterView) :
    registerPriors v = packedPriors e.clk e.predecessors := by
  simp only [registerPriors, rtypePriorMessage, adapter, state, cpuStateCols_clk_high, Nat.shiftRight_eq_div_pow]
  rfl

private theorem jType_packed (e : JTypeEvent) (v : Trace.RowView SP1Field)
    (state : v.state = cpuStateCols e.clk e.pc) (adapter : v.adapter = (jTypeReaderCols e).toAdapterView) :
    registerPriors v = packedPriors e.clk e.predecessors := by
  simp only [registerPriors, rtypePriorMessage, adapter, state, cpuStateCols_clk_high, Nat.shiftRight_eq_div_pow]
  rfl

private theorem alu_packed (e : ALUTypeEvent) (v : Trace.RowView SP1Field) (bit : e.immC = 0 ∨ e.immC = 1)
    (small : e.immC = 0 → e.opC < 32)
    (state : v.state = cpuStateCols e.clk e.pc) (adapter : v.adapter = (aluTypeReaderCols e).toAdapterView) :
    registerPriors v = packedPriors e.clk e.predecessors := by
  rcases bit with reg | imm
  · have idx : (Word.ofNat (p := SP1Prime) e.opC)[0] = (e.opC : SP1Field) := by
      have bound := small reg
      change ((e.opC % 2 ^ 16 : ℕ) : SP1Field) = _
      rw [Nat.mod_eq_of_lt (by omega)]
    simp only [registerPriors, rtypePriorMessage, adapter, state, cpuStateCols_clk_high, Nat.shiftRight_eq_div_pow,
      Circuits.Types.ALUTypeReader.toAdapterView, aluTypeReaderCols_op_c, aluTypeReaderCols_op_c_memory,
      aluTypeOpCCols_of_reg reg, idx, ALUTypeEvent.predecessors, reg, ↓reduceIte]
    change _ ++ (if (e.immC : SP1Field) = 0 then _ else _) = _
    rw [reg, Nat.cast_zero]
    rfl
  · simp only [registerPriors, rtypePriorMessage, adapter, state, cpuStateCols_clk_high, Nat.shiftRight_eq_div_pow,
      Circuits.Types.ALUTypeReader.toAdapterView, ALUTypeEvent.predecessors, imm, Nat.one_ne_zero, ↓reduceIte]
    change _ ++ (if (e.immC : SP1Field) = 0 then _ else _) = _
    rw [imm, Nat.cast_one, ite_eq_right one_ne_zero]
    rfl

/-- The event's register predecessors in chronological order, excluding its independent RAM word. -/
@[expose] def registerEntries (r : RoutedEvent) : List MemRecordEntry :=
  if r.memoryEvent?.isSome then r.predecessors.tail else r.predecessors

/-- The original RAM input at the aligned word address. -/
@[expose] def ramEntry (e : MemoryEvent) : MemRecordEntry := ⟨e.addr / 8 * 8, e.prevMem, e.prevTsMem, true⟩

/-- Every predecessor belongs to the single optional RAM port or to the register adapter. -/
theorem split_predecessors (r : RoutedEvent) :
    r.predecessors = r.memoryEvent?.toList.map ramEntry ++ registerEntries r := by
  obtain ⟨id, e⟩ := r
  cases id <;> rfl

/-- Register records selected by the native event are a sublist of all its predecessors. -/
theorem registerEntries_subset (r : RoutedEvent) : registerEntries r ⊆ r.predecessors := by
  unfold registerEntries
  split
  · cases r.predecessors <;> simp
  · exact List.Subset.refl _

/-- Every register record uses its five-bit index, including optional register C. -/
theorem registerEntries_small (id : InstructionChipId) (e : id.Event) (valid : id.Valid e) :
    ∀ r ∈ registerEntries ⟨id, e⟩, r.addr < 32 := by
  have rType (e : RTypeEvent) (a : e.opA < 32) (b : e.opB < 32) (c : e.opC < 32) :
      ∀ r ∈ e.predecessors, r.addr < 32 := by simp [RTypeEvent.predecessors, a, b, c]
  have iType (e : ITypeEvent) (a : e.opA < 32) (b : e.opB < 32) :
      ∀ r ∈ e.predecessors, r.addr < 32 := by simp [ITypeEvent.predecessors, a, b]
  have alu (e : ALUTypeEvent) (a : e.opA < 32) (b : e.opB < 32) (c : e.immC = 0 → e.opC < 32) :
      ∀ r ∈ e.predecessors, r.addr < 32 := by
    by_cases reg : e.immC = 0 <;> simp [ALUTypeEvent.predecessors, reg, a, b, c]
  cases id with
  | add | sub | subw => exact rType _ valid.opA_lt valid.opB_lt valid.opC_lt
  | mul | divRem => exact rType _ valid.1.opA_lt valid.1.opB_lt valid.1.opC_lt
  | addi => exact iType _ valid.opA_lt valid.opB_lt
  | jalr | branch => exact iType _ valid.1.opA_lt valid.1.opB_lt
  | jal | uType =>
    intro r used
    obtain rfl := List.mem_singleton.mp used
    exact valid.1.opA_lt
  | addw => exact alu _ valid.opA_lt valid.opB_lt valid.opC_reg
  | bitwise | lt | shiftLeft | shiftRight => exact alu _ valid.1.opA_lt valid.1.opB_lt valid.1.opC_reg
  | aluX0 => exact alu _ (by rw [valid.opA_eq_zero]; decide) valid.opB_lt valid.opC_reg
  | loadByte | loadHalf | loadWord | loadDouble =>
    exact iType _ valid.1.toITypeWellFormed.opA_lt valid.1.toITypeWellFormed.opB_lt
  | loadX0 => exact iType _ (by rw [valid.1.opA_eq_zero]; decide) valid.1.opB_lt
  | storeByte => exact iType _ valid.opA_lt valid.opB_lt
  | storeHalf | storeWord | storeDouble => exact iType _ valid.1.opA_lt valid.1.opB_lt

private theorem registerPriors_packed (id : InstructionChipId) (e : id.Event) (valid : id.Valid e)
    (v : Trace.RowView SP1Field) (state : v.state = cpuStateCols (RoutedEvent.mk id e).clock (RoutedEvent.mk id e).pc)
    (adapter : v.adapter = GeneratedInstructionView.eventAdapter id e) :
    registerPriors v = packedPriors (RoutedEvent.mk id e).clock (registerEntries ⟨id, e⟩) := by
  cases id with
  | add | sub | subw | mul | divRem => exact rType_packed _ _ state adapter
  | addi | jalr | branch => exact iType_packed _ _ state adapter
  | jal | uType => exact jType_packed _ _ state adapter
  | loadByte | loadHalf | loadWord | loadDouble | loadX0 | storeByte | storeHalf | storeWord | storeDouble =>
    exact iType_packed _ _ state adapter
  | addw | aluX0 => exact alu_packed _ _ valid.immC_bool valid.opC_reg state adapter
  | bitwise | lt | shiftLeft | shiftRight => exact alu_packed _ _ valid.1.immC_bool valid.1.opC_reg state adapter

/-- Each register occurrence retains its own offset and compressed predecessor in the physical adapter. -/
theorem registerPriors_mem (id : InstructionChipId) (e : id.Event) (valid : id.Valid e)
    (v : Trace.RowView SP1Field) (state : v.state = cpuStateCols (RoutedEvent.mk id e).clock (RoutedEvent.mk id e).pc)
    (adapter : v.adapter = GeneratedInstructionView.eventAdapter id e)
    {r : MemRecordEntry} (used : r ∈ registerEntries ⟨id, e⟩) :
    ∃ offset ≤ 4, packedRegister (RoutedEvent.mk id e).clock offset r ∈ registerPriors v := by
  rw [registerPriors_packed id e valid v state adapter]
  have member : r ∈ (registerEntries ⟨id, e⟩).reverse := List.mem_reverse.mpr used
  rw [← List.zipIdx_map_fst 0 (registerEntries ⟨id, e⟩).reverse] at member
  obtain ⟨⟨_, index⟩, present, rfl⟩ := List.mem_map.mp member
  exact ⟨4 - index, Nat.sub_le .., List.mem_map_of_mem present⟩

/-- The physical register list equals the exact previous history records in A/B/C order. -/
theorem registerPriors_eq (id : InstructionChipId) (e : id.Event) (valid : id.Valid e)
    (v : Trace.RowView SP1Field) (state : v.state = cpuStateCols (RoutedEvent.mk id e).clock (RoutedEvent.mk id e).pc)
    (adapter : v.adapter = GeneratedInstructionView.eventAdapter id e)
    (phase : activeClockPhase (RoutedEvent.mk id e).clock)
    (limits : ∀ r ∈ registerEntries ⟨id, e⟩, r.addr < 32 ∧ r.clk / 2 ^ 24 = (RoutedEvent.mk id e).clock / 2 ^ 24) :
    registerPriors v = (registerEntries ⟨id, e⟩).reverse.map MemRecordEntry.toMemoryMsg := by
  rw [← canonical_packedPriors _ _ phase limits]
  exact registerPriors_packed id e valid v state adapter

end SP1Clean.TraceGen.OrdinaryMemory
