module

public import SP1Clean.FormalModel.Contracts.InitialMemory
public import SP1Clean.Native.Operations.WordRangeCheck
public import SP1Clean.Native.Operations.InitialMemoryLookup.Witness
public import ToClean.Air.StaticProvider
import ToClean.Circuit.SubcircuitProjection

/-! # Address-based initial-memory byte reads

The circuit accepts one address word and returns its authenticated byte. Clean's typed witness
IR selects the fixed interval and constructs both comparison rows internally. Completeness needs
only the semantic address bound; callers supply no interval or comparison columns.
-/

public section

open Clean

namespace SP1Clean.InitialMemoryLookup

open Circuit SP1Clean.Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The semantic domain of a byte read. -/
@[expose] def ProverAssumptions (limit : ℕ) (address : Word (ZMod p)) : Prop :=
  Word.isU64 address ∧ Word.toNat address < limit

/-- Source and target intervals use separate fixed-column membership channels. -/
@[expose] def membership (memory : ByteMemory) (limit : ℕ) (name : String) :
    StaticTable (ZMod p) MemoryIntervalRow :=
  { memory.fixedTable limit with name := name }

omit [Fact (2 ^ 17 < p)] in
/-- The complete 48-bit memory inventory, including padding, fits Clean's physical row index. -/
theorem membership_height_lt_uint64 (memory : ByteMemory) (name : String) :
    (membership (p := p) memory (2 ^ 48) name).height < UInt64.size := by
  have length := memory.fixedTable_length_le (p := p) (2 ^ 48)
  have padded := (membership (p := p) memory (2 ^ 48) name).height_lt_double
  change (memory.fixedTable (p := p) (2 ^ 48)).height < UInt64.size
  change (memory.fixedTable (p := p) (2 ^ 48)).height <
    2 * max (memory.fixedTable (p := p) (2 ^ 48)).length 1 at padded
  norm_num [UInt64.size] at *
  omega

/-- Select and authenticate a fixed interval, then return its byte. -/
@[expose] def main (memory : ByteMemory) (limit : ℕ) (address : Var Word (ZMod p))
    (tableName : String := "sp1.native.initial_memory") : Circuit (ZMod p) (Expression (ZMod p)) := do
  let interval ← witnessIR MemoryIntervalRow (intervalIR memory limit address)
  (membership memory limit tableName).channel.pull ⟨interval, 1⟩
  assertion WordRangeCheck.circuit address
  let lower ← LtOperationUnsigned.compareCircuit (address, interval.lower)
  assertZero lower
  let upper ← LtOperationUnsigned.compareCircuit (address, interval.upper)
  assertZero (upper - 1)
  return interval.value

@[local circuit_norm] private theorem range_guarantees :
    (WordRangeCheck.circuit (p := p)).channelsWithGuarantees = [] := rfl

@[local circuit_norm] private theorem range_requirements :
    (WordRangeCheck.circuit (p := p)).channelsWithRequirements = [] := rfl

instance elaborated (memory : ByteMemory) (limit : ℕ) (tableName : String) :
    ElaboratedCircuit (ZMod p) Word field (main memory limit (tableName := tableName)) where
  localLength _ := 89
  output _ offset := (varFromOffset MemoryIntervalRow offset : Var MemoryIntervalRow (ZMod p)).value
  channelsWithGuarantees :=
    [(membership memory limit tableName).channel.toRaw, SP1Clean.Channels.byteChannel.toRaw]

/-- Sound and complete byte read with an explicit fixed-table identity. -/
@[expose] def circuitNamed (memory : ByteMemory) (limit : ℕ) (limitBound : limit < 2 ^ 64)
    (tableName : String) : GeneralFormalCircuit (ZMod p) Word field where
  main := main memory limit (tableName := tableName)
  elaborated := elaborated memory limit tableName
  channelsWithRequirements := []
  Spec input output _ := Spec memory limit input output
  ProverAssumptions input _ _ := ProverAssumptions limit input
  soundness := by
    circuit_proof_start [WordRangeCheck.circuit, WordRangeCheck.Assumptions, WordRangeCheck.Spec,
      membership, StaticTable.channel]
    obtain ⟨member, addressBound, lowerSpec, lowerZero, upperSpec, upperOne⟩ := h_holds
    have ranges := memory.fixedTable_sound limit limitBound _ member
    have lower := lowerSpec ⟨addressBound,ranges.1⟩
    have upper := upperSpec ⟨addressBound,ranges.2.1⟩
    change _ = (if Word.toNat input < _ then (1 : ZMod p) else 0) at lower upper
    rw [lowerZero] at lower
    rw [sub_eq_zero.mp upperOne] at upper
    have insideLower := (show ¬ Word.toNat input < _ from by
      intro below
      exact zero_ne_one (lower.trans (ite_eq_left below)))
    have insideUpper := (show Word.toNat input < _ from by
      by_contra outside
      exact one_ne_zero (upper.trans (ite_eq_right outside)))
    exact ⟨addressBound, memory.fixedTable_read limit limitBound _ member _ ⟨Nat.le_of_not_gt insideLower,insideUpper⟩⟩
  completeness := by
    circuit_proof_start [WordRangeCheck.circuit, WordRangeCheck.Assumptions, WordRangeCheck.Spec,
      ProverAssumptions, membership, StaticTable.channel]
    have inputEval (i : ℕ) (hi : i < 4) :
        (input_var.map Clean.FExpr.expr)[i].eval { env := env } = input[i] := by
      simpa only [Vector.getElem_map, Witgen.FExprOver.eval, ProvableType.Clean.getElem_eval_fields,
        circuit_norm] using
        congrArg (fun word : Word (ZMod p) => word[i]) h_input
    obtain ⟨interval, found⟩ := Option.isSome_iff_exists.mp
      ((memory.intervalAt?_isSome_iff limit (Word.toNat input)).mpr h_assumptions.2)
    have selection := memory.intervalAt?_sound limit (Word.toNat input) interval found
    have generated := intervalIR_eval env memory limit limitBound input_var input
      (by intro i hi; simpa only [Vector.getElem_map, Witgen.FExprOver.eval, ProvableType.Clean.getElem_eval_fields,
        circuit_norm] using inputEval i hi)
      h_assumptions.1 interval found
    have cells : (Vector.mapRange 9 fun i => env.get (i₀ + i)) =
        toElements (interval.encode (p := p)) := by
      ext i hi
      simpa only [Vector.getElem_mapRange] using
        (h_env.1 ⟨i, hi⟩).trans (congrArg (fun cells => cells[i]) generated)
    have decoded := congrArg (fromElements (M := MemoryIntervalRow)) cells
    simp only [ProvableType.fromElements_toElements] at decoded
    have selected := (ProvableType.Clean.eval_varFromOffset (α := MemoryIntervalRow)
      env.toEnvironment i₀).trans decoded
    simp only [circuit_norm] at selected
    have lowerEq := congrArg MemoryIntervalRow.lower selected
    have upperEq := congrArg MemoryIntervalRow.upper selected
    dsimp only at lowerEq upperEq
    have member := (memory.fixedTable_spec limit (interval.encode (p := p))).mpr
      ⟨interval, selection.1, rfl⟩
    have ranges := memory.fixedTable_sound limit limitBound _ member
    have endpoints := memory.intervals_bounds limit interval selection.1
    have encoding := interval.encode_endpoints (p := p) (by omega) (by omega)
    have lowerLe : Word.toNat (interval.encode (p := p)).lower ≤ Word.toNat input := by
      rw [encoding.1]
      exact selection.2.1.1
    have upperLt : Word.toNat input < Word.toNat (interval.encode (p := p)).upper := by
      rw [encoding.2]
      exact selection.2.1.2
    rw [lowerEq] at h_env
    rw [upperEq] at h_env
    have lower := h_env.2.1 ⟨h_assumptions.1,ranges.1⟩
    have upper := h_env.2.2 ⟨h_assumptions.1,ranges.2.1⟩
    change _ = (if Word.toNat input < _ then (1 : ZMod p) else 0) at lower upper
    rw [selected,lowerEq,upperEq]
    refine ⟨member,h_assumptions.1,⟨h_assumptions.1,ranges.1⟩,?_,⟨h_assumptions.1,ranges.2.1⟩,?_⟩
    · simpa only [ite_eq_right (Nat.not_lt.mpr lowerLe)] using lower
    · rw [upper,ite_eq_left upperLt,sub_self]

@[circuit_norm ↓, explicit_circuit_norm] theorem circuitNamed_elaborated (memory : ByteMemory)
    (limit : ℕ) (limitBound : limit < 2 ^ 64) (tableName : String) :
    (circuitNamed (p := p) memory limit limitBound tableName).elaborated =
      elaborated memory limit tableName := rfl

@[circuit_norm, explicit_circuit_norm] theorem circuit_localLength (memory : ByteMemory) (limit : ℕ)
    (bound : limit < 2 ^ 64) (input : Var Word (ZMod p))
    (tableName : String := "sp1.native.initial_memory") :
    (circuitNamed memory limit bound tableName).localLength input = 89 := rfl

@[circuit_norm, explicit_circuit_norm] theorem circuit_guarantees (memory : ByteMemory) (limit : ℕ)
    (bound : limit < 2 ^ 64) (tableName : String := "sp1.native.initial_memory") :
    (circuitNamed (p := p) memory limit bound tableName).channelsWithGuarantees =
      [(membership memory limit tableName).channel.toRaw, SP1Clean.Channels.byteChannel.toRaw] := rfl

@[circuit_norm, explicit_circuit_norm] theorem circuit_requirements (memory : ByteMemory) (limit : ℕ)
    (bound : limit < 2 ^ 64) (tableName : String := "sp1.native.initial_memory") :
    (circuitNamed (p := p) memory limit bound tableName).channelsWithRequirements = [] := rfl

/-- Source-memory specialization of the named byte read. -/
abbrev circuit (memory : ByteMemory) (limit : ℕ) (limitBound : limit < 2 ^ 64) :=
  circuitNamed (p := p) memory limit limitBound "sp1.native.initial_memory"

/-- Interval authentication is supplied by the fixed-column membership channel. -/
theorem main_lookups (memory : ByteMemory) (limit : ℕ)
    (input : Var Word (ZMod p)) (name : String) (offset : ℕ) :
    ((main memory limit input name).operations offset).lookups = [] := by
  simp [main, WordRangeCheck.circuit, LtOperationUnsigned.compareCircuit, LtOperationUnsigned.compareMain, LtOperationUnsigned.circuit,
    LtOperationUnsigned.main, U16CompareOperation.circuit, U16CompareOperation.main,
    Gadgets.Equality.main, circuit_norm]

/-- Byte reads have no legacy lookups. -/
@[circuit_norm] theorem main_lookupNames (memory : ByteMemory) (limit : ℕ)
    (input : Var Word (ZMod p)) (name : String) (offset : ℕ) :
    ((main memory limit input name).operations offset).lookups.map (·.table.name) = [] := by
  rw [main_lookups]
  rfl

end SP1Clean.InitialMemoryLookup
