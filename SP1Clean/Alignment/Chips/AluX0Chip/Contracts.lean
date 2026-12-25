module

public import SP1Clean.Proofs.Chips.AluX0Chip.Formal
public import SP1Clean.Alignment.Chips.AluX0Chip.Bridge
public import Clean.Air.FlatComponent

/-! # The AluX0 opcode on a physical row

The byte lookup bounds the opcode for ALU instructions targeting x0.
-/

public section

open Clean

namespace SP1Clean.AluX0Chip

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

open Air.Flat Circuit

/-- The completed AluX0 columns at one physical component row. -/
@[expose] noncomputable def physicalCols (env : Environment (ZMod p)) : Columns (ZMod p) :=
  (AluX0Chip.component (p := p)).rowOutput env

/-- The completed AluX0 row view at one physical component row. -/
@[expose] noncomputable def physicalView (env : Environment (ZMod p)) : Trace.RowView (ZMod p) :=
  rowView ((AluX0Chip.component (p := p)).rowInput env) (physicalCols env)

omit [Fact (2 ^ 17 < p)] in
/-- Evaluation of AluX0's input selector, exposed without decomposing the reader blocks. -/
private theorem eval_inputIsReal (env : Environment (ZMod p))
    (input : Inputs (Expression (ZMod p))) :
    (Eval.eval env input).is_real = Expression.eval env input.is_real := by
  simpa only [CircuitType.eval_expr] using
    congrArg (fun value : Inputs (ZMod p) => value.is_real) (AluX0Chip.eval_inputs env input)

/-- The completed row has no additional witness cells. Each column is the
corresponding field of the evaluated immutable reader input. -/
theorem physicalCols_eq (env : Environment (ZMod p)) :
    physicalCols env =
      let input := Eval.eval env (varFromOffset (F := ZMod p) Inputs 0)
      ⟨input.state, input.adapter, input.opcode, input.is_real⟩ := by
  let x : Inputs (Expression (ZMod p)) := varFromOffset Inputs 0
  change (Eval.eval env ((elaborated (p := p)).output x (size Inputs)) : Columns (ZMod p)) =
    ⟨(Eval.eval env x).state, (Eval.eval env x).adapter, (Eval.eval env x).opcode, (Eval.eval env x).is_real⟩
  rw [directOutput_eq, eval_columns, eval_inputs]

/-- The chip-owned LTU byte pull (`opcode < 29`) occupies its declared slot in AluX0's Byte
interaction list. -/
private theorem ltuPull_mem_interactionsWith (input : Var Inputs (ZMod p)) (offset : ℕ) :
    ((Channels.byteChannel (p := p)).pulledIf input.is_real
        (⟨4, 1, input.opcode, 29⟩ : ByteRow (Expression (ZMod p)))).toRaw ∈
      ((AluX0Chip.main input).operations offset).interactionsWith
        (Channels.byteChannel (p := p)).toRaw := by
  rw [AluX0Chip.interactionsWith_byte_eq input offset]
  simp [AluX0Chip.exposedByteInteractions]

/-- The `ECALL` discriminant's `ZMod.val` is literal under the ambient field bound. -/
private theorem val_ecall_discriminant : ((50 : ZMod p)).val = 50 := by
  have hp := Fact.out (p := 2 ^ 17 < p)
  rw [show (50 : ZMod p) = ((50 : ℕ) : ZMod p) from by norm_cast,
    ZMod.val_natCast_of_lt (show (50 : ℕ) < p by omega)]

/-- AluX0's chip-owned LTU Byte pull, under the finished Byte-channel guarantee, bounds the
committed dynamic opcode column by `29` on active rows. -/
private theorem opcodeBound_of_byteGuarantees (input : Var Inputs (ZMod p)) (offset : ℕ)
    (env : Environment (ZMod p))
    (guarantees : Operations.ChannelGuarantees (Channels.byteChannel (p := p)).toRaw env
      ((AluX0Chip.main input).operations offset))
    (real : Expression.eval env input.is_real = 1) :
    (Expression.eval env input.opcode).val < 29 := by
  let ltu := (Channels.byteChannel (p := p)).pulledIf input.is_real
    (⟨4, 1, input.opcode, 29⟩ : ByteRow (Expression (ZMod p)))
  have ltuGuarantee : ltu.toRaw.Guarantees env :=
    Operations.forall_interactionsWith_iff.mpr guarantees _
      (ltuPull_mem_interactionsWith input offset)
  have typed := (ChannelInteraction.toRaw_guarantees env ltu).mp ltuGuarantee
  have spec : ByteRowSpec (Eval.eval env ltu.msg) := by
    have guarantee := typed rfl (by simpa only [ltu, circuit_norm] using real)
    change ByteRowSpec (Eval.eval env ltu.msg) at guarantee
    exact guarantee
  have msgEq : Eval.eval env ltu.msg =
      (⟨4, 1, Expression.eval env input.opcode, 29⟩ : ByteRow (ZMod p)) := by
    dsimp only [ltu, Channel.pulledIf, pulledIf]
    simp only [ProvableStruct.Clean.eval_eq_eval, ProvableStruct.structEvalLiteralProc, Expression.eval]
  rw [msgEq] at spec
  exact byteRowSpec_ltu_29_iff.mp spec

/-- A real physical AluX0 row's Program-bus opcode is never the `ECALL` discriminant `50`: the
chip's own LTU Byte pull bounds the dynamic opcode column by `29` (the committed-fragment
re-base's per-chip strengthening fact). The Byte-channel guarantee premise is discharged by
`sp1_finishedChannel_guarantees` at the whole-ensemble level. -/
theorem physicalViewOpcode_ne_ecall (env : Environment (ZMod p))
    (_constraints :
      (AluX0Chip.component (p := p)).operations.ConstraintsHold env)
    (guarantees :
      (AluX0Chip.component (p := p)).operations.ChannelGuarantees
        (Channels.byteChannel (p := p)).toRaw env)
    (real : (physicalView env).is_real = 1) :
    (physicalView env).opcode ≠ (50 : ZMod p) := by
  let input : Var Inputs (ZMod p) := varFromOffset Inputs 0
  let offset := size Inputs
  have inputEq : Eval.eval env input =
      (AluX0Chip.component (p := p)).rowInput env :=
    eval_varFromOffset_valueFromOffset Inputs 0 env
  have rowGuarantees : Operations.ChannelGuarantees (Channels.byteChannel (p := p)).toRaw env
      ((AluX0Chip.main input).operations offset) := by
    have h := (Component.channelGuarantees_iff env (Channels.byteChannel (p := p)).toRaw).mp
      guarantees
    simp only [Component.rowOperations, AluX0Chip.component, AluX0Chip.circuit_main_eq] at h
    exact h
  have viewIsReal : (physicalView env).is_real = (Eval.eval env input).is_real := by
    simpa only [physicalView, rowView] using
      congrArg (fun value : Inputs (ZMod p) => value.is_real) inputEq.symm
  have realInput : Expression.eval env input.is_real = 1 := by
    have realValue : (Eval.eval env input).is_real = 1 := viewIsReal.symm.trans real
    rwa [eval_inputIsReal] at realValue
  have opBound : (Expression.eval env input.opcode).val < 29 :=
    opcodeBound_of_byteGuarantees input offset env rowGuarantees realInput
  have viewOpcode : (physicalView env).opcode = Expression.eval env input.opcode := by
    rw [physicalView, physicalCols_eq]
    change (Eval.eval env input).opcode = _
    rw [eval_inputs]
    simp only [CircuitType.eval_expr]
  rw [viewOpcode]
  intro h
  rw [h, val_ecall_discriminant] at opBound
  omega

end SP1Clean.AluX0Chip
