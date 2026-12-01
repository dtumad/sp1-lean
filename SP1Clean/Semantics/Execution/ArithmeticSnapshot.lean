module

public import SP1Clean.Semantics.Execution.RetireSnapshot
public import SP1Clean.Semantics.Sail.SailArithmeticFrame
import SP1Clean.Semantics.Sail.SailExecuteDispatch

/-! # Executing pinned Sail's integer arithmetic on a sparse snapshot

The full generated dispatch also contains extension functions without executable bytecode. Its
thirteen register-arithmetic branches do have executable definitions. Dispatch selects those
generated functions directly, and their existing reductions prove equality with the complete
Sail execute stage after restoring the sparse snapshot's memory.
-/

@[expose] public section

namespace SP1Clean.Semantics.SailSnapshot
open LeanRV64D LeanRV64D.Functions Soundness.Target Advance

/-- Select the pinned Sail execute function for any base or M-extension arithmetic constructor. -/
def arithmeticAction? : instruction → Option (SailM ExecutionResult)
  | .RTYPE (c, b, a, op) => some (execute_RTYPE c b a op)
  | .RTYPEW (c, b, a, op) => some (execute_RTYPEW c b a op)
  | .ITYPE (imm, b, a, op) => some (execute_ITYPE imm b a op)
  | .SHIFTIOP (n, b, a, op) => some (execute_SHIFTIOP n b a op)
  | .SHIFTIWOP (n, b, a, op) => some (execute_SHIFTIWOP n b a op)
  | .ADDIW (imm, b, a) => some (execute_ADDIW imm b a)
  | .UTYPE (imm, a, op) => some (execute_UTYPE imm a op)
  | .MUL (c, b, a, op) => some (execute_MUL c b a op)
  | .MULW (c, b, a) => some (execute_MULW c b a)
  | .DIV (c, b, a, unsigned) => some (execute_DIV c b a unsigned)
  | .DIVW (c, b, a, unsigned) => some (execute_DIVW c b a unsigned)
  | .REM (c, b, a, unsigned) => some (execute_REM c b a unsigned)
  | .REMW (c, b, a, unsigned) => some (execute_REMW c b a unsigned)
  | _ => none

/-- Arithmetic dispatch agrees definitionally with the original generated dispatcher on its domain. -/
theorem arithmeticAction?_eq {i : instruction} (arithmetic : ArithmeticInstruction i) :
    arithmeticAction? i = some (execute i) := by
  unfold ArithmeticInstruction at arithmetic
  split at arithmetic <;> first | contradiction | rfl

/-- Evaluate the selected generated action using only the sparse register and runtime carrier. -/
def arithmeticStage? (staged : SailSnapshot) (i : instruction) : Option SailSnapshot := do
  let act ← arithmeticAction? i
  match runSail act staged.skeleton with
  | .ok (.Retire_Success ()) next => some (capture next staged.memory)
  | _ => none

private theorem mem_writeback (state : SailState) (memory : Std.ExtHashMap ℕ (BitVec 8)) (rd : BitVec 5) (value : BitVec 64) :
    (if rd = 0#5 then {state with mem := memory} else
      {state with mem := memory, regs := state.regs.insert (reg_idx_to_Register rd) (bitVecToRegidxVal rd value)}) =
    { (if rd = 0#5 then state else
        {state with regs := state.regs.insert (reg_idx_to_Register rd) (bitVecToRegidxVal rd value)}) with mem := memory } := by
  split <;> rfl

private theorem arithmetic_with_memory {i : instruction} (arithmetic : ArithmeticInstruction i)
    (state : SailState) (init : state.isInitialized) (memory : Std.ExtHashMap ℕ (BitVec 8)) :
    ∃ post, runSail (execute i) state = .ok (.Retire_Success ()) post ∧
      runSail (execute i) {state with mem := memory} =
        .ok (.Retire_Success ()) {post with mem := memory} := by
  let dense := {state with mem := memory}
  have gpr (r : BitVec 5) := initialized_gpr state init r
  have pc := Std.ExtDHashMap.get?_eq_some_get (init Register.PC)
  unfold ArithmeticInstruction at arithmetic
  split at arithmetic <;> first | contradiction | rename_i args
  · rcases args with ⟨⟨c⟩, ⟨b⟩, ⟨a⟩, op⟩
    obtain ⟨l, left⟩ := gpr b
    obtain ⟨r, right⟩ := gpr c
    exact ⟨_, rtype_execute_reaches c b a op l r state left right,
      (rtype_execute_reaches c b a op l r dense left right).trans (congrArg _ (mem_writeback state memory a _))⟩
  · rcases args with ⟨⟨c⟩, ⟨b⟩, ⟨a⟩, op⟩
    obtain ⟨l, left⟩ := gpr b
    obtain ⟨r, right⟩ := gpr c
    exact ⟨_, rtypew_execute_reaches c b a op l r state left right,
      (rtypew_execute_reaches c b a op l r dense left right).trans (congrArg _ (mem_writeback state memory a _))⟩
  · rcases args with ⟨imm, ⟨b⟩, ⟨a⟩, op⟩
    obtain ⟨l, left⟩ := gpr b
    exact ⟨_, itype_execute_reaches imm b a op l state left,
      (itype_execute_reaches imm b a op l dense left).trans (congrArg _ (mem_writeback state memory a _))⟩
  · rcases args with ⟨imm, ⟨b⟩, ⟨a⟩, op⟩
    obtain ⟨l, left⟩ := gpr b
    exact ⟨_, shiftitype_execute_reaches imm b a op l state left,
      (shiftitype_execute_reaches imm b a op l dense left).trans (congrArg _ (mem_writeback state memory a _))⟩
  · rcases args with ⟨imm, ⟨b⟩, ⟨a⟩, op⟩
    obtain ⟨l, left⟩ := gpr b
    exact ⟨_, shiftiwtype_execute_reaches imm b a op l state left,
      (shiftiwtype_execute_reaches imm b a op l dense left).trans (congrArg _ (mem_writeback state memory a _))⟩
  · rcases args with ⟨imm, ⟨b⟩, ⟨a⟩⟩
    obtain ⟨l, left⟩ := gpr b
    exact ⟨_, execute_ADDIW_reaches imm b a l state left,
      (execute_ADDIW_reaches imm b a l dense left).trans (congrArg _ (mem_writeback state memory a _))⟩
  · rcases args with ⟨imm, ⟨a⟩, op⟩
    exact ⟨_, execute_UTYPE_reaches imm a op _ state pc,
      (execute_UTYPE_reaches imm a op _ dense pc).trans (congrArg _ (mem_writeback state memory a _))⟩
  · rcases args with ⟨⟨c⟩, ⟨b⟩, ⟨a⟩, op⟩
    obtain ⟨l, left⟩ := gpr b
    obtain ⟨r, right⟩ := gpr c
    exact ⟨_, execute_DIV_reaches c b a op l r state left right,
      (execute_DIV_reaches c b a op l r dense left right).trans (congrArg _ (mem_writeback state memory a _))⟩
  · rcases args with ⟨⟨c⟩, ⟨b⟩, ⟨a⟩, op⟩
    obtain ⟨l, left⟩ := gpr b
    obtain ⟨r, right⟩ := gpr c
    exact ⟨_, execute_REM_reaches c b a op l r state left right,
      (execute_REM_reaches c b a op l r dense left right).trans (congrArg _ (mem_writeback state memory a _))⟩
  · rcases args with ⟨⟨c⟩, ⟨b⟩, ⟨a⟩, op⟩
    obtain ⟨l, left⟩ := gpr b
    obtain ⟨r, right⟩ := gpr c
    exact ⟨_, execute_DIVW_reaches c b a op l r state left right,
      (execute_DIVW_reaches c b a op l r dense left right).trans (congrArg _ (mem_writeback state memory a _))⟩
  · rcases args with ⟨⟨c⟩, ⟨b⟩, ⟨a⟩, op⟩
    obtain ⟨l, left⟩ := gpr b
    obtain ⟨r, right⟩ := gpr c
    exact ⟨_, execute_REMW_reaches c b a op l r state left right,
      (execute_REMW_reaches c b a op l r dense left right).trans (congrArg _ (mem_writeback state memory a _))⟩
  · rcases args with ⟨⟨c⟩, ⟨b⟩, ⟨a⟩, op⟩
    obtain ⟨l, left⟩ := gpr b
    obtain ⟨r, right⟩ := gpr c
    exact ⟨_, execute_MUL_reaches c b a op l r state left right,
      (execute_MUL_reaches c b a op l r dense left right).trans (congrArg _ (mem_writeback state memory a _))⟩
  · rcases args with ⟨⟨c⟩, ⟨b⟩, ⟨a⟩⟩
    obtain ⟨l, left⟩ := gpr b
    obtain ⟨r, right⟩ := gpr c
    exact ⟨_, execute_MULW_reaches c b a l r state left right,
      (execute_MULW_reaches c b a l r dense left right).trans (congrArg _ (mem_writeback state memory a _))⟩

attribute [local irreducible] execute runSail

/-- A configured arithmetic source computes the official successful execute stage on all fields. -/
theorem arithmeticStage?_executes (staged : SailSnapshot) {i : instruction}
    (arithmetic : ArithmeticInstruction i) (cfg : SailConfigured staged.realize) :
    ∃ post, arithmeticStage? staged i = some post ∧
      runSail (execute i) staged.realize = .ok (.Retire_Success ()) post.realize ∧
      SailConfigured post.realize := by
  have sparseCfg : SailConfigured staged.skeleton := configured_with_memory cfg ∅
  obtain ⟨next, sparse, dense⟩ := arithmetic_with_memory arithmetic staged.skeleton sparseCfg.init
    (staged.memory.toSailMemory (2 ^ 48))
  let post := capture next staged.memory
  have restated : {next with mem := staged.memory.toSailMemory (2 ^ 48)} = post.realize := by
    cases next with
    | mk regs mem tags cycles output =>
      cases tags
      rfl
  have dense' : runSail (execute i) staged.realize = .ok (.Retire_Success ()) post.realize :=
    dense.trans (congrArg _ restated)
  obtain ⟨actual, ran, configured, _⟩ := arithmetic_execute_successor staged.realize cfg i arithmetic
  have same := (EStateM.Result.ok.inj (dense'.symm.trans ran)).2
  refine ⟨post, ?_, dense', same ▸ configured⟩
  rw [arithmeticStage?, arithmeticAction?_eq arithmetic]
  change (match runSail (execute i) staged.skeleton with
    | .ok (.Retire_Success ()) next => some (capture next staged.memory)
    | _ => none) = some post
  rw [sparse]

/-- Compute a full normal-retirement candidate with the original sparse memory. -/
def arithmeticRetire? (source : SailSnapshot) (pc : BitVec 64) (i : instruction) : Option SailSnapshot := do
  let post ← arithmeticStage? (stageRetirement source pc) i
  finishRetirement? post

/-- Every returned candidate came from one of the generated arithmetic branches. -/
theorem arithmeticRetire?_arithmetic {source final : SailSnapshot} {pc : BitVec 64} {i : instruction}
    (ran : arithmeticRetire? source pc i = some final) : ArithmeticInstruction i := by
  obtain ⟨_, stage, _⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, action, _⟩ := Option.bind_eq_some_iff.mp stage
  unfold arithmeticAction? at action
  split at action <;> trivial

/-- At an authenticated fetch, the sparse computation produces exactly a normal Sail retirement. -/
theorem arithmeticRetire?_normal (source : SailSnapshot) {program : GuestProgram}
    {pc : BitVec 64} {word : BitVec 32} {i : instruction}
    (arithmetic : ArithmeticInstruction i) (cfg : SailConfigured source.realize)
    (loaded : RomLoaded program source.realize) (atPc : source.registers.get? Register.PC = some pc)
    (fetched : program.fetchWord pc = some word) (decoded : ConfiguredDecode word i) :
    ∃ final, arithmeticRetire? source pc i = some final ∧ SailRetiresNormally source.realize final.realize := by
  obtain ⟨post, first, actual, configured⟩ := arithmeticStage?_executes _ arithmetic (stageRetirement_configured source pc cfg)
  obtain ⟨final, last, normal⟩ := normal_of_execute cfg loaded atPc fetched decoded actual configured
  exact ⟨final, by simp [arithmeticRetire?, first, last], normal⟩

end SP1Clean.Semantics.SailSnapshot
