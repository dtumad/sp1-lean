module

public import SP1Clean.Semantics.Execution.RetireSnapshot
public import SP1Clean.Semantics.Sail.SailControlExecute
public import SP1Clean.Semantics.Sail.SailControlFrame

/-! # Sparse execute and retirement of jumps and conditional branches

The selected address and optional link are the effects in the existing reductions of generated
Sail's JAL, JALR and BTYPE. Alignment is tested only at the selected address. Normal retirement
of the official instruction supplies the same alignment for the completeness direction.
-/

@[expose] public section

namespace SP1Clean.Semantics.SailSnapshot
open Sail LeanRV64D LeanRV64D.Functions Soundness.Target Advance

/-- Sparse register writeback with the architecture's discarded write to x0. -/
def writeGPR (snap : SailSnapshot) (rd : BitVec 5) (value : BitVec 64) : SailSnapshot :=
  if rd = 0 then snap else {snap with registers := snap.registers.insert (reg_idx_to_Register rd) (bitVecToRegidxVal rd value)}

theorem writeGPR_realize (snap : SailSnapshot) (rd : BitVec 5) (value : BitVec 64) :
    (snap.writeGPR rd value).realize = (if rd = 0 then snap.realize else
      {snap.realize with regs := snap.realize.regs.insert (reg_idx_to_Register rd) (bitVecToRegidxVal rd value)}) := by
  unfold writeGPR
  split <;> rfl

/-- Reading GPRs from a sparse carrier is independent of the map used to realize RAM. -/
theorem get_reg?_realize (s : SailSnapshot) : s.realize.get_reg? = s.skeleton.get_reg? := by
  funext i
  simp only [SailState.get_reg?, realize, skeleton]

/-- The instruction prelude leaves every input GPR untouched and stages the real sequential successor. -/
theorem stageRetirement_inputs (s : SailSnapshot) {pc : BitVec 64} (found : s.registers.get? Register.PC = some pc) :
    let t := (stageRetirement s pc).realize
    t.regs.get? Register.PC = some pc ∧ t.regs.get? Register.nextPC = some (pc + 4#64) ∧
      ∀ i, t.get_reg? i = s.skeleton.get_reg? i := by
  let prepared : SailState := {s.skeleton with regs := s.registers.insert Register.mip (TryStepReduction.refreshedMip s.skeleton)}
  let marked : SailState := {prepared with regs := prepared.regs.insert Register.minstret_increment (retirementEnabled s.skeleton)}
  refine ⟨?_, ?_, ?_⟩
  · simpa only [stageRetirement, retirementPrelude, realize, capture, skeleton, Std.ExtDHashMap.get?_insert,
      beq_iff_eq, reduceCtorEq, ↓reduceDIte] using found
  · exact Std.ExtDHashMap.get?_insert_self ..
  · intro i
    rw [get_reg?_realize]
    exact (SailState.get_reg?_insert_of_ne (s := marked) (reg := Register.nextPC)
      (by unfold reg_idx_to_Register; split <;> decide)).trans <|
      (SailState.get_reg?_insert_of_ne (s := prepared) (reg := Register.minstret_increment)
        (by unfold reg_idx_to_Register; split <;> decide)).trans <|
        SailState.get_reg?_insert_of_ne (s := s.skeleton) (reg := Register.mip)
          (by unfold reg_idx_to_Register; split <;> decide)

/-- A selected control transfer can optionally write the incoming sequential PC to a register. -/
structure ControlTransfer where
  /-- Selected next PC after branch or jump evaluation. -/
  destination : BitVec 64
  /-- Optional register receiving the sequential PC on a linking jump. -/
  link : Option (BitVec 5)

/-- Compute the selected address using the existing Sail branch predicate, sign extension and JALR mask. -/
def controlTransfer? (source : SailSnapshot) (pc : BitVec 64) : instruction → Option ControlTransfer
  | .JAL (imm, .Regidx rd) => some ⟨pc + sign_extend (m := 64) imm, some rd⟩
  | .JALR (imm, .Regidx rs1, .Regidx rd) => do
    let base ← source.skeleton.get_reg? rs1
    pure ⟨BitVec.update (base + sign_extend (m := 64) imm) 0 0#1, some rd⟩
  | .BTYPE (imm, .Regidx rs2, .Regidx rs1, op) => do
    let left ← source.skeleton.get_reg? rs1
    let right ← source.skeleton.get_reg? rs2
    pure ⟨if btypeTaken op left right then pc + sign_extend (m := 64) imm else pc + 4#64, none⟩
  | _ => none

/-- Apply the address and link from the execute-stage reduction to the staged snapshot. -/
def applyTransfer (staged : SailSnapshot) (pc : BitVec 64) (tr : ControlTransfer) : SailSnapshot :=
  let jumped := {staged with registers := staged.registers.insert Register.nextPC tr.destination}
  match tr.link with
  | none => jumped
  | some rd => jumped.writeGPR rd (pc + 4#64)

/-- Execute a control instruction and the common retirement tail, rejecting a misaligned target. -/
def controlRetire? (source : SailSnapshot) (pc : BitVec 64) (i : instruction) : Option SailSnapshot := do
  let tr ← controlTransfer? source pc i
  if tr.destination.toNat % 4 = 0 then finishRetirement? (applyTransfer (stageRetirement source pc) pc tr) else none

private theorem bitvec_aligned {word : BitVec 64} (aligned : word.toNat % 4 = 0) : word % 4#64 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod]
  exact aligned

private theorem transfer_configured (s : SailSnapshot) (pc : BitVec 64) (tr : ControlTransfer)
    (cfg : SailConfigured s.realize) : SailConfigured (applyTransfer s pc tr).realize := by
  let jumped := {s with registers := s.registers.insert Register.nextPC tr.destination}
  have valid : SailConfigured jumped.realize := SailConfigured.writeNextPC cfg _
  unfold applyTransfer
  cases link : tr.link with
  | none => exact valid
  | some rd => rw [writeGPR_realize]; exact SailConfigured.writeGPR valid rd _

private theorem applied_jump (s : SailSnapshot) (pc dst : BitVec 64) (rd : BitVec 5) :
    (applyTransfer s pc ⟨dst, some rd⟩).realize = if rd = 0#5 then
      {s.realize with regs := s.realize.regs.insert Register.nextPC dst} else
      {s.realize with regs := (s.realize.regs.insert Register.nextPC dst).insert (reg_idx_to_Register rd) (bitVecToRegidxVal rd (pc + 4#64))} := by
  simp only [applyTransfer, writeGPR_realize]
  rfl

private theorem control_execute {s : SailSnapshot} {pc : BitVec 64} (i : instruction) {tr : ControlTransfer}
    (cfg : SailConfigured s.realize) (atPc : s.registers.get? Register.PC = some pc)
    (selected : controlTransfer? s pc i = some tr) (aligned : tr.destination.toNat % 4 = 0) :
    let staged := stageRetirement s pc
    runSail (execute i) staged.realize = .ok (.Retire_Success ()) (applyTransfer staged pc tr).realize := by
  let staged := stageRetirement s pc
  have configured := stageRetirement_configured s pc cfg
  obtain ⟨current, stagedPc, regs⟩ := stageRetirement_inputs s atPc
  dsimp only
  unfold controlTransfer? at selected
  split at selected <;> try contradiction
  next imm rd =>
    cases Option.some.inj selected
    rw [applied_jump]
    exact execute_JAL_reaches imm rd pc staged.realize configured.init current stagedPc (bitvec_aligned aligned)
  next imm rs1 rd =>
    obtain ⟨value, read, rhs⟩ := Option.bind_eq_some_iff.mp selected
    cases Option.some.inj rhs
    rw [applied_jump]
    exact execute_JALR_reaches imm rs1 rd pc value staged.realize configured.init configured.toValidMemConfig
      stagedPc ((regs rs1).trans read) (bitvec_aligned aligned)
  next imm rs2 rs1 op =>
    obtain ⟨left, read1, tail⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨right, read2, rhs⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj rhs
    exact execute_BTYPE_reaches imm rs1 rs2 op pc _ left right staged.realize configured.init current stagedPc
      ((regs rs1).trans read1) ((regs rs2).trans read2)
      (fun taken => ite_eq_left taken) (fun fall => ite_eq_right (Bool.eq_false_iff.mp fall)) aligned

/-- Successful sparse control retirement authenticates all registers and memory of official Sail. -/
theorem controlRetire?_sound {s final : SailSnapshot} {program : GuestProgram} {pc : BitVec 64}
    {word : BitVec 32} {i : instruction} (cfg : SailConfigured s.realize) (loaded : RomLoaded program s.realize)
    (atPc : s.registers.get? Register.PC = some pc) (fetched : program.fetchWord pc = some word)
    (decoded : ConfiguredDecode word i) (ran : controlRetire? s pc i = some final) :
    SailRetiresNormally s.realize final.realize := by
  obtain ⟨tr, selected, done⟩ := Option.bind_eq_some_iff.mp ran
  split at done
  next aligned =>
    obtain ⟨actual, same, normal⟩ := normal_of_execute cfg loaded atPc fetched decoded (control_execute i cfg atPc selected aligned)
      (transfer_configured _ _ _ (stageRetirement_configured s pc cfg))
    exact Option.some.inj (same.symm.trans done) ▸ normal
  next => contradiction

private theorem taken_iff (op : bop) (left right : BitVec 64) :
    btypeTaken op left right = true ↔ BranchSail.branchCond op left right := by
  cases op <;> simp [btypeTaken, BranchSail.branchCond, zopz0zI_s, zopz0zKzJ_s, zopz0zI_u, zopz0zKzJ_u,
    BitVec.slt, BitVec.ult, Sail.BitVec.toNatInt]

/-- Every normally retired control instruction has the aligned selected transfer used by the compiler. -/
theorem controlRetire?_complete {s : SailSnapshot} {target : SailState} {program : GuestProgram} {pc : BitVec 64}
    {word : BitVec 32} {i : instruction} (family : ControlFlowInstruction i)
    (cfg : SailConfigured s.realize) (loaded : RomLoaded program s.realize)
    (atPc : s.registers.get? Register.PC = some pc) (fetched : program.fetchWord pc = some word)
    (decoded : ConfiguredDecode word i) (normal : SailRetiresNormally s.realize target) :
    ∃ final, controlRetire? s pc i = some final ∧ final.realize = target := by
  have selected : ∃ tr, controlTransfer? s pc i = some tr ∧ tr.destination.toNat % 4 = 0 := by
    have init := (configured_with_memory cfg ∅).init
    have input (index : BitVec 5) := initialized_gpr s.skeleton init index
    unfold ControlFlowInstruction at family
    split at family
    next args =>
      rcases args with ⟨imm, ⟨rd⟩⟩
      exact ⟨_, rfl, (jal_normal_successor cfg loaded atPc fetched decoded normal).2⟩
    next args =>
      rcases args with ⟨imm, ⟨rs⟩, ⟨rd⟩⟩
      obtain ⟨value, read⟩ := input rs
      have observed : s.realize.get_reg? rs = some value := by rw [get_reg?_realize]; exact read
      exact ⟨⟨BitVec.update (value + sign_extend (m := 64) imm) 0 0#1, some rd⟩, by simp [controlTransfer?, read], (jalr_normal_successor cfg loaded atPc fetched observed decoded normal).2⟩
    next args =>
      rcases args with ⟨imm, ⟨rs2⟩, ⟨rs1⟩, op⟩
      obtain ⟨left, read1⟩ := input rs1
      obtain ⟨right, read2⟩ := input rs2
      have observed1 : s.realize.get_reg? rs1 = some left := by rw [get_reg?_realize]; exact read1
      have observed2 : s.realize.get_reg? rs2 = some right := by rw [get_reg?_realize]; exact read2
      have both := branch_normal_successor cfg loaded atPc fetched observed1 observed2 decoded normal
      refine ⟨⟨if btypeTaken op left right then pc + sign_extend (m := 64) imm else pc + 4#64, none⟩,
        by simp [controlTransfer?, read1, read2], ?_⟩
      change (if btypeTaken op left right then pc + sign_extend (m := 64) imm else pc + 4#64).toNat % 4 = 0
      split
      next h => exact (both.1 ((taken_iff ..).mp h)).2
      next h => exact (both.2 (fun cond => h ((taken_iff ..).mpr cond))).2
    next => contradiction
  obtain ⟨tr, found, aligned⟩ := selected
  obtain ⟨final, first, retirement⟩ := normal_of_execute cfg loaded atPc fetched decoded (control_execute i cfg atPc found aligned)
    (transfer_configured _ _ _ (stageRetirement_configured s pc cfg))
  obtain ⟨_, _, _, _, _, _, _, computed⟩ := retirement
  obtain ⟨_, _, _, _, _, _, _, wanted⟩ := normal
  exact ⟨final, by simp [controlRetire?, found, aligned, first], (EStateM.Result.ok.inj (computed.symm.trans wanted)).2⟩

end SP1Clean.Semantics.SailSnapshot
