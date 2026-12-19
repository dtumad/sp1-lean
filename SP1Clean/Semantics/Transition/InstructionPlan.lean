module

public import SP1Clean.Semantics.Memory.SailMemory
public import SP1Clean.Semantics.Transition.AccessPlan
public import SP1Clean.Semantics.Sail.ExecutionFootprint
public import SP1Clean.Semantics.ISA.ProgramProjection

/-!
# Semantic instruction access-plan extraction

This module projects one decoded, supported LeanRV64D instruction and its source/target Sail states
onto the field-free `InstructionAccessPlan` shared by trace completeness.  It is deliberately only a
projection:

* register pulls and immutable read-backs come from the source state;
* a genuine destination push comes from the target state (an `x0` destination is an immutable
  read-back of zero);
* a load/store names the aligned eight-byte `RamCell` containing its effective byte address and
  reads the full prior/post cell from the source/target states; and
* unsupported instructions, absent registers, or a RAM cell with any absent byte fail closed.

The emitted roles are in SP1 record-time order: `RAM`, C, B, A, with absent immediate roles omitted.
No clock, timestamp, opcode copy, chip row, event record, or execution relation is introduced here.
The compiler proves that `instructionAccessPlan?` returns a plan at each ordinary step of an
admissible execution.
-/

@[expose] public section

open LeanRV64D

namespace SP1Clean.Semantics

open Sail LeanRV64D LeanRV64D.Functions
open SP1Clean.Semantics (instructionRouteId instructionRouteKey)

/-! ## Field-free operand projections -/

/-- The wrapped 64-bit effective address used by ordinary loads and stores. -/
def memoryEffectiveAddress (base : BitVec 64) (offset : BitVec 12) : BitVec 64 :=
  base + offset.signExtend 64

/-- The canonical aligned eight-byte cell containing a byte address. -/
def ramCellOfByteAddress (address : BitVec 64) : RamCell :=
  BitVec.ofNat 61 (address.toNat / 8)

/-- The aligned RAM cell touched by a memory instruction with this base and immediate. -/
def memoryRamCell (base : BitVec 64) (offset : BitVec 12) : RamCell :=
  ramCellOfByteAddress (memoryEffectiveAddress base offset)

/-! ## Canonical plan constructors -/

/-- A register role which posts exactly the value it read. -/
private def registerReadback (slot : AccessSlot) (index : BitVec 5)
    (value : BitVec 64) : PlannedTouch where
  slot := slot
  loc := .reg index
  pulled := value
  pushed := value

/-- The A-role prior and post values of a genuine destination (or an `x0` read-back). -/
private def registerDestination (index : BitVec 5) (prior post : BitVec 64) : PlannedTouch where
  slot := .opA
  loc := .reg index
  pulled := prior
  pushed := post

/-- The full prior and post values of one aligned RAM cell. -/
private def ramAccess (cell : RamCell) (prior post : BitVec 64) : PlannedTouch where
  slot := .ram
  loc := .ram cell
  pulled := prior
  pushed := post

/-- A destination at `x0` is the adapter's immutable zero read-back; other destinations are read
from the target state. -/
private def destinationPost? (target : LocationValues) (index : BitVec 5)
    (prior : BitVec 64) : Option (BitVec 64) :=
  if index = 0 then some prior else target (.reg index)

private theorem cba_wellFormed (c b a : BitVec 5) (cv bv av post : BitVec 64) :
    InstructionAccessPlan.WellFormed
      [registerReadback .opC c cv, registerReadback .opB b bv,
        registerDestination a av post] := by
  constructor <;> simp [registerReadback, registerDestination, AccessSlot.Accepts]

private theorem ba_wellFormed (b a : BitVec 5) (bv av post : BitVec 64) :
    InstructionAccessPlan.WellFormed
      [registerReadback .opB b bv, registerDestination a av post] := by
  constructor <;> simp [registerReadback, registerDestination, AccessSlot.Accepts]

private theorem a_wellFormed (a : BitVec 5) (av post : BitVec 64) :
    InstructionAccessPlan.WellFormed [registerDestination a av post] := by
  constructor <;> simp [registerDestination, AccessSlot.Accepts]

private theorem baReadback_wellFormed (b a : BitVec 5) (bv av : BitVec 64) :
    InstructionAccessPlan.WellFormed
      [registerReadback .opB b bv, registerReadback .opA a av] := by
  constructor <;> simp [registerReadback, AccessSlot.Accepts]

private theorem ramBa_wellFormed (cell : RamCell) (b a : BitVec 5)
    (oldRam newRam bv av post : BitVec 64) :
    InstructionAccessPlan.WellFormed
      [ramAccess cell oldRam newRam, registerReadback .opB b bv,
        registerDestination a av post] := by
  constructor <;> simp [ramAccess, registerReadback, registerDestination, AccessSlot.Accepts]

private theorem ramBaReadback_wellFormed (cell : RamCell) (b a : BitVec 5)
    (oldRam newRam bv av : BitVec 64) :
    InstructionAccessPlan.WellFormed
      [ramAccess cell oldRam newRam, registerReadback .opB b bv,
        registerReadback .opA a av] := by
  constructor <;> simp [ramAccess, registerReadback, AccessSlot.Accepts]

/-- Internal proof-carrying result.  Erasing the proof below gives the public `Option` API while
making the canonical ordering theorem independent of option-case proof plumbing. -/
private structure CertifiedInstructionPlan where
  plan : InstructionAccessPlan
  wellFormed : plan.WellFormed
  length_le_three : plan.length ≤ 3

private def cbaPlan? (source target : LocationValues) (rs2 rs1 rd : regidx) :
    Option CertifiedInstructionPlan := do
  let c := regidxBits rs2
  let b := regidxBits rs1
  let a := regidxBits rd
  let cv ← source (.reg c)
  let bv ← source (.reg b)
  let av ← source (.reg a)
  let post ← destinationPost? target a av
  pure ⟨[registerReadback .opC c cv, registerReadback .opB b bv,
    registerDestination a av post], cba_wellFormed c b a cv bv av post, by simp⟩

private def baPlan? (source target : LocationValues) (rs1 rd : regidx) :
    Option CertifiedInstructionPlan := do
  let b := regidxBits rs1
  let a := regidxBits rd
  let bv ← source (.reg b)
  let av ← source (.reg a)
  let post ← destinationPost? target a av
  pure ⟨[registerReadback .opB b bv, registerDestination a av post],
    ba_wellFormed b a bv av post, by simp⟩

private def aPlan? (source target : LocationValues) (rd : regidx) :
    Option CertifiedInstructionPlan := do
  let a := regidxBits rd
  let av ← source (.reg a)
  let post ← destinationPost? target a av
  pure ⟨[registerDestination a av post], a_wellFormed a av post, by simp⟩

private def baReadbackPlan? (source : LocationValues) (rsB rsA : regidx) :
    Option CertifiedInstructionPlan := do
  let b := regidxBits rsB
  let a := regidxBits rsA
  let bv ← source (.reg b)
  let av ← source (.reg a)
  pure ⟨[registerReadback .opB b bv, registerReadback .opA a av],
    baReadback_wellFormed b a bv av, by simp⟩

private def loadPlan? (source target : LocationValues) (offset : BitVec 12)
    (rs1 rd : regidx) : Option CertifiedInstructionPlan := do
  let b := regidxBits rs1
  let a := regidxBits rd
  let bv ← source (.reg b)
  let av ← source (.reg a)
  let post ← destinationPost? target a av
  let cell := memoryRamCell bv offset
  let oldRam ← source (.ram cell)
  let newRam ← target (.ram cell)
  pure ⟨[ramAccess cell oldRam newRam, registerReadback .opB b bv,
    registerDestination a av post], ramBa_wellFormed cell b a oldRam newRam bv av post, by simp⟩

private def storePlan? (source target : LocationValues) (offset : BitVec 12)
    (rs2 rs1 : regidx) : Option CertifiedInstructionPlan := do
  let b := regidxBits rs1
  let a := regidxBits rs2
  let bv ← source (.reg b)
  let av ← source (.reg a)
  let cell := memoryRamCell bv offset
  let oldRam ← source (.ram cell)
  let newRam ← target (.ram cell)
  pure ⟨[ramAccess cell oldRam newRam, registerReadback .opB b bv,
    registerReadback .opA a av], ramBaReadback_wellFormed cell b a oldRam newRam bv av, by simp⟩

/-! ## Instruction extraction -/

/-- The five adapter shapes selected by every instruction constructor covered by
`instructionRouteId`.  This function assumes only that routing has already succeeded. -/
private def instructionPlanByShape? (source target : LocationValues) :
    instruction → Option CertifiedInstructionPlan
  | .RTYPE (rs2, rs1, rd, _) => cbaPlan? source target rs2 rs1 rd
  | .ITYPE (_, rs1, rd, _) => baPlan? source target rs1 rd
  | .UTYPE (_, rd, _) => aPlan? source target rd
  | .JAL (_, rd) => aPlan? source target rd
  | .JALR (_, rs1, rd) => baPlan? source target rs1 rd
  | .BTYPE (_, rs2, rs1, _) => baReadbackPlan? source rs2 rs1
  | .LOAD (offset, rs1, rd, _, _) => loadPlan? source target offset rs1 rd
  | .STORE (offset, rs2, rs1, _) => storePlan? source target offset rs2 rs1
  | .SHIFTIOP (_, rs1, rd, _) => baPlan? source target rs1 rd
  | .SHIFTIWOP (_, rs1, rd, _) => baPlan? source target rs1 rd
  | .ADDIW (_, rs1, rd) => baPlan? source target rs1 rd
  | .RTYPEW (rs2, rs1, rd, _) => cbaPlan? source target rs2 rs1 rd
  | .MUL (rs2, rs1, rd, _) => cbaPlan? source target rs2 rs1 rd
  | .MULW (rs2, rs1, rd) => cbaPlan? source target rs2 rs1 rd
  | .DIV (rs2, rs1, rd, _) => cbaPlan? source target rs2 rs1 rd
  | .DIVW (rs2, rs1, rd, _) => cbaPlan? source target rs2 rs1 rd
  | .REM (rs2, rs1, rd, _) => cbaPlan? source target rs2 rs1 rd
  | .REMW (rs2, rs1, rd, _) => cbaPlan? source target rs2 rs1 rd
  | _ => none

/-- Proof-carrying implementation behind the public extractor.  The route guard is intentional:
the shape match cannot accidentally make an instruction available outside the canonical supported
profile if decode/routing changes later. -/
private def certifiedInstructionPlan? (decoded : instruction) (source target : LocationValues) :
    Option CertifiedInstructionPlan :=
  match instructionRouteId decoded with
  | none => none
  | some _ => instructionPlanByShape? source target decoded

/-- Extract the canonical adapter plan from any complete incoming and outgoing location readers. -/
@[no_expose] def instructionAccessPlanFrom? (decoded : instruction) (source target : LocationValues) :
    Option InstructionAccessPlan :=
  (certifiedInstructionPlan? decoded source target).map CertifiedInstructionPlan.plan

/-- Extract the exact field-free offline-memory roles of one supported decoded instruction.

The result contains at most three roles for the current supported profile: `C,B,A` for register
ALU operations, `B,A` for immediate/control-source operations, `A` for J/U operations, and
`RAM,B,A` for loads/stores.  An `x0` destination and the A slot of branch/store are immutable
read-backs rather than architectural writes. -/
def instructionAccessPlan? (decoded : instruction) (source target : SailState) :
    Option InstructionAccessPlan :=
  instructionAccessPlanFrom? decoded (locContent source) (locContent target)

/-- Operand roles and decoded register indices in SP1's genuine ascending access order.
RAM's runtime address comes from the base register and signed immediate. -/
def instructionOperands : instruction → List (AccessSlot × Option (BitVec 5))
  | .RTYPE (c, b, a, _) | .RTYPEW (c, b, a, _) | .MUL (c, b, a, _) | .MULW (c, b, a)
    | .DIV (c, b, a, _) | .DIVW (c, b, a, _) | .REM (c, b, a, _) | .REMW (c, b, a, _) =>
    [(.opC, some (regidxBits c)), (.opB, some (regidxBits b)), (.opA, some (regidxBits a))]
  | .ITYPE (_, b, a, _) | .JALR (_, b, a) | .BTYPE (_, b, a, _) | .SHIFTIOP (_, b, a, _)
    | .SHIFTIWOP (_, b, a, _) | .ADDIW (_, b, a) =>
    [(.opB, some (regidxBits b)), (.opA, some (regidxBits a))]
  | .UTYPE (_, a, _) | .JAL (_, a) => [(.opA, some (regidxBits a))]
  | .LOAD (_, b, a, _, _) | .STORE (_, a, b, _) => [(.ram, none), (.opB, some (regidxBits b)), (.opA, some (regidxBits a))]
  | _ => []

/-- Instruction access roles, projected from the same decoded physical operands. -/
def instructionAccessSlots (decoded : instruction) : List AccessSlot := (instructionOperands decoded).map Prod.fst

/-- Recover the register index of a concrete planned operand, or the RAM role. -/
def PlannedTouch.operand (touch : PlannedTouch) : AccessSlot × Option (BitVec 5) :=
  (touch.slot, match touch.loc with | .reg i => some i | .ram _ => none)

private theorem byShape_of_extracted {decoded : instruction} {source target : SailState}
    {plan : InstructionAccessPlan} (generated : instructionAccessPlan? decoded source target = some plan) :
    (instructionPlanByShape? (locContent source) (locContent target) decoded).map (·.plan) = some plan := by
  unfold instructionAccessPlan? instructionAccessPlanFrom? certifiedInstructionPlan? at generated
  split at generated
  · contradiction
  · exact generated

/-- Erasing words from an actual plan preserves all decoded register indices and their roles.
This includes both occurrences of an aliased register and the reversed register naming of stores. -/
theorem instructionAccessPlan_operands {decoded : instruction} {source target : SailState}
    {plan : InstructionAccessPlan} (generated : instructionAccessPlan? decoded source target = some plan) :
    plan.map PlannedTouch.operand = instructionOperands decoded := by
  have byShape := byShape_of_extracted generated
  clear generated
  cases decoded <;> rename_i chunk <;> cases chunk <;>
    simp only [locContent, instructionPlanByShape?, cbaPlan?, baPlan?, aPlan?, baReadbackPlan?,
      loadPlan?, storePlan?, Option.map_eq_some_iff, Option.bind_eq_bind,
      Option.bind_eq_some_iff, pure, Option.some.injEq] at byShape
  all_goals
    rcases byShape with ⟨certified, generated, rfl⟩
    repeat' rcases generated with ⟨_, _, generated⟩
  all_goals rfl

/-- Erasing values from a successful canonical extraction yields exactly its instruction roles. -/
theorem instructionAccessPlan_slots {decoded : instruction} {source target : SailState}
    {plan : InstructionAccessPlan}
    (generated : instructionAccessPlan? decoded source target = some plan) :
    plan.map PlannedTouch.slot = instructionAccessSlots decoded := by
  simpa only [instructionAccessSlots, List.map_map, Function.comp_def, PlannedTouch.operand] using congrArg (List.map Prod.fst) (instructionAccessPlan_operands generated)

private theorem get_reg?_of_x0 (source : SailState) {rd : regidx}
    (zero : SP1Clean.Semantics.regidxIsX0 rd = true) :
    source.get_reg? (regidxBits rd) = some 0 := by
  cases rd with
  | Regidx idx =>
    change decide (idx = 0) = true at zero
    simp [regidxBits, of_decide_eq_true zero, SailState.get_reg?]

/-- On every canonical adapter shape, the A role named by a zero route key pulls the architectural
zero. This also applies to the immutable A-role source register of branch and store instructions. -/
theorem instructionAccessPlan_opA_x0 {decoded : instruction} {source target : SailState}
    {plan : InstructionAccessPlan} {key : SP1Clean.Semantics.InstructionRouteKey}
    (generated : instructionAccessPlan? decoded source target = some plan)
    (keyEq : instructionRouteKey decoded = some key) (zero : key.opAIsX0 = true)
    {touch : PlannedTouch} (member : touch ∈ plan) (slot : touch.slot = .opA) : touch.pulled = 0 := by
  have byShape := byShape_of_extracted generated
  clear generated
  cases decoded <;> rename_i chunk <;> cases chunk <;> simp only [instructionRouteKey] at keyEq
  all_goals first | contradiction | cases Option.some.inj keyEq
  all_goals
    have read := get_reg?_of_x0 source zero
    simp only [locContent, instructionPlanByShape?, cbaPlan?, baPlan?, aPlan?, baReadbackPlan?, loadPlan?, storePlan?,
      read, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at byShape
    obtain ⟨cert, generated, rfl⟩ := byShape
    repeat' obtain ⟨_, _, generated⟩ := generated
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    repeat' rcases member with rfl | member
    all_goals first | contradiction | rfl

/-- The base in the B slot of an extracted load or store comes from its decoded source register.
This links the effective address used by the adapter to the address checked by native execution. -/
theorem instructionAccessPlan_memory_base {decoded : instruction} {source target : SailState}
    {plan : InstructionAccessPlan} (generated : instructionAccessPlan? decoded source target = some plan)
    {touch : PlannedTouch} (member : touch ∈ plan) (slot : touch.slot = .opB) :
    match (generalizing := false) decoded with
    | .LOAD (_, rs1, _, _, _) | .STORE (_, _, rs1, _) => source.get_reg? (regidxBits rs1) = some touch.pulled
    | _ => True := by
  have byShape := byShape_of_extracted generated
  clear generated
  cases decoded <;> rename_i chunk <;> cases chunk <;> try trivial
  all_goals
    simp only [locContent, instructionPlanByShape?, loadPlan?, storePlan?, Option.map_eq_some_iff, Option.bind_eq_bind,
      Option.bind_eq_some_iff, pure, Option.some.injEq] at byShape
    obtain ⟨cert, generated, rfl⟩ := byShape
    repeat' obtain ⟨_, _, generated⟩ := generated
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    repeat' rcases member with rfl | member
    all_goals first | contradiction | assumption

/-- A produced plan is routed by one of the twenty-five canonical instruction-table identities. -/
theorem instructionRouteId_exists_of_accessPlan {decoded : instruction} {source target : SailState}
    {plan : InstructionAccessPlan}
    (generated : instructionAccessPlan? decoded source target = some plan) :
    ∃ id, instructionRouteId decoded = some id := by
  unfold instructionAccessPlan? instructionAccessPlanFrom? certifiedInstructionPlan? at generated
  cases routeEq : instructionRouteId decoded with
  | none => simp [routeEq] at generated
  | some id => exact ⟨id, rfl⟩

/-- Every extracted plan has the canonical role ordering, location kinds, and C/B read-backs. -/
theorem instructionAccessPlan_wellFormed {decoded : instruction} {source target : SailState}
    {plan : InstructionAccessPlan}
    (generated : instructionAccessPlan? decoded source target = some plan) :
    plan.WellFormed := by
  unfold instructionAccessPlan? instructionAccessPlanFrom? at generated
  cases certifiedEq : certifiedInstructionPlan? decoded (locContent source) (locContent target) with
  | none => simp [certifiedEq] at generated
  | some certified =>
      simp only [certifiedEq, Option.map_some, Option.some.injEq] at generated
      subst plan
      exact certified.wellFormed

/-- The supported instruction profile emits at most three actual Memory-bus locations per row. -/
theorem instructionAccessPlan_length_le_three {decoded : instruction} {source target : SailState}
    {plan : InstructionAccessPlan}
    (generated : instructionAccessPlan? decoded source target = some plan) :
    plan.length ≤ 3 := by
  unfold instructionAccessPlan? instructionAccessPlanFrom? at generated
  cases certifiedEq : certifiedInstructionPlan? decoded (locContent source) (locContent target) with
  | none => simp [certifiedEq] at generated
  | some certified =>
      simp only [certifiedEq, Option.map_some, Option.some.injEq] at generated
      subst plan
      exact certified.length_le_three

/-- Availability of the one RAM cell selected by a decoded memory instruction. This local
projection lemma's premise is derived from complete execution memory, not added to shard validity. -/
def InstructionCellsPresent (decoded : instruction) (source target : SailState) : Prop :=
  match decoded with
  | .LOAD (offset, rs1, _, _, _) | .STORE (offset, _, rs1, _) =>
      ∀ base, source.get_reg? (regidxBits rs1) = some base →
        (ramWord64? source (memoryRamCell base offset).baseAddr).isSome ∧
          (ramWord64? target (memoryRamCell base offset).baseAddr).isSome
  | _ => True

/-- The existing access extractor is total when registers and the decoded instruction's
actual RAM cell are present. The complete-path adapter derives these observations from semantics. -/
theorem instructionAccessPlan?_isSome {decoded : instruction} {source target : SailState}
    (routed : (instructionRouteId decoded).isSome)
    (incoming : ∀ index, (source.get_reg? index).isSome)
    (outgoing : ∀ index, (target.get_reg? index).isSome)
    (memory : InstructionCellsPresent decoded source target) :
    (instructionAccessPlan? decoded source target).isSome := by
  classical
  choose prior priorEq using fun index => Option.isSome_iff_exists.mp (incoming index)
  choose post postEq using fun index => Option.isSome_iff_exists.mp (outgoing index)
  obtain ⟨id, route⟩ := Option.isSome_iff_exists.mp routed
  simp only [instructionAccessPlan?, instructionAccessPlanFrom?, certifiedInstructionPlan?, route, Option.isSome_map]
  have keySome : (instructionRouteKey decoded).isSome := by
    exact Option.isSome_of_isSome_bind routed
  obtain ⟨key, keyEq⟩ := Option.isSome_iff_exists.mp keySome
  simp only [SP1Clean.Semantics.instructionRouteKey] at keyEq
  split at keyEq
  all_goals try first
    | contradiction
    | solve
      | simp only [locContent, instructionPlanByShape?, cbaPlan?, baPlan?, aPlan?, baReadbackPlan?,
          priorEq, destinationPost?]
        split_ifs <;> simp [postEq]
      | simp [locContent, instructionPlanByShape?, baReadbackPlan?, priorEq]
  · rename_i offset rs1 rd unsigned width
    obtain ⟨oldPresent, newPresent⟩ := memory _ (priorEq (regidxBits rs1))
    obtain ⟨oldRam, oldEq⟩ := Option.isSome_iff_exists.mp oldPresent
    obtain ⟨newRam, newEq⟩ := Option.isSome_iff_exists.mp newPresent
    simp only [locContent, instructionPlanByShape?, loadPlan?, priorEq, destinationPost?]
    split_ifs <;> simp [postEq, oldEq, newEq]
  · rename_i offset rs2 rs1 width
    obtain ⟨oldPresent, newPresent⟩ := memory _ (priorEq (regidxBits rs1))
    obtain ⟨oldRam, oldEq⟩ := Option.isSome_iff_exists.mp oldPresent
    obtain ⟨newRam, newEq⟩ := Option.isSome_iff_exists.mp newPresent
    simp [locContent, instructionPlanByShape?, storePlan?, priorEq, oldEq, newEq]

/-- A RAM location in the canonical plan belongs to a decoded load or store at its actual incoming base. -/
theorem instructionAccessPlan_ram {source target : SailState} {plan : InstructionAccessPlan} {decoded : instruction}
    (generated : instructionAccessPlan? decoded source target = some plan) {cell : RamCell}
    (member : MemLoc.ram cell ∈ plan.map PlannedTouch.loc) :
    match (generalizing := false) decoded with
    | .LOAD (imm, rs1, _, _, _) | .STORE (imm, _, rs1, _) =>
      ∃ base, source.get_reg? (regidxBits rs1) = some base ∧ cell = memoryRamCell base imm
    | _ => False := by
  have shape := byShape_of_extracted generated
  clear generated
  cases decoded <;> rename_i operands <;> cases operands <;>
    simp only [locContent, instructionPlanByShape?, cbaPlan?, baPlan?, aPlan?, baReadbackPlan?, loadPlan?, storePlan?,
      Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at shape
  all_goals
    obtain ⟨cert, made, rfl⟩ := shape
    repeat' obtain ⟨_, _, made⟩ := made
  all_goals simp [ramAccess, registerReadback, registerDestination] at member
  all_goals exact ⟨_, by assumption, member⟩

/-- Every actual decoded register destination has a physical location in the canonical access plan. -/
theorem instructionAccessPlan_destination {source target : SailState} {plan : InstructionAccessPlan} {decoded : instruction}
    {index : BitVec 5} (selected : instructionDestination? decoded = some index)
    (generated : instructionAccessPlan? decoded source target = some plan) : MemLoc.reg index ∈ plan.map PlannedTouch.loc := by
  have shape := byShape_of_extracted generated
  clear generated
  cases decoded <;> rename_i operands <;> cases operands <;> simp only [instructionDestination?] at selected
  all_goals first | contradiction | cases Option.some.inj selected
  all_goals
    simp only [locContent, instructionPlanByShape?, cbaPlan?, baPlan?, aPlan?, loadPlan?, Option.map_eq_some_iff,
      Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at shape
    obtain ⟨cert, made, rfl⟩ := shape
    repeat' obtain ⟨_, _, made⟩ := made
    simp [registerDestination]

/-- The store's complete RAM cell occurs in its extracted plan at the incoming effective address. -/
theorem storePlan_cell {source target : SailState} {plan : InstructionAccessPlan} {imm : BitVec 12}
    {rs1 rs2 : regidx} {width : word_width} {base : BitVec 64}
    (read : source.get_reg? (regidxBits rs1) = some base)
    (generated : instructionAccessPlan? (.STORE (imm, rs2, rs1, width)) source target = some plan) :
    MemLoc.ram (memoryRamCell base imm) ∈ plan.map PlannedTouch.loc := by
  have shape := byShape_of_extracted generated
  simp only [locContent, instructionPlanByShape?, storePlan?, read, Option.bind_some, Option.map_eq_some_iff,
    Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at shape
  obtain ⟨cert, made, rfl⟩ := shape
  repeat' obtain ⟨_, _, made⟩ := made
  exact List.mem_cons_self

/-- The two canonical JALR touches read the base and prior destination from the incoming state,
even when the two register roles alias. -/
theorem jalrPlan_pulled {source target : SailState} {plan : InstructionAccessPlan} {imm : BitVec 12}
    {rs1 rd : regidx} {base prior : BitVec 64}
    (read : source.get_reg? (regidxBits rs1) = some base) (dest : source.get_reg? (regidxBits rd) = some prior)
    (generated : instructionAccessPlan? (.JALR (imm, rs1, rd)) source target = some plan) :
    plan.map PlannedTouch.pulled = [base, prior] := by
  have route : instructionRouteId (.JALR (imm, rs1, rd)) = some .jalr := rfl
  cases post : destinationPost? (locContent target) (regidxBits rd) prior with
  | none => simp [instructionAccessPlan?, instructionAccessPlanFrom?, certifiedInstructionPlan?, locContent, route, instructionPlanByShape?, baPlan?, read, dest, post] at generated
  | some value =>
    simp [instructionAccessPlan?, instructionAccessPlanFrom?, certifiedInstructionPlan?, locContent, route, instructionPlanByShape?, baPlan?,
      read, dest, post] at generated
    cases generated
    rfl

/-- The branch adapter reads rs2 first and rs1 second. Both come from its actual incoming state. -/
theorem branchPlan_pulled {source target : SailState} {plan : InstructionAccessPlan} {imm : BitVec 13}
    {rs2 rs1 : regidx} {op : bop} {left right : BitVec 64}
    (read1 : source.get_reg? (regidxBits rs1) = some left) (read2 : source.get_reg? (regidxBits rs2) = some right)
    (generated : instructionAccessPlan? (.BTYPE (imm, rs2, rs1, op)) source target = some plan) :
    plan.map PlannedTouch.pulled = [right, left] := by
  have route : instructionRouteId (.BTYPE (imm, rs2, rs1, op)) = some .branch := by cases op <;> rfl
  simp [instructionAccessPlan?, instructionAccessPlanFrom?, certifiedInstructionPlan?, locContent, route, instructionPlanByShape?, baReadbackPlan?,
    read2, read1] at generated
  cases generated
  rfl

private def afterWrites (source target : SailState) (destination : Option (BitVec 5)) (memory : Option RamCell) : LocationValues
  | .reg index => if destination = some index then target.get_reg? index else source.get_reg? index
  | .ram cell => if memory = some cell then locContent target (.ram cell) else locContent source (.ram cell)

private theorem after_no_writes (source target : SailState) : afterWrites source target none none = locContent source := by
  funext loc
  cases loc <;> rfl

private theorem readback_step (source target : SailState) (memory : Option RamCell) (slot : AccessSlot)
    {index : BitVec 5} {value : BitVec 64} (read : source.get_reg? index = some value) :
    InstructionAccessPlan.applyTouch? (afterWrites source target none memory) (registerReadback slot index value) =
      some (afterWrites source target none memory) := by
  have same : afterWrites source target none memory (.reg index) = some value := read
  simp only [InstructionAccessPlan.applyTouch?, registerReadback, same, ↓reduceIte, Option.some.injEq]
  exact Function.update_eq_self_iff.mpr same.symm

private theorem destination_step (source target : SailState) (memory : Option RamCell) {index : BitVec 5} {prior post : BitVec 64}
    (read : source.get_reg? index = some prior) (generated : destinationPost? (locContent target) index prior = some post) :
    InstructionAccessPlan.applyTouch? (afterWrites source target none memory) (registerDestination index prior post) =
      some (afterWrites source target (some index) memory) := by
  have pushed : target.get_reg? index = some post := by
    by_cases zero : index = 0
    · rw [zero] at read generated ⊢
      simp only [SailState.get_reg?, ↓reduceIte, Option.some.injEq] at read ⊢
      simpa only [destinationPost?, ↓reduceIte, Option.some.injEq, ← read] using generated
    · simpa only [destinationPost?, zero, ↓reduceIte, locContent] using generated
  have same : afterWrites source target none memory (.reg index) = some prior := read
  simp only [InstructionAccessPlan.applyTouch?, registerDestination, same, ↓reduceIte, Option.some.injEq]
  funext loc
  cases loc with
  | reg i =>
    by_cases equal : i = index
    · subst i; simpa only [Function.update_self, afterWrites, ↓reduceIte] using pushed.symm
    · simp [Function.update_of_ne, afterWrites, equal, Ne.symm equal]
  | ram => simp [Function.update_of_ne, afterWrites]

private theorem ram_step (source target : SailState) {cell : RamCell} {prior post : BitVec 64}
    (read : ramWord64? source cell.baseAddr = some prior) (stored : ramWord64? target cell.baseAddr = some post) :
    InstructionAccessPlan.applyTouch? (afterWrites source target none none) (ramAccess cell prior post) =
      some (afterWrites source target none (some cell)) := by
  have same : afterWrites source target none none (.ram cell) = some prior := read
  simp only [InstructionAccessPlan.applyTouch?, ramAccess, same, ↓reduceIte, Option.some.injEq]
  funext loc
  cases loc with
  | reg => simp [Function.update_of_ne, afterWrites]
  | ram c =>
    by_cases equal : c = cell
    · subst c; simpa only [Function.update_self, afterWrites, locContent, ↓reduceIte] using stored.symm
    · simp [Function.update_of_ne, afterWrites, equal, Ne.symm equal]

private theorem runs_after {plan : InstructionAccessPlan} {touch : PlannedTouch} {initial middle final : LocationValues}
    (step : InstructionAccessPlan.applyTouch? initial touch = some middle) (tail : plan.RunsFrom middle final) :
    InstructionAccessPlan.RunsFrom (touch :: plan) initial final := by
  simpa only [InstructionAccessPlan.RunsFrom, InstructionAccessPlan.run_cons, step, Option.bind_some] using tail

private theorem runs_from_writes {source target : SailState} {plan : InstructionAccessPlan}
    {destination : Option (BitVec 5)} (memory : Option RamCell)
    (held : ∀ index, destination ≠ some index → target.get_reg? index = source.get_reg? index)
    (frame : ∀ cell, MemLoc.ram cell ∉ plan.map PlannedTouch.loc → locContent target (.ram cell) = locContent source (.ram cell))
    (touched : ∀ cell, MemLoc.ram cell ∈ plan.map PlannedTouch.loc ↔ memory = some cell)
    (runs : plan.RunsFrom (afterWrites source target none none) (afterWrites source target destination memory)) :
    plan.RunsFrom (locContent source) (locContent target) := by
  have finish : afterWrites source target destination memory = locContent target := by
    funext loc
    cases loc with
    | reg i =>
      by_cases same : destination = some i
      · simp [afterWrites, same, locContent]
      · simpa [afterWrites, same, locContent] using (held i same).symm
    | ram c =>
      by_cases same : memory = some c
      · simp [afterWrites, same]
      · simpa [afterWrites, same] using (frame c (fun mem => same ((touched c).mp mem))).symm
  rwa [after_no_writes, finish] at runs

/-- The canonical plan runs on the actual incoming location image. Read-back aliases preserve that
image until the destination role. The RAM and register writes match the actual outgoing image. -/
theorem instructionAccessPlan_runs {source target : SailState} {plan : InstructionAccessPlan} {decoded : instruction}
    (generated : instructionAccessPlan? decoded source target = some plan)
    (registers : ∀ index, instructionDestination? decoded ≠ some index → target.get_reg? index = source.get_reg? index)
    (ramFrame : ∀ cell, MemLoc.ram cell ∉ plan.map PlannedTouch.loc → locContent target (.ram cell) = locContent source (.ram cell)) :
    plan.RunsFrom (locContent source) (locContent target) := by
  have shape := byShape_of_extracted generated
  clear generated
  cases decoded <;> rename_i ops <;> cases ops <;>
    simp only [locContent, instructionPlanByShape?, cbaPlan?, baPlan?, aPlan?, baReadbackPlan?, loadPlan?, storePlan?,
      Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at shape
  all_goals
    obtain ⟨cert, made, rfl⟩ := shape
    repeat' obtain ⟨_, _, made⟩ := made
  all_goals
    dsimp only [CertifiedInstructionPlan.plan] at ramFrame ⊢
    dsimp only [instructionDestination?] at registers
    first
      | apply runs_from_writes none registers ramFrame
        case touched => intro c; solve | simp [registerReadback, registerDestination]
      | apply runs_from_writes (some _) registers ramFrame
        case touched => intro c; simp [ramAccess, registerReadback, registerDestination, eq_comm]; rfl
    repeat' first
      | apply runs_after (readback_step source target _ _ (by assumption))
      | apply runs_after (destination_step source target _ (by assumption) (by assumption))
      | apply runs_after (ram_step source target (by assumption) (by assumption))
    rfl

end SP1Clean.Semantics
