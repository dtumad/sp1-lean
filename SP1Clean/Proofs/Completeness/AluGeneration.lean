module

public import ToClean.Air.TableBuild
public import SP1Clean.Semantics.Execution.SailStep
public import SP1Clean.Proofs.Completeness.InstructionEventOperands
public import SP1Clean.Proofs.Chips.AddChip.Complete
public import SP1Clean.Proofs.Chips.SubChip.Complete

/-! # ADD and SUB tables from a prefix of readable Sail states

This local row result allows an arbitrary decoder and any prime above the adapter bound. A
readable state contributes one row even if the subsequent Sail step fails. Consequently the
length bound counts observations, and the decoder need not justify the opcode against ROM.

We use the ordinary instruction compiler's R-type packing and the field-free access plan's
timestamp ordering. Only the input values and their previous accesses matter here. Proving
actual instruction retirement, refreshes, global channel balance and program agreement
requires the complete execution compiler.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.AluPrefix

open Semantics InstructionEvent Sail LeanRV64D LeanRV64D.Functions
open Air.Flat (Table)

/-- The caller supplies a payload opcode and the three register indices to read. -/
structure Decoded where
  /-- Payload carried unchanged by the R-type adapter. -/
  opcode : ℕ
  /-- Destination register. -/
  rd : BitVec 5
  /-- First source register, read in slot B. -/
  rs1 : BitVec 5
  /-- Second source register, read in slot C. -/
  rs2 : BitVec 5

/-- All three words, including the prior value of the destination, come from the pre-state. -/
structure Read where
  /-- Register indices and opcode returned by the supplied decoder. -/
  decoded : Decoded
  /-- Program counter at the observation. -/
  pc : ℕ
  /-- Value read from the first source. -/
  b : BitVec 64
  /-- Value read from the second source. -/
  c : BitVec 64
  /-- Previous value of the destination. -/
  prior : BitVec 64

namespace Read

/-- Route writes to x0 separately, and stay inside the 48-bit address space. -/
@[expose] def Valid (r : Read) : Prop := r.pc < 2 ^ 48 ∧ r.decoded.rd ≠ 0

/-- Read-only projection used for timestamping. No destination post-state is claimed. -/
private def plan (r : Read) : InstructionAccessPlan :=
  [⟨.opC, .reg r.decoded.rs2, r.c, r.c⟩,
   ⟨.opB, .reg r.decoded.rs1, r.b, r.b⟩,
   ⟨.opA, .reg r.decoded.rd, r.prior, r.prior⟩]

/-- Stamp in access order so aliased sources and destinations see the preceding access. -/
def stamp (r : Read) (f : AccessFrontier) (clk : ℕ) : RTypeEvent × AccessFrontier :=
  let s := stampPlan f clk r.plan
  have len : s.1.length = 3 := by simp [s, plan]
  (rTypeEventOf (r.decoded.rs2, r.decoded.rs1, r.decoded.rd)
    s.1[0] s.1[1] s.1[2] clk r.pc r.decoded.opcode, s.2)

/-- There is no RAM role. The incoming timestamps need only precede C, at `clk + 2`. -/
theorem stamp_wellFormed {r : Read} {f : AccessFrontier} {clk : ℕ}
    (valid : r.Valid) (bounded : f.BoundedAt (clk + 1)) (phase : clk % ordinaryClkInc = 1) :
    (r.stamp f clk).1.WellFormed := by
  have before : f.BeforePlan clk r.plan := by
    intro t member
    have lt := bounded t.loc
    have offset : 2 ≤ t.slot.recordOffset := by
      simp [plan] at member
      rcases member with rfl | rfl | rfl <;> simp
    unfold PlannedTouch.recordTime
    omega
  have ordered := stampPlan_previous_lt_of_before before (by simp [plan])
  have rd : r.decoded.rd.toNat ≠ 0 := fun zero =>
    valid.2 (BitVec.eq_of_toNat_eq (by rw [zero]; rfl))
  unfold stamp
  refine rTypeEventOf_wellFormed phase valid.1 ?_ ?_ ?_ ?_ ?_
  · exact rd
  · rfl
  · rfl
  · rfl
  · exact ordered

end Read

/-- Emit one event and advance the canonical frontier for each observed register triple. -/
def events (f : AccessFrontier) (clk : ℕ) : List Read → List RTypeEvent
  | [] => []
  | r :: rest =>
      let result := r.stamp f clk
      result.1 :: events result.2 (clk + ordinaryClkInc) rest

/-- Every input read contributes exactly one active row. -/
@[simp] theorem events_length (f : AccessFrontier) (clk : ℕ) (rs : List Read) :
    (events f clk rs).length = rs.length := by
  induction rs generalizing f clk with
  | nil => rfl
  | cons r rest ih => simp [events, ih]

/-- Arbitrary valid reads may start at any phase-one clock and any frontier preceding C. -/
theorem events_wellFormed {rs : List Read} {f : AccessFrontier} {clk : ℕ}
    (bounded : f.BoundedAt (clk + 1)) (phase : clk % ordinaryClkInc = 1)
    (valid : ∀ r ∈ rs, r.Valid) : ∀ e ∈ events f clk rs, e.WellFormed := by
  induction rs generalizing f clk with
  | nil => simp [events]
  | cons r rest ih =>
    intro e member
    rw [events, List.mem_cons] at member
    rcases member with rfl | member
    · exact Read.stamp_wellFormed (valid r List.mem_cons_self) bounded phase
    · have next : (r.stamp f clk).2.BoundedAt (clk + ordinaryClkInc + 1) := by
        change (stampPlan f clk r.plan).2.BoundedAt _
        rw [stampPlan_frontier]
        have later : f.BoundedAt (clk + ordinaryClkInc) := bounded.mono (by unfold ordinaryClkInc; omega)
        exact (advancePlan_bounded_next r.plan later).mono (by omega)
      exact ih next (by simpa only [Nat.add_mod_right] using phase)
        (fun t ht => valid t (List.mem_cons_of_mem _ ht)) e member

/-- At genesis, `add x1, x1, x1` reads x1 at times 3 and 4 before the write at 5. -/
theorem aliasing_witness :
    let r : Read := ⟨⟨0, 1, 1, 1⟩, 65536, 0, 0, 0⟩
    let e := (r.stamp AccessFrontier.initial 1).1
    events AccessFrontier.initial 1 [r] = [e] ∧ e.WellFormed ∧
      e.prevTsC = 0 ∧ e.prevTsB = 3 ∧ e.prevTsA = 4 := by
  refine ⟨rfl, Read.stamp_wellFormed (clk := 1) ?_ (AccessFrontier.initial_boundedAt_one.mono (by decide)) ?_,
    rfl, rfl, rfl⟩
  · exact ⟨by decide, by decide⟩
  · decide

/-- Read the PC and all operands before attempting to advance Sail. -/
def readOperands? (s : SailState) (d : Decoded) : Option Read :=
  match s.regs.get? Register.PC, s.get_reg? d.rs1, s.get_reg? d.rs2, s.get_reg? d.rd with
  | some pc, some b, some c, some prior => some ⟨d, pc.toNat, b, c, prior⟩
  | _, _, _, _ => none

/-- Missing state is the only reason a decoded read can fail. -/
theorem readOperands?_isSome (s : SailState) (d : Decoded) :
    (readOperands? s d).isSome ↔ (s.regs.get? Register.PC).isSome ∧
      (s.get_reg? d.rs1).isSome ∧ (s.get_reg? d.rs2).isSome ∧ (s.get_reg? d.rd).isSome := by
  unfold readOperands?
  cases s.regs.get? Register.PC <;> cases s.get_reg? d.rs1 <;>
    cases s.get_reg? d.rs2 <;> cases s.get_reg? d.rd <;> simp

/-- The word widths follow from Sail's register type. Only the PC and routing need bounds. -/
theorem readOperands?_valid {s : SailState} {d : Decoded} {r : Read}
    (read : readOperands? s d = some r)
    (pc : ∀ v, s.regs.get? Register.PC = some v → v.toNat < 2 ^ 48) (rd : d.rd ≠ 0) :
    r.Valid := by
  unfold readOperands? at read
  split at read
  · rename_i value b c prior got _ _ _
    cases read
    exact ⟨pc value got, rd⟩
  · contradiction

/-- Reading x0 requires no entry in Sail's register map. -/
theorem get_reg?_zero (s : SailState) : s.get_reg? 0 = some 0 := by
  simp [SailState.get_reg?]

/-- Stop at the first failed decode, read or step. A failed step retains its pre-state read. -/
noncomputable def reads (decode : SailState → Option Decoded) : SailState → ℕ → List Read
  | _, 0 => []
  | s, n + 1 =>
      match decode s >>= readOperands? s with
      | none => []
      | some r => r :: match Machine.stepOnce s with
        | none => []
        | some next => reads decode next n

/-- The last observation does not certify successful retirement. -/
theorem reads_of_step_failure {decode : SailState → Option Decoded} {s : SailState}
    {d : Decoded} {r : Read} (decoded : decode s = some d) (read : readOperands? s d = some r)
    (failed : Machine.stepOnce s = none) (n : ℕ) : reads decode s (n + 1) = [r] := by
  simp [reads, decoded, read, failed]

/-- Each observation consumes one unit of fuel, even at a failed step. -/
theorem reads_length_le (decode : SailState → Option Decoded) (s : SailState) (n : ℕ) :
    (reads decode s n).length ≤ n := by
  induction n generalizing s with
  | zero => simp [reads]
  | succ n ih =>
    rw [reads]
    split
    · simp
    · split
      · simp
      · rename_i next _
        simpa using Nat.succ_le_succ (ih next)

variable {decode : SailState → Option Decoded} {P : SailState → Prop}
  (pc : ∀ s, P s → ∀ v, s.regs.get? Register.PC = some v → v.toNat < 2 ^ 48)
  (pres : ∀ s s', P s → Machine.stepOnce s = some s' → P s')
  (rd : ∀ s d, decode s = some d → d.rd ≠ 0)

include pc pres rd in
/-- A preserved PC bound and nonzero destination suffice for every observed read. -/
theorem reads_valid (s : SailState) (n : ℕ) (start : P s) : ∀ r ∈ reads decode s n, r.Valid := by
  induction n generalizing s with
  | zero => simp [reads]
  | succ n ih =>
    intro r member
    rw [reads] at member
    split at member
    · simp at member
    · rename_i row found
      rcases List.mem_cons.mp member with rfl | member
      · obtain ⟨d, decoded, read⟩ := Option.bind_eq_some_iff.mp found
        exact readOperands?_valid read (pc s start) (rd s d decoded)
      · split at member
        · simp at member
        · rename_i next step
          exact ih next (pres s next start step) r member

/-- Active events from the phase-one genesis frontier. -/
noncomputable def rows (decode : SailState → Option Decoded) (s : SailState) (n : ℕ) : List RTypeEvent :=
  events AccessFrontier.initial 1 (reads decode s n)

/-- The number of active rows is at most the fuel supplied to the observer. -/
theorem rows_length_le (decode : SailState → Option Decoded) (s : SailState) (n : ℕ) :
    (rows decode s n).length ≤ n := by
  simpa only [rows, events_length] using reads_length_le decode s n

include pc pres rd in
/-- These events meet the input contract used by both R-type table constructors. -/
theorem rows_wellFormed (s : SailState) (n : ℕ) (start : P s) : ∀ e ∈ rows decode s n, e.WellFormed :=
  events_wellFormed (clk := 1) (AccessFrontier.initial_boundedAt_one.mono (by decide)) (by decide)
    (reads_valid pc pres rd s n start)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

include pc pres rd in
/-- The ADD table meets its constraints and channel guarantees under the supplied table data. -/
theorem addTable (s : SailState) (n : ℕ) (start : P s) (padding : ℕ)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : ((AddChip.compiler (p := p)).inputs (rows decode s n) padding).length ≤ UInt64.size)
    (consistent : data.tables (AddChip.circuit (p := p)).name (size AddChip.Inputs) =
      (((AddChip.compiler (p := p)).inputs (rows decode s n) padding).map toElements).toArray) :
    let table := Table.build (AddChip.component (p := p)) ((AddChip.compiler (p := p)).inputs (rows decode s n) padding)
      data hint bounded (by trivial) consistent
    table.Constraints ∧ table.Guarantees := by
  have valid := rows_wellFormed pc pres rd s n start
  exact Table.build_valid AddChip.component _ data hint bounded _ consistent
    ((AddChip.compiler (p := p)).inputs_valid valid data hint)

include pc pres rd in
/-- The SUB table accepts the same observations under its own exact capacity and data checks. -/
theorem subTable (s : SailState) (n : ℕ) (start : P s) (padding : ℕ)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (bounded : ((SubChip.compiler (p := p)).inputs (rows decode s n) padding).length ≤ UInt64.size)
    (consistent : data.tables (SubChip.circuit (p := p)).name (size SubChip.Inputs) =
      (((SubChip.compiler (p := p)).inputs (rows decode s n) padding).map toElements).toArray) :
    let table := Table.build (SubChip.component (p := p)) ((SubChip.compiler (p := p)).inputs (rows decode s n) padding)
      data hint bounded (by trivial) consistent
    table.Constraints ∧ table.Guarantees := by
  have valid := rows_wellFormed pc pres rd s n start
  exact Table.build_valid SubChip.component _ data hint bounded _ consistent
    ((SubChip.compiler (p := p)).inputs_valid valid data hint)

end SP1Clean.TraceGen.AluPrefix
