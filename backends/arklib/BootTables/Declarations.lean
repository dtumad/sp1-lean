module

public import CleanArkLib.Slots
import SP1Clean.Export.BootControlRows
public import SP1Clean.Export.BootSlotProjection
import SP1Clean.Proofs.Chips.CoreSyscallChip.Bridge

/-! # Public commitment declarations at the physical ECALL slots

The full-code guard on the installed ECALL producer already checks canonical
limbs and the eight supported codes. Consequently the low limb alone identifies
each commitment call on a real row. Neither a second code lookup nor an event
tape is needed. The packed verifier tests a product at fixed public offsets.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables
open Air.Flat Circuit Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads (callsOfRows)
open NativeShard.SpatialReads.Payload
open CleanArkLib.TableSystem

attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

private theorem publication (family : WriteProbe.HostSources.Family) (env : Environment SP1Field)
    (ok : (WriteProbe.HostSources.component family).operations.ConstraintsHold env) :
    (WriteProbe.HostSources.original family).operations.ConstraintsHold env := by
  let comp := WriteProbe.HostSources.original (p := SP1Prime) family
  have unchanged (silent : ∀ msg data, (WriteProbe.readbackChannel (p := SP1Prime)).Guarantees msg data)
      (sites : List (Receipt.Projection SP1Field comp.Input WriteProbe.Readback))
      (checked : ((Receipt.many comp.circuit WriteProbe.readbackChannel silent sites).instantiate.operations 0).ConstraintsHold env) :
      comp.operations.ConstraintsHold env := by
    rw [Operations.ConstraintsHold, Receipt.many_constraints, Receipt.many_lookups] at checked
    exact checked
  exact unchanged (fun _ _ => trivial) _ ok

private theorem profile (env : Environment SP1Field)
    (ok : (BootControlRows.component .ecall).operations.ConstraintsHold env) :
    SyscallCodeGuard.Spec ⟨(HostCallLedger.input env).op_a_memory.prev_value,
      (HostCallLedger.input env).is_real⟩ := by
  have original : HostCallLedger.producer.operations.ConstraintsHold env := publication .ecall env ok
  have core := HostCallChip.instruction_of_constraints (varFromOffset SyscallInstrsChip.Inputs 0)
    (size SyscallInstrsChip.Inputs) env ((Component.constraintsHold_iff env).mp original)
  simpa only [eval_varFromOffset_valueFromOffset, HostCallLedger.input] using
    CoreSyscallChip.profile_of_constraints _ _ env core

private def row (r : Array SP1Field) := HostCallLedger.input (Environment.fromArray r (.empty SP1Field))

/-- Presence is read at the instruction, before the host dispatch. -/
def Declares (cells : List (Array SP1Field)) (code : BitVec 64) : Prop :=
  ∃ r ∈ cells, (row r).is_real = 1 ∧ (row r).op_a_memory.prev_value[0] = (code.toNat : SP1Field)

/-- Both public flags report actual declaration presence, including absence. -/
@[expose] def Flags (c : BootClaim) (cells : List (Array SP1Field)) : Prop :=
  (Declares cells SyscallKind.commit.code ↔ c.commitments.commit = true) ∧
  (Declares cells SyscallKind.commitDeferred.code ↔ c.commitments.commitDeferred = true)

private theorem low_word (w : Word SP1Field) (limbs : w.isU64)
    (supported : SyscallKind.Supported w.toBitVec64) :
    w[0].val = w.toBitVec64.toNat := by
  have small : w.toBitVec64.toNat < 65536 := by
    obtain ⟨kind, eq⟩ := supported
    rw [← eq]
    cases kind <;> decide
  rw [Word.toBitVec64_toNat limbs, Word.toNat_def] at small ⊢
  omega

private theorem declares_iff (cells : List (Array SP1Field)) (code : BitVec 64)
    (small : code.toNat < SP1Prime)
    (valid : ∀ r ∈ cells, SyscallCodeGuard.Spec ⟨(row r).op_a_memory.prev_value, (row r).is_real⟩) :
    Declares cells code ↔ (callsOfRows cells).any (·.rawCode == code) = true := by
  have port (r : Array SP1Field) (hr : r ∈ cells) (active : (row r).is_real = 1) :
      (row r).op_a_memory.prev_value[0] = (code.toNat : SP1Field) ↔ (syscallEventOfRow (row r)).rawCode = code := by
    obtain ⟨limbs, supported⟩ := (valid r hr).2 active
    rw [← (ZMod.val_injective SP1Prime).eq_iff, ZMod.val_natCast_of_lt small, low_word _ limbs supported,
      ← BitVec.toNat_inj]
    rfl
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, active, hit⟩
    refine ⟨syscallEventOfRow (row r), ?_, beq_iff_eq.mpr ((port r hr active).mp hit)⟩
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, decide_eq_true active⟩, rfl⟩
  · rintro ⟨e, he, codeEq⟩
    obtain ⟨a, used, rfl⟩ := List.mem_map.mp he
    obtain ⟨used, active⟩ := List.mem_filter.mp used
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp used
    have real := of_decide_eq_true active
    exact ⟨r, hr, real, (port r hr real).mpr (beq_iff_eq.mp codeEq)⟩

/-- Only the installed row constraints are needed to decode both public flags. -/
theorem flags_of_constraints (c : BootClaim) (hs : List Bytes) (o : BootClaim.TargetOpening)
    (w : EnsembleWitness (assembly (context c hs (o.snapshot c)))) (valid : w.Constraints) :
    let cells := (w.tables[ecallPosition]'(by rw [← w.same_length, table_count]; decide)).table
    Flags c cells ↔ c.observesCalls (o.snapshot c).host (callsOfRows cells) = true := by
  intro cells
  let slot := BootControlRows.slot (context c hs (o.snapshot c)) .ecall
  have good (r : Array SP1Field) (hr : r ∈ cells) :
      SyscallCodeGuard.Spec ⟨(row r).op_a_memory.prev_value, (row r).is_real⟩ := by
    have holds := slot.table_constraints w valid r hr
    rw [slot.table_component w] at holds
    have same : row r = HostCallLedger.input ((slot.table w).environment r) := by
      apply ProvableType.valueFromOffset_congr
      intro i _
      rfl
    rw [same]
    exact profile _ holds
  rw [Flags, declares_iff cells _ (by decide) good, declares_iff cells _ (by decide) good]
  simp only [BootClaim.observesCalls, BootClaim.TargetOpening.snapshot, Bool.and_eq_true, beq_iff_eq,
    true_and, eq_self]
  exact and_congr Bool.eq_iff_iff.symm Bool.eq_iff_iff.symm

namespace Declarations
open SlotEnsemble

private def ecall := varFromOffset (F := SP1Field) SyscallInstrsChip.Inputs 0

/-- Each cubic factor is one on a vacancy or a padding row and is the
difference of two canonical codes otherwise. The public capacity fixes the
number of factors. A repeated call still yields zero, even in finite characteristic. -/
noncomputable def product (b : Block SP1Field) (cells : Array SP1Field) (code : BitVec 64) : SP1Field :=
  ∏ i : Fin b.capacity,
    let active := value cells b.input.1[i] * value cells (RowConstraints.onRow b.input.2[i] ecall.is_real)
    let low := value cells (RowConstraints.onRow b.input.2[i] ecall.op_a_memory.prev_value[0])
    1 - active + active * (low - (code.toNat : SP1Field))

private theorem readings (r : Array SP1Field) :
    let env := Environment.fromArray r (.empty SP1Field)
    ecall.is_real.eval env = (row r).is_real ∧
      (eval env ecall.op_a_memory.prev_value)[0] = (row r).op_a_memory.prev_value[0] := by
  rw [row, HostCallLedger.input, ← eval_varFromOffset_valueFromOffset]
  have get (env : Environment SP1Field) (input : Var SyscallInstrsChip.Inputs SP1Field) :
      input.is_real.eval env = (eval env input).is_real ∧
      (eval env input.op_a_memory.prev_value)[0] = (eval env input).op_a_memory.prev_value[0] := by
    have memory (m : Circuits.Types.RegisterAccessCols (Expression SP1Field)) :
        (ProvableStruct.Clean.eval env m).prev_value = Eval.eval env m.prev_value := by
      cases m
      simp only [circuit_norm]
    cases input
    simp only [circuit_norm, memory]
  exact get _ ecall

private theorem factor_iff (m t x y : SP1Field) (mask : m = 0 ∨ m = 1)
    (real : m = 1 → t = 0 ∨ t = 1) :
    1 - m * t + m * t * (x - y) = 0 ↔ m = 1 ∧ t = 1 ∧ x = y := by
  rcases mask with rfl | rfl
  · simp
  · rcases real rfl with rfl | rfl <;> simp [sub_eq_zero]

private theorem product_iff (b : Block SP1Field) (cells : Array SP1Field) (code : BitVec 64)
    (reg : b.component = BootControlRows.component .ecall)
    (free : b.component.operations.lookups = [])
    (checked : b.Checked (Environment.fromArray cells (.empty SP1Field))) :
    product b cells code = 0 ↔ Declares (b.rows (Environment.fromArray cells (.empty SP1Field))) code := by
  let env := Environment.fromArray cells (.empty SP1Field)
  obtain ⟨⟨k, _, mask⟩, valid⟩ := (b.checked_iff env).mp checked
  let entry (i : Fin b.capacity) := ((eval env b.input.2)[i.val]).toArray
  have gate (i : Fin b.capacity) : (eval env b.input.1)[i.val] = 0 ∨ (eval env b.input.1)[i.val] = 1 := by
    have atSlot : (eval env b.input.1)[i.val] = if i.val < k then 1 else 0 := mask i
    rw [atSlot]
    split <;> simp
  have binary (i : Fin b.capacity) (live : (eval env b.input.1)[i.val] = 1) :
      (row (entry i)).is_real = 0 ∨ (row (entry i)).is_real = 1 := by
    have mem := (b.mem_rows env (entry i)).mpr ⟨i, live, rfl⟩
    have ok : b.component.operations.ConstraintsHold (Environment.fromArray (entry i) (.empty SP1Field)) :=
      ⟨valid _ mem, by simp [free]⟩
    rw [reg] at ok
    exact (profile _ ok).1
  have hit (i : Fin b.capacity) :
      let active := value cells b.input.1[i] * value cells (RowConstraints.onRow b.input.2[i] ecall.is_real)
      let low := value cells (RowConstraints.onRow b.input.2[i] ecall.op_a_memory.prev_value[0])
      1 - active + active * (low - (code.toNat : SP1Field)) = 0 ↔
        (eval env b.input.1)[i.val] = 1 ∧ (row (entry i)).is_real = 1 ∧
        (row (entry i)).op_a_memory.prev_value[0] = (code.toNat : SP1Field) := by
    simp only [value_eq, RowConstraints.eval_onRow, Fin.getElem_fin,
      ProvableType.Clean.getElem_eval_fields, getElem_eval_vector]
    rw [(readings (entry i)).1, (readings (entry i)).2]
    exact factor_iff _ _ _ _ (gate i) (binary i)
  simp only [product, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, hit]
  constructor
  · rintro ⟨i, live, real, codeEq⟩
    exact ⟨_, (b.mem_rows env _).mpr ⟨i, live, rfl⟩, real, codeEq⟩
  · rintro ⟨r, inside, real, codeEq⟩
    obtain ⟨i, live, rfl⟩ := (b.mem_rows env r).mp inside
    exact ⟨i, live, real, codeEq⟩

/-- The ECALL block, including the offset of its mask in the common input. -/
@[expose] def block? (ctx : InstalledAssembly.Context) (caps : Vector Nat 130) :=
  (blocks (assembly ctx) (capacities ctx caps))[ecallPosition]?

private theorem registered (ctx : InstalledAssembly.Context) (caps : Vector Nat 130) :
    ∃ b, block? ctx caps = some b ∧ b.component = BootControlRows.component .ecall := by
  let slot := BootControlRows.slot ctx .ecall
  have found : (assembly ctx).tables[ecallPosition]? = some (BootControlRows.component .ecall) :=
    (List.getElem?_eq_getElem slot.index.isLt).trans (congrArg some slot.component_eq)
  rw [← blocks_components _ (capacities ctx caps), List.getElem?_map] at found
  exact Option.map_eq_some_iff.mp found

/-- The ECALL component itself, including the installed readback ports,
is identical at every opening of the same claim. -/
theorem block_eq (ctx other : InstalledAssembly.Context) (caps : Vector Nat 130)
    (events : ctx.limits.events = other.limits.events) :
    block? ctx caps = block? other caps := by
  obtain ⟨⟨c, n, i⟩, a, ha⟩ := registered ctx caps
  obtain ⟨⟨d, m, j⟩, b, hb⟩ := registered other caps
  have same := congrArg (fun xs => xs[ecallPosition]?) (slot_geometry_eq ctx other caps events)
  unfold block? at a b
  simp only [List.getElem?_map, a, b, Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
  have comp : c = d := ha.trans hb.symm
  rw [block?, block?, a, b, comp, same.1, same.2.1]

/-- The public declaration bit selects one of two equations. Absence
requires an inverse of the product in the same field. -/
@[expose] def declared (flag : Bool) (x : SP1Field) : Prop :=
  if flag then x = 0 else ∃ y, x * y = 1

theorem declared_iff (flag : Bool) (x : SP1Field) : declared flag x ↔ (x = 0 ↔ flag = true) := by
  cases flag
  · simp only [declared, Bool.false_eq_true, ↓reduceIte, iff_false]
    constructor
    · rintro ⟨y, h⟩ rfl
      simp at h
    · exact fun h => ⟨x⁻¹, mul_inv_cancel₀ h⟩
  · simp [declared]

/-- A public ECALL block and two factored polynomial zero tests.
The assignment supplies only the values of the common field vector. -/
@[expose] def Installed (c : BootClaim) (caps : Vector Nat 130) (cells : Array SP1Field) : Prop :=
  ∃ b, block? (context c [] (c.boot [])) caps = some b ∧
    declared c.commitments.commit (product b cells SyscallKind.commit.code) ∧
    declared c.commitments.commitDeferred (product b cells SyscallKind.commitDeferred.code)

/-- Zero-testing the product needs just one vanishing factor. Evaluate the
original Clean expressions directly, with the same zero extension as the table. -/
private def present (b : Block SP1Field) (cells : Array SP1Field) (code : BitVec 64) : Bool :=
  let input := b.input
  let read := Expression.eval (Environment.fromArray cells (.empty SP1Field))
  (List.finRange b.capacity).any fun i =>
    let active := read input.1[i] * read (RowConstraints.onRow input.2[i] ecall.is_real)
    let low := read (RowConstraints.onRow input.2[i] ecall.op_a_memory.prev_value[0])
    decide (1 - active + active * (low - (code.toNat : SP1Field)) = 0)

private theorem present_iff (b : Block SP1Field) (cells : Array SP1Field) (code : BitVec 64) :
    present b cells code = true ↔ product b cells code = 0 := by
  simp [present, product, Finset.prod_eq_zero_iff, value_eq]

/-- The public layout determines where both commitment flags are read. -/
def check (c : BootClaim) (caps : Vector Nat 130) (cells : Array SP1Field) : Bool :=
  match block? (context c [] (c.boot [])) caps with
  | none => false
  | some b =>
    present b cells SyscallKind.commit.code == c.commitments.commit &&
    present b cells SyscallKind.commitDeferred.code == c.commitments.commitDeferred

theorem check_iff (c : BootClaim) (caps : Vector Nat 130) (cells : Array SP1Field) :
    check c caps cells = true ↔ Installed c caps cells := by
  simp only [Installed, check, declared_iff, ← present_iff]
  cases block? (context c [] (c.boot [])) caps <;> simp

private theorem installed_at (c : BootClaim) (caps : Vector Nat 130) (ens : Ensemble SP1Field SP1PublicIO)
    (hs : Vector Nat ens.tables.length) (pub : SP1PublicIO SP1Field) (xs : Vector SP1Field (width ens hs))
    (b : Block SP1Field) (publicBlock : block? (context c [] (c.boot [])) caps = some b)
    (found : (blocks ens hs)[ecallPosition]? = some b)
    (reg : b.component = BootControlRows.component .ecall)
    (sat : Slots.Satisfies ens hs pub xs) :
    let env := Environment.fromArray xs.toArray (.empty SP1Field)
    Installed c caps xs.toArray ↔
      ∃ calls, (rows ens hs env)[ecallPosition]? = some calls ∧ Flags c calls := by
  intro env
  have mem := List.mem_of_getElem? found
  have ok := ((Slots.satisfies_iff ens hs sat.1.1 sat.1.2.1 pub xs).mp sat).2.2.2.1 b mem
  have free := sat.1.1 b.component (by rw [← blocks_components ens hs]; exact List.mem_map_of_mem mem)
  have actual : (rows ens hs env)[ecallPosition]? = some (b.rows env) := by
    rw [rows, List.getElem?_map, found]
    rfl
  simp only [Installed, declared_iff, publicBlock, actual, Option.some.injEq, exists_eq_left', Flags]
  exact and_congr
    (iff_congr (product_iff b xs.toArray _ reg free ok) Iff.rfl)
    (iff_congr (product_iff b xs.toArray _ reg free ok) Iff.rfl)

/-- On any locally checked assignment the publicly installed products give exactly
the two declarations observed in the occupied physical rows of the private context. -/
theorem installed_iff (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events) (xs : SlotInput ctx caps SP1Field)
    (holds : Slots.Satisfies (assembly ctx) (capacities ctx caps) ctx.header xs) :
    let env := Environment.fromArray xs.toArray (.empty SP1Field)
    Installed c caps xs.toArray ↔
      ∃ calls, (rows (assembly ctx) (capacities ctx caps) env)[ecallPosition]? = some calls ∧ Flags c calls := by
  obtain ⟨b, found, reg⟩ := registered ctx caps
  have publicBlock := (block_eq (context c [] (c.boot [])) ctx caps events).trans found
  exact installed_at c caps _ _ _ xs b publicBlock found reg holds

end Declarations
end SP1Clean.Export.BootTables
