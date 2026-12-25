module

public import CleanArkLib.Table
public import ToClean.Air.SlotCheck
public import ToClean.Air.SlotStructure

/-! # Exact table constraints at verifier-chosen capacities

The verifier installs one prefix mask and one gated row equation per potential
row. The same flags determine the natural occurrence count and guard the
multiplicities in the formal channel polynomials. A vacant slot costs no
occurrence. An occupied row costs every one of its sites, including padding,
repeated messages and sites whose own weight vanishes.

The maxima of different tables need not be simultaneously attainable. Charging
every vacant slot to the field bound would lose completeness in that case.
-/

@[expose] public section

open Clean

namespace CleanArkLib.TableSystem.Slots
open Circuit Air.Flat Air.Flat.SlotEnsemble

variable {F : Type} [FiniteField F]

/-- Blocks at the same public positions read exactly the same flag and data
vectors, even if their components have different fixed providers. -/
theorem same_input (a b : Block F) (env : Environment F)
    (geometry : (a.offset, a.capacity, a.component.width) = (b.offset, b.capacity, b.component.width)) :
    (eval env a.input).1.toList = (eval env b.input).1.toList ∧
    (eval env a.input).2.toList.map Vector.toArray = (eval env b.input).2.toList.map Vector.toArray := by
  simp only [Block.input, Prod.mk.injEq] at geometry ⊢
  rw [geometry.1, geometry.2.1, geometry.2.2]
  exact ⟨rfl, rfl⟩

/-- Arithmetic tests for a binary prefix, including the empty vector. -/
def Mask (b : Block F) (cells : Array F) : Prop :=
  let flag (i : Fin b.capacity) := value cells b.input.1[i]
  (∀ i, flag i * (flag i - 1) = 0) ∧
    ∀ i : Fin (b.capacity - 1), flag ⟨i.val + 1, by omega⟩ * (1 - flag ⟨i.val, by omega⟩) = 0

private theorem mask_iff (b : Block F) (cells : Array F) :
    Mask b cells ↔ (Gadgets.PrefixMask.circuit b.capacity).Spec
      (eval (Environment.fromArray cells (.empty F)) b.input.1) := by
  let flags := eval (Environment.fromArray cells (.empty F)) b.input.1
  have atFlag (i : Fin b.capacity) : value cells b.input.1[i] = flags[i] := by
    rw [value_eq]
    exact ProvableType.Clean.getElem_eval_fields _ _ _ _
  simp only [Mask, atFlag]
  constructor
  · rintro ⟨binary, step⟩
    exact Gadgets.PrefixMask.of_constraints (fun i => flags[i])
      (fun i => IsBool.iff_mul_sub_one.mpr (binary i)) step
  · rintro ⟨k, _, occupied⟩
    change ∀ i : Fin b.capacity, flags[i] = if i.val < k then 1 else 0 at occupied
    constructor
    · intro i
      rw [occupied]
      split <;> simp
    · intro i
      rw [occupied, occupied]
      split <;> split <;> simp_all
      omega

/-- Every installed row has exactly the same gates, irrespective of occupancy. -/
def Gated (b : Block F) (cells : Array F) : Prop :=
  ∀ i : Fin b.capacity, ∀ e ∈ b.component.operations.constraints,
    value cells b.input.1[i] * value cells (RowConstraints.onRow b.input.2[i] e) = 0

/-- Check the gates against occupied rows even when their coefficients come
from another part of the opening. An invalid mask fails before row selection. -/
theorem gated_iff_checkRows (b : Block F) (cells : Array F) (es : List (Expression F)) :
    Mask b cells ∧ (∀ i : Fin b.capacity, ∀ e ∈ es,
      value cells b.input.1[i] * value cells (RowConstraints.onRow b.input.2[i] e) = 0) ↔
      b.checkRows (Environment.fromArray cells (.empty F)) es = true := by
  let env := Environment.fromArray cells (.empty F)
  rw [mask_iff, b.checkRows_iff]
  refine and_congr_right fun prefixMask => ?_
  have gate (i : Fin b.capacity) (e : Expression F) :
      value cells b.input.1[i] * value cells (RowConstraints.onRow b.input.2[i] e) =
        (eval env b.input.1)[i] *
          e.eval (Environment.fromArray ((eval env b.input.2)[i]).toArray (.empty F)) := by
    simp only [env, value_eq, RowConstraints.eval_onRow, Fin.getElem_fin, ProvableType.Clean.getElem_eval_fields, getElem_eval_vector]
  simp only [gate]
  constructor
  · intro valid r mem e he
    obtain ⟨i, flag, rfl⟩ := (b.mem_rows env r).mp mem
    simpa only [Fin.getElem_fin, flag, one_mul] using valid i e he
  · intro valid i e he
    obtain ⟨k, _, flags⟩ := prefixMask
    rw [flags i]
    split
    next active =>
      rw [one_mul]
      exact valid _ ((b.mem_rows env _).mpr
        ⟨i, by simpa only [Fin.getElem_fin, active, ↓reduceIte] using flags i, rfl⟩) e he
    next => exact zero_mul _

private theorem checked_iff (b : Block F) (cells : Array F) :
    Mask b cells ∧ Gated b cells ↔ b.Checked (Environment.fromArray cells (.empty F)) :=
  (gated_iff_checkRows b cells _).trans (b.checkRows_iff_checked _)

variable [ComputableRingChar F] {P : TypeMap} [ProvableType P]
variable (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)

/-- Count the flags as natural numbers. A field sum could wrap before the bound check. -/
def heights (cells : Array F) : List Nat :=
  (blocks ens caps).map fun b => TableSlots.height (eval (Environment.fromArray cells (.empty F)) b.input)

/-- The header, masks and row constraints have the same meaning when a
provider obtains its fixed columns from a shared opening. -/
def LocalWith (pub : P F) (cells : Vector F (width ens caps)) (fixed : Prop) : Prop :=
  LookupFree ens.tables ∧ (∀ n ∈ caps.toList, n ≤ UInt64.size) ∧
  header P (Environment.fromArray cells.toArray (.empty F)) = pub ∧
  (∀ b ∈ blocks ens caps, Mask b cells.toArray ∧ Gated b cells.toArray) ∧ fixed

/-- Check every local gate, fixed column, prefix mask and header entry. -/
def Local (pub : P F) (cells : Vector F (width ens caps)) : Prop :=
  LocalWith ens caps pub cells (∀ b ∈ blocks ens caps, ∀ e ∈ b.fixed, value cells.toArray e = 0)

/-- A verifier may install several public checks on a single shared assignment.
Positions distinguish different occurrences of the same component. -/
structure FixedCheck where
  /-- All physical positions sharing the same certificate. -/
  positions : List Nat
  /-- The joint check at these positions on the same opening and cells. -/
  valid : Prop

/-- All selected checks must pass. Every unselected position retains all of
its original equations. Overlapping selections cannot drop an obligation. -/
def ReplaceFixed (cells : Array F) (checks : List FixedCheck) : Prop :=
  (∀ check ∈ checks, check.valid) ∧
    ∀ i b, (blocks ens caps)[i]? = some b → (∀ check ∈ checks, i ∉ check.positions) →
      ∀ e ∈ b.fixed, value cells e = 0

/-- Each check must account for the native height and all fixed columns.
Its proof may use the prefix mask and the public bound of its own block. -/
def MatchesFixed (cells : Array F) (pos : Nat) (check : Prop) : Prop :=
  ∃ b, (blocks ens caps)[pos]? = some b ∧ ∀ _ : b.capacity ≤ UInt64.size,
    (Gadgets.PrefixMask.circuit b.capacity).Spec
      (eval (Environment.fromArray cells (.empty F)) b.input).1 →
    (check ↔ WitnessGeneration.Fits b.component (b.rows (Environment.fromArray cells (.empty F))))

/-- Check a provider on public offsets. The three arguments of the predicate
are the capacity, every mask bit and the full rectangular array of rows. -/
def Provider (layout : List (Block F)) (pos : Nat) (cells : Array F)
    (check : Nat → List F → List (Array F) → Prop) : Prop :=
  ∃ b, layout[pos]? = some b ∧
    let x := eval (Environment.fromArray cells (.empty F)) b.input
    check b.capacity x.1.toList (x.2.toList.map Vector.toArray)

omit [ComputableRingChar F] in
/-- A public provider sees the original cells even if the component stored
at this position in the reference assembly depends on private data. -/
theorem matches_provider (layout : List (Block F)) (pos : Nat) (cells : Array F)
    (check : Nat → List F → List (Array F) → Prop)
    (geometry : (layout.map fun b => (b.offset, b.capacity, b.component.width)) =
      ((blocks ens caps).map fun b => (b.offset, b.capacity, b.component.width)))
    (b : Block F) (found : (blocks ens caps)[pos]? = some b)
    (same : (Gadgets.PrefixMask.circuit b.capacity).Spec
        (eval (Environment.fromArray cells (.empty F)) b.input).1 →
      let env := Environment.fromArray cells (.empty F)
      let x := eval env b.input
      check b.capacity x.1.toList (x.2.toList.map Vector.toArray) ↔
        WitnessGeneration.Fits b.component (b.rows env)) :
    MatchesFixed ens caps cells pos (Provider layout pos cells check) := by
  have posEq := congrArg (fun xs => xs[pos]?) geometry
  simp only [List.getElem?_map, found, Option.map_some] at posEq
  obtain ⟨a, source, geom⟩ := Option.map_eq_some_iff.mp posEq
  have cap : a.capacity = b.capacity := congrArg (fun t => t.2.1) geom
  obtain ⟨bits, rows⟩ := same_input a b (Environment.fromArray cells (.empty F)) geom
  refine ⟨b, found, fun _ mask => ?_⟩
  simp only [Provider, source, Option.some.injEq, exists_eq_left', bits, rows, cap]
  exact same mask

/-- The common slot checks supply the prerequisites for opening any block. -/
def Masked (cells : Array F) : Prop :=
  ∀ b ∈ blocks ens caps, b.capacity ≤ UInt64.size ∧
    (Gadgets.PrefixMask.circuit b.capacity).Spec (eval (Environment.fromArray cells (.empty F)) b.input).1

/-- The original fixed equations at one physical registry position. -/
def FixedAt (cells : Array F) (i : Nat) : Prop :=
  ∀ b, (blocks ens caps)[i]? = some b → ∀ e ∈ b.fixed, value cells e = 0

/-- A shared certificate can replace several providers together, including
providers that individually cannot recover all its auxiliary columns. -/
def MatchesGroup (cells : Array F) (check : FixedCheck) : Prop :=
  Masked ens caps cells → (check.valid ↔ ∀ i ∈ check.positions, FixedAt ens caps cells i)

omit [ComputableRingChar F] in
theorem MatchesFixed.fixedAt {cells : Array F} {pos : Nat} {check : Prop}
    (same : MatchesFixed ens caps cells pos check) (masked : Masked ens caps cells) :
    check ↔ FixedAt ens caps cells pos := by
  obtain ⟨b, found, fits⟩ := same
  obtain ⟨cap, mask⟩ := masked b (List.mem_of_getElem? found)
  have eq : check ↔ ∀ e ∈ b.fixed, value cells e = 0 := by
    simp only [value_eq]
    exact (fits cap mask).trans (b.fixed_iff _ cap mask).symm
  simp only [FixedAt, found, Option.some.injEq, forall_eq', eq]

omit [ComputableRingChar F] in
theorem MatchesFixed.covers {cells : Array F} {pos : Nat} {check : Prop}
    (same : MatchesFixed ens caps cells pos check) :
    MatchesGroup ens caps cells ⟨[pos], check⟩ := by
  intro masked
  simpa using same.fixedAt ens caps masked

omit [ComputableRingChar F] in
/-- Restore fixed columns simultaneously, without rechecking the shared gates
or imposing an order on the replacements. -/
theorem replace_fixed_iff (pub : P F) (cells : Vector F (width ens caps))
    (checks : List FixedCheck) (same : ∀ check ∈ checks, MatchesGroup ens caps cells.toArray check) :
    LocalWith ens caps pub cells (ReplaceFixed ens caps cells.toArray checks) ↔
      Local ens caps pub cells := by
  refine and_congr_right fun _ => and_congr_right fun bound =>
    and_congr_right fun _ => and_congr_right fun gates => ?_
  have masked : Masked ens caps cells.toArray := by
    intro b mem
    refine ⟨bound b.capacity (blocks_capacities ens caps ▸ List.mem_map_of_mem mem), ?_⟩
    simpa only [circuit_norm] using (mask_iff b _).mp (gates b mem).1
  constructor
  · rintro ⟨valid, rest⟩ a ha
    obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp ha
    by_cases h : ∃ check ∈ checks, i ∈ check.positions
    · obtain ⟨check, hc, hit⟩ := h
      exact (same check hc masked).mp (valid check hc) i hit a atIndex
    · exact rest i a atIndex fun check hc pos => h ⟨check, hc, pos⟩
  · intro fixed
    refine ⟨?_, fun _ a hit _ => fixed a (List.mem_of_getElem? hit)⟩
    intro check hc
    exact (same check hc masked).mpr fun _ _ b found => fixed b (List.mem_of_getElem? found)

/-- There is one field assignment, shared by header, masks, fixed columns,
local polynomial tests, occurrence bounds and exact channel balance. -/
def Satisfies (pub : P F) (cells : Vector F (width ens caps)) : Prop :=
  Local ens caps pub cells ∧
  ens.interactionsFit .logUp (heights ens caps cells.toArray) ∧
  ∀ ch ∈ ens.channels, Balance ch (ledger ens caps) cells.toArray

/-- Only the public ensemble and capacities enter the index and layout. -/
def system (ens : Ensemble F P) : ConstraintSystem :=
  ConstraintSystem.ofRelation (Idx := Vector Nat ens.tables.length) (S := fun _ => P F)
    (W := fun caps => Vector F (width ens caps)) (Satisfies ens)

omit [ComputableRingChar F] in
private theorem heights_eq (cells : Array F)
    (valid : ∀ b ∈ blocks ens caps, b.Checked (Environment.fromArray cells (.empty F))) :
    heights ens caps cells = (rows ens caps (Environment.fromArray cells (.empty F))).map List.length := by
  let env := Environment.fromArray cells (.empty F)
  rw [heights, rows, List.map_map]
  apply List.map_congr_left
  intro b hb
  have mask := ((b.checked_iff env).mp (valid b hb)).1
  have prefixMask : (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input).1 := by
    simpa only [circuit_norm] using mask
  obtain ⟨k, room, flags⟩ := prefixMask
  change TableSlots.height (eval env b.input) = (b.rows env).length
  rw [b.rows_eq_opened env ⟨k, room, flags⟩, TableSlots.opened, TableSlots.height_eq _ room flags]
  simp [room]

/-- Validity at the exact occupied counts, without any field bound on vacant sites. -/
theorem satisfies_iff (free : LookupFree ens.tables) (bounded : ∀ n ∈ caps.toList, n ≤ UInt64.size)
    (pub : P F) (cells : Vector F (width ens caps)) :
    (system ens).satisfies caps pub () cells ↔
      header P (Environment.fromArray cells.toArray (.empty F)) = pub ∧ Accepts ens caps cells := by
  let env := Environment.fromArray cells.toArray (.empty F)
  change Satisfies ens caps pub cells ↔ _
  simp only [Satisfies, Local, LocalWith, and_assoc, and_iff_right free, and_iff_right bounded, checked_iff, balance_iff, value_eq, Accepts, channel?]
  apply and_congr_right
  intro _
  have bridge (checked : ∀ b ∈ blocks ens caps, b.Checked env) :=
    fixedTables_iff ens caps env bounded (fun b hb => by
      simpa only [circuit_norm] using ((b.checked_iff env).mp (checked b hb)).1)
  constructor
  · rintro ⟨checked, fixed, counts, balances⟩
    rw [heights_eq ens caps _ checked] at counts
    exact ⟨(bridge checked).mp fixed, counts, checked, balances⟩
  · rintro ⟨fixed, counts, checked, balances⟩
    rw [← heights_eq ens caps _ checked] at counts
    exact ⟨checked, (bridge checked).mpr fixed, counts, balances⟩

/-- Recover precisely the occupied rows, in order, from an arbitrary assignment. -/
theorem satisfies_iff_native (free : LookupFree ens.tables)
    (bounded : ∀ n ∈ caps.toList, n ≤ UInt64.size)
    (pub : P F) (cells : Vector F (width ens caps)) :
    let env := Environment.fromArray cells.toArray (.empty F)
    (system ens).satisfies caps pub () cells ↔
      header P env = pub ∧
      (∀ b ∈ blocks ens caps, (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1)) ∧
      ∃ w, WitnessGeneration.assembleCells? ens (header P env) (rows ens caps env) = some w ∧
        (EnsembleCheck.ofLookupFree free).checkWitness w = true := by
  intro env
  exact (satisfies_iff ens caps free bounded pub cells).trans (and_congr_right fun _ => accepts_iff ens free caps cells)

/-- Recover the complete LogUp statement, including the bound on the actual
occurrence counts. Acceptance already gives the public capacity bounds and
lookup-freedom. No compiler or completeness hypothesis enters this direction. -/
theorem statement_of_satisfies {pub : P F} {cells : Vector F (width ens caps)}
    (ok : (system ens).satisfies caps pub () cells) :
    ∃ heights, ens.Statement .logUp pub heights := by
  change Satisfies ens caps pub cells at ok
  obtain ⟨same, _, w, built, checked⟩ :=
    (satisfies_iff_native ens caps ok.1.1 ok.1.2.1 pub cells).mp ok
  have input := ((WitnessGeneration.assembleCells?_eq_some_iff ..).mp built).1.trans same
  obtain ⟨counts, rows, channels⟩ := (EnsembleCheck.checkWitness_iff ..).mp checked
  exact ⟨w.heights, counts, w, input, rfl, rows, channels⟩

/-- Packing any native witness preserves and reflects acceptance. -/
theorem packed_iff (free : LookupFree ens.tables)
    (bounded : ∀ n ∈ caps.toList, n ≤ UInt64.size)
    (w : EnsembleWitness ens) (fit : Fits w caps) (pub : P F) :
    (system ens).satisfies caps pub () ⟨assignment w caps, assignment_size w caps⟩ ↔
      w.publicInput = pub ∧ (EnsembleCheck.ofLookupFree free).checkWitness w = true := by
  rw [satisfies_iff ens caps free bounded, accepts_assignment_iff w free caps fit, (opens_assignment w caps fit).1]

/-- Executable evaluation uses the Clean ledger index and checks the claimed header. -/
def check (free : LookupFree ens.tables) (pub : P F) (cells : Vector F (width ens caps)) : Bool :=
  let env := Environment.fromArray cells.toArray (.empty F)
  (toElements (header P env) == toElements pub) && SlotEnsemble.check ens caps free cells

theorem check_iff (free : LookupFree ens.tables) (bounded : ∀ n ∈ caps.toList, n ≤ UInt64.size)
    (pub : P F) (cells : Vector F (width ens caps)) :
    check ens caps free pub cells = true ↔ (system ens).satisfies caps pub () cells := by
  rw [satisfies_iff ens caps free bounded]
  simp only [check, Bool.and_eq_true, beq_iff_eq, ProvableType.toElements_inj_iff, SlotEnsemble.check_iff]

end CleanArkLib.TableSystem.Slots
