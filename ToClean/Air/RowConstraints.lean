module

public import ToClean.Air.FiniteMembership
public import ToClean.Air.EnsembleCheck
public import ToClean.Air.Footprint
public import ToClean.Air.LogUpCircuit

/-! # Arithmetic assertions for physical Clean rows

Clean checks row expressions and raw lookups in a physical table environment.
Rebinding those expressions to a vector of circuit inputs makes the row portable
to a larger arithmetic circuit. The same cells determine every query. Combined with
the complete occurrence ledger, these assertions characterize the native ensemble
checker. This layer consumes typed rows. FixedCellConstraints and PhysicalAssignment establish
the corresponding facts for untyped submissions.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.RowConstraints
open Circuit
variable {F : Type} [FiniteField F] [DecidableEq F]

/-- Substitute the physical row cells into a Clean expression, using the same zero
extension as the table environment. -/
def onRow {width : Nat} (row : Vector (Expression F) width) : Expression F → Expression F
  | .var v => row[v.index]?.getD 0
  | .const c => .const c
  | .mul a b => .mul (onRow row a) (onRow row b)
  | .add a b => .add (onRow row a) (onRow row b)

omit [DecidableEq F] in
/-- Evaluation after substitution reads exactly the original physical assignment. -/
theorem eval_onRow {width : Nat} (row : Var (fields width) F) (env : Environment F)
    (e : Expression F) :
    (onRow row e).eval env = e.eval (.fromArray (eval env row).toArray (.empty F)) := by
  induction e with
  | var v =>
    by_cases h : v.index < width
    · simp [onRow, h, circuit_norm, Vector.getElem_toArray]
    · simp [onRow, h, circuit_norm]
  | const => rfl
  | add _ _ a b | mul _ _ a b => simp only [onRow, Expression.eval, a, b]

/-- Check the actual assertion expressions of one row. -/
def assertions (width : Nat) (es : List (Expression F)) : FormalAssertion F (fields width) where
  main row := Circuit.forEach (Vector.ofFn fun i : Fin es.length => onRow row es[i]) assertZero
  Spec row := ∀ e ∈ es, e.eval (.fromArray row.toArray (.empty F)) = 0
  soundness := by
    circuit_proof_start
    intro e mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    simpa only [eval_onRow, h_input] using h_holds ⟨i, hi⟩
  completeness := by
    circuit_proof_start
    intro i
    rw [eval_onRow, h_input]
    exact h_spec _ (List.getElem_mem ..)

/-- Check a raw lookup directly on its original entry expressions evaluated at this row. -/
def lookup (width : Nat) (table : FiniteLookup F) (entry : Vector (Expression F) table.table.arity) :
    FormalAssertion F (fields width) where
  main row := assertion (FiniteLookup.installed table) (entry.map (onRow row))
  computableWitnesses := by
    simp only [circuit_norm]
    intro n row env env'
    constructor
    · intro same
      apply FormalAssertion.toSubcircuit_computableWitnesses _ rfl
      intro _
      simp only [circuit_norm, eval_onRow, same]
    · exact fun _ _ => rfl
  Spec row := (Lookup.mk table.table entry).Contains (.fromArray row.toArray (.empty F))
  soundness := by
    circuit_proof_start [FiniteLookup.installed]
    apply (table.realizes _ _).mpr
    simpa only [eval_onRow, h_input] using h_holds
  completeness := by
    circuit_proof_start [FiniteLookup.installed]
    simpa only [eval_onRow, h_input] using (table.realizes _ _).mp h_spec

/-- Use the rows authenticated for this exact raw table. -/
def lookupAt (width : Nat) (l : Lookup F) (fixed : FiniteLookup F) (same : fixed.table = l.table) :
    FormalAssertion F (fields width) :=
  lookup width fixed (same ▸ l.entry)

omit [DecidableEq F] in
private theorem eval_data {width : Nat} (row : Vector F width) (d d' : ProverData F) (e : Expression F) :
    e.eval (.fromArray row.toArray d) = e.eval (.fromArray row.toArray d') :=
  Expression.eval_congr (env := Environment.fromArray row.toArray d)
    (env' := Environment.fromArray row.toArray d') rfl e

private theorem lookupAt_iff {width : Nat} (l : Lookup F) (fixed : FiniteLookup F)
    (same : fixed.table = l.table) (row : Vector F width) (data : ProverData F) :
    (lookupAt width l fixed same).Spec row ↔ l.Contains (.fromArray row.toArray data) := by
  rcases l with ⟨t, entry⟩
  cases same
  change fixed.table.Contains _ _ ↔ fixed.table.Contains _ _
  simp only [fixed.realizes]
  have sameEntry : entry.map (Expression.eval (.fromArray row.toArray (.empty F))) =
      entry.map (Expression.eval (.fromArray row.toArray data)) := by
    ext i hi
    simp only [Vector.getElem_map]
    exact eval_data row _ _ _
  rw [sameEntry]

/-- The row circuit inputs all come from this one assignment of physical cells. -/
def Holds {PublicIO : TypeMap} [ProvableType PublicIO] {ens : Ensemble F PublicIO}
    (description : EnsembleCheck ens) (component : Component F) {width : Nat} (row : Vector F width) : Prop :=
  (assertions width component.operations.constraints).Spec row ∧
    ∀ l ∈ component.operations.lookups, ∀ fixed ∈ description.lookups,
      ∀ same : fixed.table = l.table, (lookupAt width l fixed same).Spec row

/-- The original row constraint predicate is exactly the conjunction of these arithmetic
assertions for any physical data environment and any nested component operation list. -/
theorem row_iff {PublicIO : TypeMap} [ProvableType PublicIO] {ens : Ensemble F PublicIO}
    (description : EnsembleCheck ens) (component : Component F) (member : component ∈ ens.tables)
    {width : Nat} (row : Vector F width) (data : ProverData F) :
    Holds description component row ↔
      component.operations.ConstraintsHold (.fromArray row.toArray data) := by
  constructor
  · rintro ⟨checked, lookups⟩
    constructor
    · intro e used
      exact (eval_data row _ _ e).trans (checked e used)
    · intro l used
      obtain ⟨fixed, present, same⟩ := description.lookups_complete component member l used
      exact (lookupAt_iff l fixed same row data).mp (lookups l used fixed present same)
  · rintro ⟨checked, lookups⟩
    constructor
    · intro e used
      exact (eval_data row _ _ e).trans (checked e used)
    · intro l used fixed _ same
      exact (lookupAt_iff l fixed same row data).mpr (lookups l used)

/-- Apply the row assertions at each component's installed width. -/
def AllRows {PublicIO : TypeMap} [ProvableType PublicIO] {ens : Ensemble F PublicIO}
    (description : EnsembleCheck ens) (w : EnsembleWitness ens) : Prop :=
  ∀ t ∈ w.tables, ∀ r (present : r ∈ t.table), Holds description t.component ⟨r, t.uniform_width r present⟩

theorem allRows_iff {PublicIO : TypeMap} [ProvableType PublicIO] {ens : Ensemble F PublicIO}
    (description : EnsembleCheck ens) (w : EnsembleWitness ens) : AllRows description w ↔ w.Constraints :=
  forall₂_congr fun t mem => forall₂_congr fun r present =>
    row_iff description t.component (EnsembleWitness.component_mem_tables_of_mem mem)
      ⟨r, t.uniform_width r present⟩ t.data

/-- The physical row and registered-channel obligations at an explicit slot layout. -/
def AtCapacity [ComputableRingChar F] {PublicIO : TypeMap} [ProvableType PublicIO]
    {ens : Ensemble F PublicIO} (description : EnsembleCheck ens) (w : EnsembleWitness ens)
    (capacity : RawChannel F → Nat) : Prop :=
  ens.interactionsFit .logUp w.heights ∧ AllRows description w ∧
    ∀ ch ∈ ens.channels, ∃ input, LogUpCircuit.ofWitness? w ch (capacity ch) = some input ∧
      (LogUpCircuit.circuit ch.arity (capacity ch)).Spec input

/-- Raw ensemble acceptance at a chosen channel capacity is exactly the conjunction of
the component-width row assertions and complete, padded arithmetic channel assertions.
The installation and the occurrence encodings refer to the submitted physical witness. -/
theorem checkWitness_iff [ComputableRingChar F] {PublicIO : TypeMap} [ProvableType PublicIO]
    {ens : Ensemble F PublicIO} (description : EnsembleCheck ens) (w : EnsembleWitness ens)
    (capacity : RawChannel F → Nat) :
    (description.checkWitness w = true ∧ ∀ ch ∈ ens.channels, (w.interactionsWith ch).length ≤ capacity ch) ↔
      AtCapacity description w capacity := by
  change _ ↔ _ ∧ AllRows description w ∧ ∀ ch ∈ ens.channels, ∃ input,
    LogUpCircuit.ofWitness? w ch (capacity ch) = some input ∧ LogUpCircuit.Balanced input
  rw [description.checkWitness_iff, allRows_iff, LogUpCircuit.allChannels_iff]
  tauto

/-- With the field occurrence limit as the public capacity, every native witness that
passes the original checker fits. This bound is independent of the witness. -/
theorem checkWitness_fieldCapacity_iff [ComputableRingChar F] {PublicIO : TypeMap} [ProvableType PublicIO]
    {ens : Ensemble F PublicIO} (description : EnsembleCheck ens) (w : EnsembleWitness ens) :
    description.checkWitness w = true ↔ AtCapacity description w (fun _ => ringChar F - 1) := by
  rw [← checkWitness_iff (capacity := fun _ => ringChar F - 1)]
  constructor
  · intro ok
    have fit := w.interactionsFit_of_heights ((description.checkWitness_iff w).mp ok).1
    have room := (w.channelCapacity_iff _).mp (w.channelCapacity_of_interactionsFit fit)
    exact ⟨ok, fun ch mem => Nat.le_sub_one_of_lt (room ch mem)⟩
  · exact And.left

end Clean.Air.Flat.RowConstraints
