module

public import ArkLib.ProofSystem.ConstraintSystem.Basic
public import Clean.Circuit.ExpressionPolynomial
public import ToClean.Air.BalancePolynomial
public import ToClean.Air.PhysicalAssignment

/-! # Exact table constraints for a Clean ensemble

The public installation and height vector determine the equations, lookup tables and
message wiring. The witness consists solely of physical row arrays. All channel factors
are formal polynomials, so this relation needs neither challenges nor pairwise message
equality gadgets. It is independent of the choice of commitment protocol.
-/

@[expose] public section

open Clean

namespace CleanArkLib.TableSystem
open Air.Flat EnsembleWiring

variable {F : Type} [FiniteField F]

/-- Clean's zero-extended assignment gives a value to every polynomial variable. -/
noncomputable def value (r : Array F) (e : Expression F) : F :=
  MvPolynomial.eval (Environment.fromArray r (.empty F)).get e.toMvPolynomial

theorem value_eq (r : Array F) :
    value r = Expression.eval (Environment.fromArray r (.empty F)) := by
  funext e
  exact e.eval_toMvPolynomial _

/-- Fixed columns are the index-dependent equations of the preallocation program. -/
def Fixed (c : Component F) (rows : List (Array F)) : Prop :=
  match c.generation with
  | .demand _ => True
  | .preallocated mode => rows.length = mode.height.toNat ∧ ∀ i (h : i < rows.length),
      ∀ e ∈ FixedCellConstraints.expressions mode (UInt64.ofNat i), value rows[i] e = 0

/-- The inverse lowering to Clean's preallocation equations preserves every cell. -/
theorem fixed_iff (c : Component F) (rows : List (Array F)) :
    Fixed c rows ↔ FixedCellConstraints.TableHolds c rows := by
  cases g : c.generation <;> simp only [Fixed, FixedCellConstraints.TableHolds, g, value_eq]
  rfl

/-- All coordinates of a query must match the same row of the installed finite table. -/
def Member (r : Array F) (l : Lookup F) (t : FiniteLookup F) (same : t.table = l.table) : Prop :=
  (same.symm ▸ l.entry : Vector (Expression F) t.table.arity).map (value r) ∈ t.rows

private theorem member_iff (r : Array F) (l : Lookup F) (t : FiniteLookup F) (same : t.table = l.table) :
    Member r l t same ↔ (RowConstraints.lookupAt r.size l t same).Spec ⟨r, rfl⟩ := by
  rcases l with ⟨table, entry⟩
  cases same
  rw [Member, value_eq]
  exact (t.realizes _ _).symm

/-- Row equations, finite lookups and weights use the very same cells. -/
def Row (lookups : List (FiniteLookup F)) (c : Component F) (r : Array F) : Prop :=
  (∀ e ∈ c.operations.constraints, value r e = 0) ∧
    ∀ l ∈ c.operations.lookups, ∀ t ∈ lookups, ∀ same : t.table = l.table, Member r l t same

/-- A signed occurrence is determined by its message and multiplicity polynomials. -/
noncomputable def inputs {arity : Nat} (xs : List (AbstractInteraction F))
    (shape : ∀ i ∈ xs, i.channel.arity = arity) (cells : Array F) :
    LogUpCircuit.Input arity xs.length F :=
  (Vector.ofFn fun j => (xs[j.val].msg.map (value cells)).cast (shape _ (List.getElem_mem ..)),
   Vector.ofFn fun j => value cells (ChannelWiring.signed xs[j.val]))

/-- Evaluating the installed polynomials recovers Clean's signed physical inputs. -/
theorem inputs_eq {width arity : Nat} (xs : List (AbstractInteraction F))
    (shape : ∀ i ∈ xs, i.channel.arity = arity) (cells : Vector F width) :
    inputs xs shape cells.toArray = ChannelWiring.inputValues xs shape cells := by
  apply Prod.ext
  · ext i hi k hk
    simp [inputs, ChannelWiring.inputValues, value_eq]
  · ext i hi
    simp only [inputs, ChannelWiring.inputValues, Vector.getElem_ofFn, List.getElem_toArray, value_eq]
    cases xs[i] with
    | mk _ dir _ _ =>
      cases dir <;> simp [ChannelWiring.signed, AbstractInteraction.eval, Interaction.signedMult, circuit_norm]

/-- Exact vanishing in the polynomial ring, including duplicate and zero-weight slots. -/
def Balance (ch : RawChannel F) (events : List (AbstractInteraction F)) (cells : Array F) : Prop :=
  let xs := events.filter fun i => i.channel.name == ch.name
  ∃ shape : ∀ i ∈ xs, i.channel.arity = ch.arity,
    LogUpCircuit.Fingerprint.polynomial (inputs xs shape cells) = 0

theorem balance_iff {width : Nat} (ch : RawChannel F) (events : List (AbstractInteraction F))
    (cells : Vector F width) :
    Balance ch events cells.toArray ↔
      ∃ c, ChannelWiring.forChannel? width ch events = some c ∧ c.Spec cells := by
  rw [ChannelWiring.forChannel?_iff]
  simp only [Balance, LogUpCircuit.Fingerprint.polynomial_eq_zero_iff, inputs_eq,
    ChannelWiring.balanced_inputValues, List.filter_map, Function.comp_def,
    AbstractInteraction.eval_channel, exists_prop]

/-- Row arithmetic agrees with the installed Clean assertions and lookup tests. -/
theorem row_iff {P : TypeMap} [ProvableType P] {ens : Ensemble F P}
    (d : EnsembleCheck ens) (c : Component F) (r : Array F) :
    Row d.lookups c r ↔ RowConstraints.Holds d c (width := r.size) ⟨r, rfl⟩ := by
  simp only [Row, RowConstraints.Holds, value_eq, member_iff]
  rfl

variable [ComputableRingChar F] {P : TypeMap} [ProvableType P] {ens : Ensemble F P}

/-- Exact public shape, occurrence bounds, fixed cells, row equations and finite lookups.
Both the deterministic relation and the challenged verifier check these on the same cells. -/
def Local (d : EnsembleCheck ens) (hs : Vector Nat ens.tables.length)
    (header : P F) (arrays : List (List (Array F))) : Prop :=
  List.Forall₂ (fun c rs => rs.length ≤ UInt64.size ∧ (∀ r ∈ rs, r.size = c.width) ∧ Fixed c rs)
    ens.tables arrays ∧
  arrays.map List.length = hs.toList ∧ ens.interactionsFit .logUp hs.toList ∧
  List.Forall₂ (fun c rs => ∀ r ∈ rs, Row d.lookups c r) ens.tables arrays ∧
  (pack header arrays).size = width ens hs

/-- Every registered channel must balance as a formal polynomial. -/
def Satisfies (d : EnsembleCheck ens) (hs : Vector Nat ens.tables.length)
    (header : P F) (arrays : List (List (Array F))) : Prop :=
  Local d hs header arrays ∧
  ∀ ch ∈ ens.channels, Balance ch (ledger ens hs) (pack header arrays)

/-- The statement is the public header. The index fixes the installation and shape. -/
def system (d : EnsembleCheck ens) : ConstraintSystem :=
  ConstraintSystem.ofRelation (S := fun _ => P F) (W := fun _ => List (List (Array F))) (Satisfies d)

theorem satisfies_iff (d : EnsembleCheck ens) (hs : Vector Nat ens.tables.length)
    (header : P F) (arrays : List (List (Array F))) :
    (system d).satisfies hs header () arrays ↔ AcceptsArrays d hs header arrays := by
  change Satisfies d hs header arrays ↔ _
  simp only [Satisfies, Local, AcceptsArrays, fixed_iff, row_iff d, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨len, balanced⟩
    exact ⟨len, fun ch mem => (balance_iff ch _ ⟨_, len⟩).mp (balanced ch mem)⟩
  · rintro ⟨len, balanced⟩
    exact ⟨len, fun ch mem => (balance_iff ch _ ⟨_, len⟩).mpr (balanced ch mem)⟩

/-- Soundness recovers the submitted rows exactly. Completeness preserves the same
header, height vector and arrays, with no existential auxiliary witness. -/
theorem satisfies_iff_native (d : EnsembleCheck ens) (hs : Vector Nat ens.tables.length)
    (header : P F) (arrays : List (List (Array F))) :
    (system d).satisfies hs header () arrays ↔
      ∃ w, WitnessGeneration.assembleCells? ens header arrays = some w ∧ heights w = hs ∧
        d.checkWitness w = true :=
  (satisfies_iff ..).trans (acceptsArrays_iff ..)

end CleanArkLib.TableSystem
